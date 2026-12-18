"""Certify the guarded, inlined checksum in one linked x86-64 frame/native_probe ELF."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import release_gate as gate
from casegen import generate

GROUP = 16
MODEL = ("ChecksumData", "ChecksumX86", "ChecksumCheck", "ChecksumSound")
CLAIM = "FrameWhole.certified"
LAYOUT = "checksum-layout-baseline.json"
TIMEOUT_SECONDS = 600
PROOF_FILES = ("frame_gate.py", "checksum_whole.py", "casegen.py", "release_gate.py", LAYOUT,
               "ReplayChecksum.lean", "ProposeChecksum.lean", "FrameWhole.lean", "ChecksumBinding.lean",
               "ChecksumSource.lean", "Machine.lean", "Span.lean", *(name + ".lean" for name in MODEL))


def chunks_of(packet, image, layout):
    off, entry, size = (layout[k] for k in ("offset", "entry", "size"))
    out = gate.command(["objdump", "-dw", "-Mintel", f"--start-address={entry}",
                        f"--stop-address={entry+size}", "artifact.elf"], packet)
    rows = []
    pos = 0
    for line in out.splitlines():
        fields = line.split("\t")
        if len(fields) < 3:
            continue
        addr = int(fields[0].strip().removesuffix(":"), 16)
        bs = bytes.fromhex(fields[1])
        gate.require(addr == entry + pos and bs and bs == image[off + pos:off + pos + len(bs)],
                     "invalid instruction boundaries")
        pos += len(bs)
        rows.append(list(bs))
    gate.require(pos == size, "incomplete ELF disassembly")
    return rows


def image_module(layout, rows):
    return f'''import ChecksumCheck
import Span
set_option maxRecDepth 16384
namespace ChecksumImage
open Checksum
def bytes := elf_bytes "artifact.elf" {layout['offset']} {layout['size']}
def chunks : List (List UInt8) := {rows}
def table : Table := (assemble chunks).getD #[]
def entry := {layout['entry']}
def stop := {layout['size']}
def skip := {layout['skip']-layout['entry']}
end ChecksumImage
'''


def guards_module(rows, stop, skip, groups):
    # The proposed guard is checked against decoded instructions at all three PCs.
    a, b, branch = rows[:3]
    third = len(a) + len(b)
    offset = skip - third - len(branch)
    gate.require(len(branch) in (2, 6), "unreviewed length guard")
    imports = '\n'.join(f'import Group{i}' for i in groups)
    cases = '\n'.join(f'  | {i}, _ => Group{i//GROUP*GROUP}.case{i}' for i in range(256))
    return f'''{imports}
import ChecksumBinding
open Checksum ChecksumTable
namespace ChecksumCases
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
theorem covered : (n : Nat) → n < 256 → checked code {skip} {stop} n = true
{cases}
  | n+256, h => by omega
theorem bypass (n : Nat) (big : 256 ≤ n) : ∃ s,
    run code ChecksumImage.skip ChecksumImage.stop n 160 {{}} = some (.skipped s) ∧
    s.pc = ChecksumImage.skip ∧ s.reads = [] := by
  let dest : State := {{pc := ChecksumImage.skip, z := some (n == 256), c := some false}}
  have taken : decide (n < 256) = false := by simp [Nat.not_lt.mpr big]
  have front : advance code ChecksumImage.skip ChecksumImage.stop n 3 {{}} = some dest := by
    have f0 : code[0]? = some (some ({len(a)},.inert)) := by rfl
    have f1 : code[{len(a)}]? = some (some ({len(b)},.cmp .n (.imm 256))) := by rfl
    have f2 : code[{third}]? = some (some ({len(branch)},.jump .ae ({offset}))) := by rfl
    simp [advance, next, step, State.arg, f0, f1, f2, taken, ChecksumImage.skip, ChecksumImage.stop, dest, guard]
  exact ⟨dest,(run_advance (k:=3) 157 front).trans (by rfl),rfl,rfl⟩
end ChecksumCases
'''


class Kernel:
    """Compile the proof and replay its objects in dependency order."""

    def __init__(self, work, domain=None):
        self.work = work
        lean = os.environ.get("ISORUST_LEAN", "lean")
        prefix = Path(gate.command([lean, "--print-prefix"], work).strip())
        self.lean = prefix / "bin/lean"
        self.version = gate.command([self.lean, "--version"], work).strip()
        gate.require(self.version.startswith("Lean (version 4.36.0,"), "expected Lean 4.36.0")
        (work / "log").mkdir()
        (work / "tmp").mkdir()
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
        search = [work, domain] if domain else [work]
        self.env.update(LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_SYSROOT=str(prefix),
                        LEAN_NUM_THREADS="1", PATH=str(self.lean.parent) + os.pathsep + self.env["PATH"],
                        TMPDIR=str(work / "tmp"))
        self.modules = []
        self.times = {}

    def run(self, label, *args, env=None):
        start = time.monotonic()
        log = self.work / "log" / (label + ".log")
        with log.open("w") as stream:
            try:
                result = subprocess.run([self.lean, "-j1", "-M8192", *args], cwd=self.work,
                                        env=self.env if env is None else env,
                                        stdout=stream, stderr=subprocess.STDOUT, timeout=TIMEOUT_SECONDS)
            except subprocess.TimeoutExpired as exc:
                raise gate.Uncovered(f"{label} timed out after {TIMEOUT_SECONDS}s (see {log})") from exc
        self.times[label] = round(time.monotonic() - start, 3)
        if result.returncode:
            raise gate.Uncovered(f"certificate rejected [{label}], exit {result.returncode} (see {log})\n"
                                 + log.read_text()[-1800:])

    def module(self, name, *, copy=False):
        path = name.replace(".", "/")
        if copy:
            shutil.copyfile(HERE / (path + ".lean"), self.work / (path + ".lean"))
        self.run(name, "-o", path + ".olean", path + ".lean")
        self.modules.append(name)

    def replay(self):
        shutil.copyfile(HERE / "ReplayChecksum.lean", self.work / "ReplayChecksum.lean")
        start = time.monotonic()
        for name in self.modules:
            self.run("replay-" + name, "ReplayChecksum.lean", env=dict(self.env, ISORUST_REPLAY_MODULE=name))
        self.times["kernel_replay"] = round(time.monotonic() - start, 3)


def domain_hashes(domain):
    # Imported objects and their source tapes come from the locked Cargo snapshot.
    return {p.relative_to(domain).as_posix(): gate.digest(p.read_bytes())
            for p in sorted(domain.rglob("*")) if p.is_file()}


def prove(k, image, layout):
    work = k.work
    k.module("ChecksumSource", copy=True)
    rows = chunks_of(work, image, layout)
    (work / "ChecksumImage.lean").write_text(image_module(layout, rows))
    for name in ("Machine", "Span", *MODEL):
        k.module(name, copy=True)
    k.module("ChecksumImage")
    shutil.copyfile(HERE / "ProposeChecksum.lean", work / "ProposeChecksum.lean")
    k.run("proposal", "--run", "ProposeChecksum.lean", str(GROUP), ".")
    k.module("ChecksumTable")
    k.module("ChecksumBinding", copy=True)
    size = layout["size"]
    skip = layout["skip"] - layout["entry"]
    groups = range(0, 256, GROUP)
    for i in groups:
        generate(work, i, size, skip)
        for suffix in ("Data", "Walk", "Forms", ""):
            k.module(f"Group{i}{suffix}")
        print(f"checked lengths {i}..{i + GROUP - 1}", file=sys.stderr, flush=True)
    (work / "ChecksumCases.lean").write_text(guards_module(rows, size, skip, groups))
    k.module("ChecksumCases")
    k.module("FrameWhole", copy=True)


def checked_axioms(k, module, theorem):
    log = (k.work / "log" / (module + ".log")).read_text()
    names = re.findall(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", log)
    gate.require(len(names) == 1, "missing exact theorem axiom report")
    axioms = sorted(v.strip() for v in names[0].split(","))
    gate.require(set(axioms) <= gate.ALLOWED, f"unapproved theorem dependencies {axioms}")
    return axioms


def verify(args):
    start = time.monotonic()
    exe, proof, source, opt = gate.cargo_inputs(args.cargo_log, "frame", "native_probe")
    exe = exe.resolve()
    original = (args.artifact or exe).resolve()
    image = exe.read_bytes()
    if original != exe:
        gate.require(original.read_bytes() == image, "offered artifact differs from the Cargo executable")
    gate.require(opt == "3", "unreviewed checksum optimization profile")
    layout = gate.layout_for(image, opt, "whole-checksum", LAYOUT)
    work = args.out.resolve()
    work.mkdir(parents=True, exist_ok=False)
    (work / "artifact.elf").write_bytes(image)
    (work / "input.rs").write_bytes(source)
    domain = gate.snapshot_domain(work, proof, source)
    imports = domain_hashes(domain)
    k = Kernel(work, domain)
    prove(k, image, layout)
    axioms = checked_axioms(k, "FrameWhole", CLAIM)

    objects = {name: gate.digest((work / (name + ".olean")).read_bytes()) for name in k.modules}
    k.replay()
    for name, expected in objects.items():
        gate.require(gate.digest((work / (name + ".olean")).read_bytes()) == expected,
                     f"proof object changed during replay: {name}")
    gate.require(domain_hashes(domain) == imports, "source proof snapshot changed")
    gate.require((work / "input.rs").read_bytes() == source, "checked Rust snapshot changed")
    gate.require(original.read_bytes() == image == (work / "artifact.elf").read_bytes()
                 and (original == exe or exe.read_bytes() == image), "final ELF changed during verification")
    off, size = layout["offset"], layout["size"]
    receipt = dict(theorem=CLAIM, artifact=str(original), cargo_artifact=str(exe), elf_sha256=gate.digest(image),
                   source_sha256=gate.digest(source), body_sha256=gate.digest(image[off:off + size]),
                   entry_rva=layout["entry"], end_rva=layout["entry"] + size, skip_rva=layout["skip"],
                   file_offset=off, scope="whole-checksum", coverage=layout["scopes"]["whole-checksum"],
                   context_sha256=layout["context_sha256"], axioms=axioms, lean=k.version,
                   source_proof_sha256=imports, proof_seconds=k.times)
    receipt["verifier_sha256"] = gate.digest(b"".join(bytes.fromhex(gate.digest((HERE / f).read_bytes()))
                                                      for f in PROOF_FILES))
    receipt["business_statement_sha256"] = gate.digest((work / "FrameWhole.lean").read_bytes())
    gate.finish_packet(work, receipt, k.modules, start)
