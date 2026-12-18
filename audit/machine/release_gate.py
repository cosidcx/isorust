"""Verify the bytes in one final pcg32_probe ELF against its sealed Cargo source."""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import time
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


class Uncovered(Exception):
    pass


def require(condition, reason):
    if not condition:
        raise Uncovered(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def command(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        log = p.stdout if len(p.stdout) <= 4500 else p.stdout[:2300] + "\n...\n" + p.stdout[-2200:]
        raise Uncovered(f"{Path(args[0]).name} exited {p.returncode}\n{log}")
    return p.stdout


def cargo_inputs(log, crate="pcg32", example="pcg32_probe"):
    messages = [json.loads(s) for s in log.read_text().splitlines()]
    require(messages and messages[-1] == {"reason": "build-finished", "success": True},
            "incomplete Cargo build log")
    target, = [m for m in messages if m.get("executable") and m["target"]["name"] == example
               and m["target"]["kind"] == ["example"]]
    profile = target["profile"]
    require(not profile["debug_assertions"] and profile["opt_level"] in ("3", "z"),
            f"unreviewed Cargo profile {profile}")
    package = [m for m in messages if m.get("package_id") == target["package_id"]]
    out, = [Path(m["out_dir"]) for m in package if m["reason"] == "build-script-executed"]
    lib, = [Path(f) for m in package if m["reason"] == "compiler-artifact" for f in m["filenames"]
            if m["target"]["name"] == f"isorust_{crate}" and f.endswith(".rlib")]
    proof = out / "proof"
    source = (out / "checked.rs").read_bytes()
    depinfo = lib.with_name(lib.name.removeprefix("lib")).with_suffix(".d")
    require(str(out / "checked.rs") + ":" in depinfo.read_text().replace(r"\ ", " ").splitlines(),
            "rustc dep-info does not name checked.rs")
    require((proof / "DomainSeal.receipt").is_file() and source == (proof / "input.rs").read_bytes(),
            "missing domain seal or different source tapes")
    return Path(target["executable"]), proof, source, profile["opt_level"]


def context_hash(image, layout):
    # Fixed, reviewed file offsets. No offset or length from the offered ELF can
    # expand the two holes. The build ID is inert descriptor data in PT_NOTE.
    off, size, note = (layout[k] for k in ("offset", "size", "build_id"))
    header = struct.pack("<III", 4, 20, 3) + b"GNU\0"
    require(image[note-16:note] == header and note + 20 <= off and off + size <= len(image),
            "different GNU note or image geometry")
    h = hashlib.sha256()
    for chunk in (image[:note], bytes(20), image[note+20:off], bytes(size), image[off+size:]):
        h.update(chunk)
    return h.hexdigest()


class Segment(NamedTuple):
    kind: int
    flags: int
    offset: int
    addr: int
    paddr: int
    filesz: int
    memsz: int
    align: int


def program_headers(image):
    require(image[:7] == b"\x7fELF\x02\x01\x01" and struct.unpack_from("<HH", image, 16) == (3, 62),
            "expected x86-64 little-endian ELF PIE")
    start, = struct.unpack_from("<Q", image, 32)
    size, count = struct.unpack_from("<HH", image, 54)
    require(size == 56 and start + size * count <= len(image), "invalid program header table")
    return [Segment(*struct.unpack_from("<IIQQQQQQ", image, start + i * size)) for i in range(count)]


def mapped_offset(image, headers, addr, size, flags):
    segments = [p for p in headers if p.kind == 1 and p.addr < addr + size and addr < p.addr + p.memsz]
    require(len(segments) == 1, "missing or overlapping PT_LOAD mapping")
    p, = segments
    require(size > 0 and p.flags == flags and p.addr <= addr and addr + size <= p.addr + p.filesz
            and p.filesz <= p.memsz and p.offset + p.filesz <= len(image), "invalid file-backed PT_LOAD span")
    return p.offset + addr - p.addr


def layout_for(image, opt, scope, table="layouts.json"):
    layouts = json.loads((HERE / table).read_text())
    matches = []
    for item in layouts:
        if item["opt"] != opt:
            continue
        try:
            context = context_hash(image, item)
        except Uncovered:
            # Each reviewed image has its own note and instruction offsets.
            continue
        if context == item["context_sha256"]:
            matches.append(item)
    require(matches, "unreviewed surrounding image (entry, caller, loader tables or layout changed)")
    require(len(matches) == 1, "ambiguous reviewed layout")
    layout, = matches
    require(scope in layout["scopes"], f"{scope} includes unverified inlined or constant-folded paths")
    # Independently check the file offset against the loader's executable mapping.
    off = mapped_offset(image, program_headers(image), layout["entry"], layout["size"], 5)
    require(off == layout["offset"], "span does not map uniquely to read/execute bytes")
    return layout


REG = {"rax": "ax", "eax": "ax", "rcx": "cx", "ecx": "cx", "rdx": "dx", "edx": "dx",
       "rsi": "si", "esi": "si", "rdi": "di", "edi": "di"}


def instructions(elf, layout, data):
    start, size = layout["entry"], layout["size"]
    listing = command(["objdump", "-dw", "-Mintel", f"--start-address={start}",
                       f"--stop-address={start+size}", elf.name], elf.parent)
    rows, pos = [], 0
    for line in listing.splitlines():
        fields = line.split("\t")
        if len(fields) < 3 or not fields[0].strip().endswith(":"):
            continue
        addr = int(fields[0].strip()[:-1], 16)
        raw = bytes.fromhex(fields[1])
        require(addr == start + pos and raw == data[pos:pos+len(raw)], "non-contiguous disassembly")
        pos += len(raw)
        op, *tail = fields[2].split()
        operands = "".join(tail).split(",")
        if op == "movabs":
            instr = f".imm .{REG[operands[0]]} {int(operands[1], 0)}"
        elif op in ("mov", "imul", "add", "xor"):
            name = {"imul": "mul", "xor": "xor32"}.get(op, op)
            instr = f".{name} .{REG[operands[0]]} .{REG[operands[1]]}"
        elif op == "shr":
            instr = f".shr .{REG[operands[0]]} {int(operands[1], 0)}"
        elif op == "ror" and operands[1:] == ["cl"]:
            instr = f".ror32cl .{REG[operands[0]]}"
        elif op == "ret" and not tail:
            instr = ".ret"
        else:
            raise Uncovered(f"unsupported instruction at {addr:#x}: {fields[2]}")
        rows.append(f"({len(raw)}, {instr})")
    require(pos == size, "disassembler did not consume the exact span")
    return rows


def image_module(layout, rows):
    off, size, entry = (layout[k] for k in ("offset", "size", "entry"))
    return f"""import Machine
import Span
namespace Image
open X86
def bytes : List UInt8 := elf_bytes "artifact.elf" {off} {size}
def entry : Word := {entry}
def stop : Word := {entry+size}
def kind : Exit := .{layout['kind']}
def program : List (Nat × Op) := [{', '.join(rows)}]
theorem decoded : decode bytes.length bytes = some program := by decide
end Image
"""


def check_modules(work, proof, modules, generated, theorem):
    lean = os.environ.get("ISORUST_LEAN", "lean")
    prefix = Path(command([lean, "--print-prefix"], work).strip())
    lean = prefix / "bin/lean"
    version = command([lean, "--version"], work).strip()
    require(version.startswith("Lean (version 4.36.0,"), "wrong Lean version")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, (work, proof))),
               LEAN_NUM_THREADS="2", PATH=str(lean.parent) + os.pathsep + env["PATH"])
    times = {}
    for module in modules:
        before = time.monotonic()
        if module != generated:
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        try:
            log = command([lean, "-M2048", "-o", module + ".olean", module + ".lean"], work, env)
        except Uncovered as error:
            raise Uncovered(f"certificate rejected [{module}]\n{error}") from error
        if module == modules[-1]:
            report = re.findall(rf"'{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", log)
            require(len(report) == 1, "missing exact theorem axiom report")
            axioms = sorted(x.strip() for x in report[0].split(","))
            require(set(axioms) <= ALLOWED, f"unapproved theorem dependencies {axioms}")
        times[module] = round(time.monotonic() - before, 3)
    before = time.monotonic()
    (work / "Replay.lean").write_text(
        'import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n'
        f'  for m in {json.dumps(modules)} do replayFromImports m.toName\n')
    command([lean, "-M2048", "Replay.lean"], work, env)
    times["kernel_replay"] = round(time.monotonic() - before, 3)
    return version, axioms, times


def snapshot_domain(work, proof, source):
    # Use the same advisory gate.lock as isorust_build::check_with. Check and
    # replay imports from the private snapshot even if Cargo starts another build.
    dst = work / "source-proof"
    with (proof.parent / "gate.lock").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_SH)
        require(source == (proof / "input.rs").read_bytes() == (proof.parent / "checked.rs").read_bytes()
                and (proof / "DomainSeal.receipt").is_file(), "source domain changed")
        shutil.copytree(proof, dst, ignore=shutil.ignore_patterns("*.receipt", "ReplaySelected.lean"))
    return dst


def finish_packet(work, receipt, modules, started):
    receipt["checker_sha256"] = digest(Path(__file__).read_bytes())
    receipt["total_seconds"] = round(time.monotonic() - started, 3)
    receipt["object_sha256"] = {n: digest((work / (n+".olean")).read_bytes()) for n in modules}
    tmp = work / "receipt.writing"
    tmp.write_text(json.dumps(receipt, indent=2) + "\n")
    tmp.replace(work / "receipt.json")
    print(json.dumps(receipt))


def verify(args):
    started = time.monotonic()
    elf, proof, source, opt = cargo_inputs(args.cargo_log)
    original = (args.artifact or elf).resolve()
    image = original.read_bytes()
    layout = layout_for(image, opt, args.scope)
    work = args.out.resolve()
    # A receipt belongs to one immutable attempt. Reuse can expose a previous pass.
    work.mkdir(parents=True, exist_ok=False)
    snap = work / "artifact.elf"
    snap.write_bytes(image)
    (work / "input.rs").write_bytes(source)
    off, size = layout["offset"], layout["size"]
    body = image[off:off+size]
    rows = instructions(snap, layout, body)
    (work / "Image.lean").write_text(image_module(layout, rows))
    modules = ("Machine", "Span", "Image", "PcgCertificate")
    domain = snapshot_domain(work, proof, source)
    version, axioms, times = check_modules(work, domain, modules, "Image", "Release.certified")
    require(original.read_bytes() == image, "offered artifact changed during the check")
    receipt = dict(theorem="Release.certified", artifact=str(original), elf_sha256=digest(image),
                   source_sha256=digest(source), body_sha256=digest(body), body_hex=body.hex(),
                   entry_rva=layout["entry"], end_rva=layout["entry"]+size, file_offset=off,
                   scope=args.scope, coverage=layout["scopes"][args.scope], abi=layout["kind"],
                   context_sha256=layout["context_sha256"], axioms=axioms, lean=version,
                   proof_seconds=times)
    finish_packet(work, receipt, modules, started)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cargo-log", type=Path, required=True, help="Cargo --message-format=json output")
    cli.add_argument("--artifact", type=Path, help="final release file, defaults to Cargo's executable")
    cli.add_argument("--scope", choices=("stdin-step", "all-step-calls"), required=True)
    cli.add_argument("--out", type=Path, required=True, help="new directory for this attempt")
    args = cli.parse_args()
    try:
        verify(args)
    except (Uncovered, OSError, ValueError, KeyError, IndexError, struct.error) as err:
        print(f"UNCOVERED: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
