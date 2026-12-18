"""Build or independently verify a portable native_probe checksum release sample."""
import argparse
import json
from pathlib import Path
import re
import shutil
import struct
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import checksum_whole as whole
import frame_call
import release_gate as gate
import replay

CLAIM = "FrameCall.certified"
SOURCE_MODULES = ("Core", "Syntax", "Schema", "Ops", "Coverage", "Compiler", "Framing",
                  "Certificate", "Bytes", "Emit", "Packets")
CHECKER_FILES = (*whole.PROOF_FILES, "replay.py", "frame_review.py", "frame_call.py", "FrameCall.lean")


def encoded(record):
    return (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()


def verifier_identity():
    paths = ["lean-toolchain", "lean/Driver.lean", *("lean/IsoRust/" + n + ".lean" for n in SOURCE_MODULES),
             *("audit/machine/" + n for n in CHECKER_FILES)]
    files = {p: gate.digest((ROOT / p).read_bytes()) for p in paths}
    return gate.digest(encoded(files))


def identify(image, source):
    layout = gate.layout_for(image, "3", "whole-checksum", whole.LAYOUT)
    link = frame_call.locate(image, layout)
    off, size = layout["offset"], layout["size"]
    claim = dict(format="isorust-frame-release-v1", theorem=CLAIM, verifier_sha256=verifier_identity(),
                 elf_sha256=gate.digest(image),
                 checked_rs_sha256=gate.digest(source), body_sha256=gate.digest(image[off:off+size]),
                 entry_rva=layout["entry"], skip_rva=layout["skip"], stop_rva=layout["entry"]+size,
                 body_offset=off, body_size=size, **link)
    return layout, link, claim


def inputs(data):
    image = (data / "native_probe").read_bytes()
    source = (data / "checked.rs").read_bytes()
    layout, link, claim = identify(image, source)
    gate.require((data / "release.json").read_bytes() == encoded(claim),
                 "release.json differs from the identity and claim derived from the supplied files")
    return image, source, layout, link, claim


def cargo_release(log):
    exe, proof, source, opt = gate.cargo_inputs(log, "frame", "native_probe")
    gate.require(opt == "3", "expected the ordinary optimized Cargo release")
    image = exe.read_bytes()
    gate.require((proof.parent / "checked.rs").read_bytes() == source, "published Rust source changed")
    return image, source


def build_release(work):
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    return replay.build(work, ROOT, "3", "frame", "native_probe", remap_paths=True)


def pack(args):
    log = args.cargo_log or build_release(args.build_in)
    image, source = cargo_release(log)
    _, _, claim = identify(image, source)
    gate.require((ROOT / "samples/frame/src/kernel.rs").read_bytes() == source,
                 "release Rust source differs from the included build recipe")
    # Use tracked build inputs to preserve the workspace manifest and Cargo package identities.
    # The reviewer does not need Git. No build outputs enter this list.
    paths = gate.command(["git", "ls-files", "-z", "--", "Cargo.toml", "Cargo.lock", "lean-toolchain",
                          "src", "lean", "fingerprint", "primitives", "samples"], ROOT).strip("\0").split("\0")
    gate.require("Cargo.lock" in paths, "missing tracked build recipe")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    for name in paths:
        dest = out / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, dest)
    checker = out / "audit/machine"
    checker.mkdir(parents=True)
    for name in (*CHECKER_FILES, "frame_review_controls.py"):
        shutil.copyfile(HERE / name, checker / name)
    shutil.copyfile(HERE / "FrameReview.md", out / "README.md")
    data = out / "release"
    data.mkdir()
    artifact = data / "native_probe"
    artifact.write_bytes(image)
    artifact.chmod(0o755)
    (data / "checked.rs").write_bytes(source)
    (data / "release.json").write_bytes(encoded(claim))
    print(f"Packed {claim['elf_sha256']}", flush=True)


def source_domain(k):
    # Regenerate the source certificates using the offered Rust bytes for both tapes.
    # Only the consumer's verifier and official toolchain supply modules to Lean.
    dest = k.work / "IsoRust"
    dest.mkdir()
    for name in SOURCE_MODULES:
        shutil.copyfile(ROOT / "lean/IsoRust" / (name + ".lean"), dest / (name + ".lean"))
        k.module("IsoRust." + name)
    shutil.copyfile(ROOT / "lean/Driver.lean", k.work / "Driver.lean")
    k.run("source-proposal", "--run", "Driver.lean", "input.rs", "input.rs", ".")
    for name in (k.work / "modules").read_text().splitlines():
        gate.require(re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", name), "invalid generated module name")
        k.module(name)


def verify(args):
    started = time.monotonic()
    data = args.data.resolve()
    image, source, layout, link, claim = inputs(data)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    (work / "artifact.elf").write_bytes(image)
    (work / "input.rs").write_bytes(source)
    k = whole.Kernel(work)
    source_domain(k)
    print(f"Rebuilt source domain ({len(k.modules)} modules)", flush=True)
    whole.prove(k, image, layout)
    (work / "CallImage.lean").write_text(frame_call.image_module(link))
    k.module("CallImage")
    k.module("FrameCall", copy=True)
    axioms = whole.checked_axioms(k, "FrameCall", CLAIM)
    k.replay()
    gate.require((work / "artifact.elf").read_bytes() == image == (data / "native_probe").read_bytes()
                 and (work / "input.rs").read_bytes() == source == (data / "checked.rs").read_bytes()
                 and (data / "release.json").read_bytes() == encoded(claim), "release inputs changed during review")
    result = dict(**claim, axioms=axioms, lean=k.version, replayed_modules=k.modules,
                  elapsed_seconds=round(time.monotonic()-started, 3))
    tmp = work / "verification.writing"
    tmp.write_bytes(encoded(result))
    tmp.replace(work / "verification.json")
    print(f"VERIFIED {CLAIM}  {claim['elf_sha256']}  ({len(k.modules)} modules)", flush=True)


def rebuild(args):
    image, source, _, _, claim = inputs(args.data.resolve())
    log = build_release(args.work)
    fresh, checked = cargo_release(log)
    gate.require(source == checked, "rebuilt Rust snapshot differs")
    gate.require(image == fresh, f"rebuilt ELF differs: {gate.digest(fresh)}")
    print(f"REPRODUCED {claim['elf_sha256']} (entire ELF and checked Rust)", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="action", required=True)
    p = sub.add_parser("pack", help="assemble a sample from a successful real release build")
    producer = p.add_mutually_exclusive_group(required=True)
    producer.add_argument("--cargo-log", type=Path, help="successful Cargo release build log")
    producer.add_argument("--build-in", type=Path, help="make the path-remapped release in a new directory")
    p.add_argument("--out", type=Path, required=True, help="new sample directory")
    for name in ("verify", "rebuild"):
        p = sub.add_parser(name)
        p.add_argument("data", type=Path, help="the release directory containing the ELF, Rust and release.json")
        p.add_argument("--work", type=Path, required=True, help="new scratch directory")
    args = cli.parse_args()
    try:
        {"pack": pack, "verify": verify, "rebuild": rebuild}[args.action](args)
    except (OSError, ValueError, struct.error, gate.Uncovered) as error:
        print("REJECTED:", error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
