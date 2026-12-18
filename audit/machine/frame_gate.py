"""Certify a checksum path in the final frame/native_probe release ELF."""
import argparse
from pathlib import Path
import struct
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import release_gate as gate


def verify(args):
    if args.scope == "whole-checksum":
        from checksum_whole import verify as verify_whole
        return verify_whole(args)

    start = time.monotonic()
    elf, proof, source, opt = gate.cargo_inputs(args.cargo_log, "frame", "native_probe")
    original = (args.artifact or elf).resolve()
    image = original.read_bytes()
    layout = gate.layout_for(image, opt, "scalar-tail", "frame-layout.json")
    packet = args.out.resolve()
    packet.mkdir(parents=True, exist_ok=False)
    (packet / "artifact.elf").write_bytes(image)
    (packet / "input.rs").write_bytes(source)
    off, size, entry = (layout[k] for k in ("offset", "size", "entry"))
    (packet / "FrameImage.lean").write_text(
        "import Machine\nimport Span\nnamespace FrameImage\n"
        f"def entry : X86.Word := {entry}\n"
        f'def bytes : List UInt8 := elf_bytes "artifact.elf" {off} {size}\nend FrameImage\n')
    modules = ("Machine", "Span", "FrameImage", "FrameTail")
    domain = gate.snapshot_domain(packet, proof, source)
    version, axioms, times = gate.check_modules(packet, domain, modules, "FrameImage", "FrameTail.certified")
    gate.require(original.read_bytes() == image, "offered artifact changed during the check")
    receipt = dict(theorem="FrameTail.certified", artifact=str(original), elf_sha256=gate.digest(image),
                   source_sha256=gate.digest(source), body_sha256=gate.digest(image[off:off+size]),
                   body_hex=image[off:off+size].hex(), entry_rva=entry, end_rva=entry+size, file_offset=off,
                   scope=args.scope, coverage=layout["scopes"][args.scope], context_sha256=layout["context_sha256"],
                   axioms=axioms, lean=version, proof_seconds=times)
    gate.finish_packet(packet, receipt, modules, start)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cargo-log", type=Path, required=True)
    cli.add_argument("--artifact", type=Path)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--scope", choices=("scalar-tail", "whole-checksum"), required=True)
    try:
        verify(cli.parse_args())
    except (gate.Uncovered, OSError, ValueError, KeyError, struct.error) as err:
        print(f"UNCOVERED: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
