"""Three refusal checks for a completed independent frame review."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import frame_review as review
from frame_review import frame_call, gate, whole


def expect_refusal(data, work, reason):
    run = subprocess.run([sys.executable, "-IB", HERE / "frame_review.py", "verify", data, "--work", work],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if run.returncode != 1 or reason not in run.stdout or (work / "verification.json").exists():
        raise RuntimeError(f"expected refusal at {reason}\n{run.stdout[-3000:]}")
    print("Refused:", reason, flush=True)


def controls(data, proof, temp):
    image, source, _, link, claim = review.inputs(data)
    prior = json.loads((proof / "verification.json").read_text())
    gate.require(all(prior.get(k) == v for k, v in claim.items()), "wrong positive run for these controls")
    candidate = temp / "release"
    candidate.mkdir()
    (candidate / "native_probe").write_bytes(image)
    (candidate / "checked.rs").write_bytes(source)
    (candidate / "release.json").write_bytes(review.encoded(dict(claim, stop_rva=claim["stop_rva"]+1)))
    expect_refusal(candidate, temp / "wrong-claim", "release.json differs")

    # Same released ELF and checked body. Pair the caller with a DIFFERENT genuine
    # symbol-free relative relocation from its own dynamic table.
    alternate = next(i for i, (dst, info, target) in frame_call.loader_relocations(
        image, gate.program_headers(image)) if info == 8 and dst != link["got_rva"] and target != claim["entry_rva"])
    work = temp / "wrong-relocation"
    work.mkdir()
    (work / "artifact.elf").write_bytes(image)
    (work / "input.rs").write_bytes(source)
    k = whole.Kernel(work, proof)
    (work / "CallImage.lean").write_text(frame_call.image_module(dict(link, rela_offset=alternate)))
    k.module("CallImage")
    try:
        k.module("FrameCall", copy=True)
    except gate.Uncovered as err:
        log = (work / "log/FrameCall.log").read_text()
        if "certificate rejected [FrameCall]" not in str(err) or "rfl" not in log:
            raise
    else:
        raise RuntimeError("different loader relocation satisfied the caller theorem")
    print("Refused: the other ELF relocation cannot establish the Lean handoff", flush=True)

    seed = b"fold_slice(payload, 0u8, add_byte)"
    gate.require(source.count(seed) == 1, "expected the sample's checksum definition")
    changed = source.replace(seed, seed.replace(b"0u8", b"1u8"))
    (candidate / "checked.rs").write_bytes(changed)
    # Supply a consistent new identity. The mathematical checksum law must still fail.
    (candidate / "release.json").write_bytes(review.encoded(review.identify(image, changed)[2]))
    expect_refusal(candidate, temp / "wrong-sum", "certificate rejected [ChecksumSource]")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("data", type=Path)
    cli.add_argument("--proof", type=Path, required=True, help="successful verify work directory")
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="frame-controls-") as tmp:
        controls(args.data.resolve(), args.proof.resolve(), Path(tmp))
