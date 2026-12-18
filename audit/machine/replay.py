"""Build the reviewed release samples serially. Put --work on a dedicated build volume."""
import argparse
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import release_gate as gate


def environment(work):
    temp = work / "tmp"
    temp.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, CARGO_HOME=str(work / "cargo-home"), CARGO_TARGET_DIR=str(work / "target"),
               CARGO_BUILD_BUILD_DIR=str(work / "target"), TMPDIR=str(temp), CARGO_INCREMENTAL="0",
               CARGO_BUILD_JOBS="2", CARGO_ENCODED_RUSTFLAGS="", CARGO_NET_OFFLINE="true")
    for key in ("RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
                "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)
    return env


def sdk_for(work, rewrite):
    if not rewrite:
        return ROOT
    dst = work / "rewritten-sdk"
    dst.mkdir()
    for item in ("src", "lean", "fingerprint", "primitives", "samples"):
        shutil.copytree(ROOT / item, dst / item)
    for name in ("Cargo.toml", "Cargo.lock", "lean-toolchain"):
        shutil.copyfile(ROOT / name, dst / name)
    with (HERE / "distributed.patch").open() as patch:
        subprocess.run(["patch", "-p1", "--fuzz=0"], cwd=dst, stdin=patch, check=True)
    return dst


def build(work, crate, opt, package="pcg32", example="pcg32_probe", *, remap_paths=False):
    env = environment(work)
    if remap_paths:
        # include! can put OUT_DIR into panic locations in the linked ELF.
        env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(
            (f"--remap-path-prefix={crate.resolve()}=/isorust/src",
             f"--remap-path-prefix={env['CARGO_TARGET_DIR']}=/isorust/build"))
    log = work / "cargo.jsonl"
    cmd = ["cargo", "build", "--release", "--locked", "--offline", "-p", f"isorust-{package}",
           "--example", example, "--message-format=json-render-diagnostics"]
    if opt != "3":
        cmd.extend(["--config", f'profile.release.opt-level="{opt}"'])
    start = time.monotonic()
    with log.open("w") as out:
        subprocess.run(cmd, cwd=crate, env=env, stdout=out, check=True)
    print(f"{example} opt={opt}: Cargo {time.monotonic()-start:.2f}s", flush=True)
    return log


def run_gate(log, work, scope, artifact=None, *, expected_error=None):
    cmd = [sys.executable, "-IB", HERE / "release_gate.py", "--cargo-log", log, "--scope", scope, "--out", work]
    if artifact:
        cmd.extend(["--artifact", artifact])
    p = subprocess.run(cmd, text=True, capture_output=True, env=environment(work.parent))
    if expected_error is not None:
        (work.parent / (work.name + ".log")).write_text(p.stderr)
        if p.returncode == 0 or expected_error not in p.stderr or (work / "receipt.json").exists():
            raise RuntimeError(f"expected refusal at {expected_error}\n{p.stdout}\n{p.stderr}")
        print(f"{work.name}: {expected_error} (no receipt)", flush=True)
        return
    if p.returncode:
        raise RuntimeError(p.stderr)
    receipt = json.loads(p.stdout)
    print(f"{work.name}: {receipt['elf_sha256']} / body {receipt['body_sha256']} / "
          f"{receipt['total_seconds']}s", flush=True)
    return receipt


def inputs():
    rng = random.Random(0x504347)
    edge = [0, 1, 2, 2**63, 2**64-1]
    return [(x, y) for x in edge for y in edge] + [
        ((n << 59) | rng.getrandbits(59), rng.getrandbits(64)) for n in range(32)]


def native(elf):
    cases = inputs()
    p = subprocess.run([elf], input="".join(f"{s} {i}\n" for s, i in cases),
                       text=True, capture_output=True, check=True)
    expected = []
    for s, i in cases:
        word = (((s >> 18) ^ s) >> 27) & 0xffffffff
        count = s >> 59
        expected.append(f"{(s*6364136223846793005+i) % (1<<64)} "
                        f"{((word >> count) | (word << ((-count) % 32))) & 0xffffffff}")
    if p.stdout.splitlines() != expected:
        raise RuntimeError("downstream output differs")
    print(f"{len(cases)} native input pairs plus the probe's six reference outputs", flush=True)


def compare_packets(first, second):
    a, b = [json.loads((p / "receipt.json").read_text()) for p in (first, second)]
    if a["scope"] != "all-step-calls" or b["scope"] != a["scope"] or a["context_sha256"] != b["context_sha256"]:
        raise RuntimeError("expected the same reviewed call paths and surrounding image")
    if a["checker_sha256"] != b["checker_sha256"]:
        raise RuntimeError("the two gate executables differ")
    for name in ("Machine.lean", "Span.lean", "PcgCertificate.lean"):
        if (first / name).read_bytes() != (second / name).read_bytes():
            raise RuntimeError(f"proof implementation drifted: {name}")
    if a["source_sha256"] == b["source_sha256"] or a["body_sha256"] == b["body_sha256"]:
        raise RuntimeError("rewrite did not change both the source and the executed body")
    old, new = bytes.fromhex(a["body_hex"]), bytes.fromhex(b["body_hex"])
    changed = [(i, x, y) for i, (x, y) in enumerate(zip(old, new, strict=True)) if x != y]
    print("changed body bytes (offset, old, new):", changed, flush=True)


def frozen_proof(log, work):
    _, proof, _, _ = gate.cargo_inputs(log)
    env = environment(work)
    env["LEAN_PATH"] = str(proof)
    frozen = ROOT / "samples/pcg32/Pcg.lean"
    q = subprocess.run([env.get("ISORUST_LEAN", "lean"), frozen], cwd=work, env=env,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / "frozen-proof.log").write_text(q.stdout)
    if not q.returncode or "rfl" not in q.stdout:
        raise RuntimeError("expected old source proof to reject the rewrite at rfl")


def frame_refusals(log, packet, work):
    receipt = json.loads((packet / "receipt.json").read_text())
    image = bytearray((packet / "artifact.elf").read_bytes())
    displacement = receipt["file_offset"] + len(bytes.fromhex(receipt["body_hex"])) - 1
    if image[displacement] != 0xf4:
        raise RuntimeError("unexpected JNE displacement")
    image[displacement] = 0xf3
    changed = work / "different-backedge.elf"
    changed.write_bytes(image)
    cmd = [sys.executable, "-IB", HERE / "frame_gate.py", "--cargo-log", log]
    for name, scope, extra, reason in (
        ("whole-backedge", "whole-checksum", ["--artifact", changed], "differs from the Cargo executable"),
        ("backedge", "scalar-tail", ["--artifact", changed], "certificate rejected [FrameTail]"),
    ):
        out = work / name
        q = subprocess.run([*cmd, "--scope", scope, "--out", out, *extra],
                           text=True, capture_output=True, env=environment(work))
        (work / (name + ".log")).write_text(q.stderr)
        if not q.returncode or reason not in q.stderr or (out / "receipt.json").exists():
            raise RuntimeError(f"expected refusal for {name}: {q.stderr}")
        print(q.stderr.splitlines()[0], flush=True)


def stage(name, work):
    work.mkdir(parents=True, exist_ok=False)
    if name == "frame":
        log = build(work, ROOT, "3", "frame", "native_probe")
        cmd = [sys.executable, "-IB", HERE / "frame_gate.py", "--cargo-log", log]
        subprocess.run([*cmd, "--scope", "scalar-tail", "--out", work / "packet"], env=environment(work), check=True)
        subprocess.run([*cmd, "--scope", "whole-checksum", "--out", work / "whole"], env=environment(work), check=True)
        frame_refusals(log, work / "packet", work)
        subprocess.run([work / "target/release/examples/native_probe"], check=True)
        return
    crate = sdk_for(work, name == "rewrite")
    inline = name == "inline"
    log = build(work, crate, "3" if inline else "z")
    if name == "rewrite":
        frozen_proof(log, work)
    run_gate(log, work / "packet", "stdin-step" if inline else "all-step-calls")
    native(work / "target/release/examples/pcg32_probe")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stage", choices=("inline", "callable", "rewrite", "pair", "frame"))
    cli.add_argument("--work", type=Path, required=True, help="new directory for this stage")
    args = cli.parse_args()
    work = args.work.resolve()
    if args.stage == "pair":
        work.mkdir(parents=True, exist_ok=False)
        for name in ("callable", "rewrite"):
            stage(name, work / name)
        compare_packets(work / "callable/packet", work / "rewrite/packet")
    else:
        stage(args.stage, work)


if __name__ == "__main__":
    main()
