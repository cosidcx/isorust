"""Recheck named preview theorems and their transitive dependencies with an external kernel."""
import argparse
from contextlib import contextmanager, nullcontext
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from proof_inventory import checked_inventory, published_modules


@contextmanager
def reviewed_consumer(proof):
    """Keep the same Cargo gate generation locked from validation through leanexport."""
    out = proof.parent
    if proof.name != "proof":
        raise ValueError("expected the Cargo proof directory recorded in proof.path")
    with (out / "gate.lock").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_SH)
        # On rejection the candidate lock and objects can be newer than claims.json.
        reviewed = ROOT / "fixtures/cargo-consumer/claims.lock"
        if (out / "claims.candidate.lock").read_bytes() != reviewed.read_bytes():
            raise ValueError("consumer claim lock mismatch with the reviewed preview")
        claims = json.loads((out / "claims.json").read_bytes())
        source = (out / "checked.rs").read_bytes()
        if (claims["locked"] is not True or claims["source_sha256"] != hashlib.sha256(source).hexdigest()
                or (proof / "input.rs").read_bytes() != source):
            raise ValueError("proof input differs from the published, locked Rust snapshot")
        checked_inventory(out, published_modules(out))
        yield


def check(proof, work, scope):
    proof = proof.resolve(strict=True)
    if scope == "consumer":
        modules = ["DomainContract", "Seal"]
        theorems = ["Palette.next", "Palette.mark", "Palette.width", "Palette.colour",
                    "checkedSnapshot", "originalTape", "IsoRust.compiler_sound"]
        guard = reviewed_consumer(proof)
    else:
        modules = ["FrameCall"]
        theorems = ["FrameCall.certified"]
        guard = nullcontext()
    lean = os.environ.get("ISORUST_LEAN", "lean")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    env = dict(os.environ, LEAN_PATH=str(proof), LEAN_SYSROOT=str(prefix),
               PATH=str(prefix / "bin") + os.pathsep + os.environ["PATH"])
    work = work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    with guard, (work / "export.ndjson").open("wb") as output:
        subprocess.run([prefix / "bin/leanexport", *modules, "--", *theorems], cwd=work, env=env,
                       stdout=output, check=True)
    config = dict(export_file_path="export.ndjson", permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
                  unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                  pp_declars=theorems, pp_to_stdout=True, print_success_message=True)
    (work / "checker.json").write_text(json.dumps(config, indent=2) + "\n")
    result = work / "checked.txt"
    with result.open("w") as output:
        subprocess.run([prefix / "bin/nanoda_bin", "checker.json"], cwd=work, stdout=output, check=True)
    report = result.read_text()
    reported = re.findall(r"^theorem ([^\s:(]+)", report, re.MULTILINE)
    if set(reported) != set(theorems):
        raise ValueError(f"external checker printed {reported}, expected {theorems}")
    print(report.splitlines()[-1])
    print("Rechecked " + ", ".join(reported), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("scope", choices=["consumer", "frame"])
    cli.add_argument("proof", type=Path, help="proof directory from the corresponding successful preview replay")
    cli.add_argument("--work", type=Path, required=True, help="new directory for the export and checker report")
    args = cli.parse_args()
    try:
        check(args.proof, args.work, args.scope)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        cli.exit(1, f"REJECTED: {error}\n")
