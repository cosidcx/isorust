"""Exercise a fresh Cargo consumer on the host, or build it and both samples in an isolated offline SDK."""
import argparse
import filecmp
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1]


def toml_path(path):
    # TOML expects Unicode scalars. JSON's ASCII mode emits surrogate pairs above U+FFFF.
    return json.dumps(str(path), ensure_ascii=False).replace("\x7f", r"\u007f")


def stage_consumer(consumer, sdk):
    # The consumer owns its manifest and lockfile outside the SDK workspace.
    shutil.copytree(ROOT / "fixtures/cargo-consumer", consumer, dirs_exist_ok=True,
                    ignore=shutil.ignore_patterns("Cargo.toml", "Cargo.lock", "target"))
    (consumer / "Cargo.toml").write_text(f"""[package]
name = "scope-consumer"
version = "0.1.0"
edition = "2021"
[workspace]
[dependencies]
iso_primitives = {{path = {toml_path(sdk / "primitives")}}}
[build-dependencies]
isorust-build = {{path = {toml_path(sdk)}}}
""", encoding="utf-8")


def build_consumer(consumer, env):
    args = ["cargo", "build", "--release", "--offline", "--locked", "--message-format=json-render-diagnostics"]
    result = subprocess.run(args, cwd=consumer, env=env, check=True, stdout=subprocess.PIPE, text=True)
    messages = [json.loads(line) for line in result.stdout.splitlines()]
    binary, = (m for m in messages if m.get("executable") and "bin" in m["target"]["kind"])
    out, = (Path(m["out_dir"]) for m in messages if m["reason"] == "build-script-executed"
            and m["package_id"] == binary["package_id"])
    checked = out / "checked.rs"
    assert checked.read_bytes() == (out / "proof/input.rs").read_bytes() == (consumer / "policy.rs").read_bytes()
    assert (out / "proof/DomainSeal.receipt").is_file()
    exe = Path(binary["executable"])
    # Cargo copies or hardlinks rustc's hashed executable to the public path.
    # A reused target directory may also contain binaries built with other flags.
    crate = binary["target"]["name"].replace("-", "_")
    dep_infos = (exe.parent / "deps").glob(f"{crate}-*.d")
    active = [d for d in dep_infos if d.with_suffix(exe.suffix).is_file()
              and filecmp.cmp(exe, d.with_suffix(exe.suffix), shallow=False)]
    assert any(str(checked) + ":" in d.read_text().replace(r"\ ", " ").splitlines() for d in active), checked
    subprocess.run([exe], check=True)
    print("rustc compiled the byte-identical checked.rs:", checked, flush=True)
    return checked, binary["fresh"]


def review_contract(consumer, work):
    """Replay the shipped lock, then ask Cargo to build two changed contracts."""
    fixture = ROOT / "fixtures/cargo-consumer"
    shutil.copyfile(fixture / "Cargo.lock", consumer / "Cargo.lock")
    env = dict(os.environ, CARGO_HOME=str(work / "cargo-home"), CARGO_TARGET_DIR=str(work / "target"),
               CARGO_BUILD_BUILD_DIR=str(work / "target"), ISORUST_CACHE_DIR="", CARGO_INCREMENTAL="0")
    env.pop("ISORUST_ACCEPT_CLAIMS", None)
    checked, _ = build_consumer(consumer, env)
    out = checked.parent
    report = (out / "claims.json").read_bytes()
    reviewed = (fixture / "claims.lock").read_bytes()
    claims = json.loads(report)
    assert claims["locked"] and len(claims["claims"]) == 4
    assert (out / "claims.candidate.lock").read_bytes() == reviewed
    example = json.loads((fixture / "claims.example.json").read_bytes())
    for field in ("source_sha256", "sdk_lean_library_sha256", "sdk_audited_primitives_sha256"):
        if example[field] != claims[field]:
            raise ValueError(f"stale claims.example.json: {field} differs from the cold build")
    rows = (out / "dependencies.tsv").read_text().splitlines()[1:]
    assert rows and all(row.split("\t")[2] == "checked" for row in rows)
    print(f"Checked {len(rows)} modules cold. Four reviewed claims matched.", flush=True)

    policy = consumer / "policy.rs"
    contract = consumer / "Palette.lean"
    source = policy.read_bytes()
    original = contract.read_text()

    def refused(log_name, reason, *details):
        run = subprocess.run(["cargo", "build", "--release", "--locked", "--offline"], cwd=consumer,
                             env=env, capture_output=True, text=True)
        log = work / log_name
        log.write_text(run.stderr)
        if run.returncode == 0 or any(text not in run.stderr for text in (reason, *details)):
            raise RuntimeError(f"expected {reason}, Cargo exited {run.returncode}\n{run.stderr}")
        assert checked.read_bytes() == source and (out / "claims.json").read_bytes() == report
        assert (consumer / "claims.lock").read_bytes() == reviewed
        print(f"Cargo refused the build ({reason}). Prior snapshot and lock retained. See {log}", flush=True)

    add_one = b"wrapping_add8(x, 1u8)"
    start = original.index("theorem next")
    end = original.index("end Palette", start)
    assert source.count(add_one) == 1
    try:
        policy.write_bytes(source.replace(add_one, b"wrapping_add8(x, 2u8)"))
        refused("changed-source.log", "certificate rejected [DomainContract]")
        contract.write_text(original[:start] + "theorem next : True := trivial\n" + original[end:])
        refused("weakened-claim.log", "claim lock mismatch", "Palette.next")
        # DomainContract.olean now proves True while the previous report is still on disk.
        rejected = work / "rejected-export"
        result = subprocess.run([sys.executable, "-IB", ROOT / "scripts/check_export.py", "consumer",
                                 out / "proof", "--work", rejected], capture_output=True, text=True)
        if (result.returncode == 0 or "consumer claim lock mismatch" not in result.stderr
                or (rejected / "export.ndjson").exists()):
            raise RuntimeError(f"expected rejection before export\n{result.stdout}\n{result.stderr}")
        print("Rejected the weakened claim before export.", flush=True)
    finally:
        policy.write_bytes(source)
        contract.write_text(original)
    build_consumer(consumer, env)
    (work / "proof.path").write_text(str(out / "proof") + "\n")
    print("Review complete. Proof objects in", out / "proof", flush=True)


def check_host_consumer(consumer, work):
    env = dict(os.environ, CARGO_HOME=str(work / "host-cargo"), CARGO_TARGET_DIR=str(work / "host-target"))
    subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=consumer, env=env, check=True)
    snapshot, _ = build_consumer(consumer, env)
    lean = env.get("ISORUST_LEAN") or "lean"
    subprocess.run([lean, consumer / "NameChecks.lean"], check=True,
                   env=dict(env, LEAN_PATH=str(snapshot.parent / "proof")))

    # Change only the external caller: a renamed import and a local constant
    # take the place of the imported HIGHLIGHT. Rebuild the same Cargo target.
    entry = consumer / "src/main.rs"
    source = entry.read_text()
    old = "use palette::ACCENT as HIGHLIGHT;"
    assert source.count(old) == 1
    entry.write_text(source.replace(old, "use palette::ACCENT as BRAND;\n    const HIGHLIGHT: u8 = BRAND;"))
    after, fresh = build_consumer(consumer, env)
    assert after == snapshot and not fresh, "the caller edit must compile against the same snapshot"
    print("caller import edit recompiled and matched the palette contract", flush=True)
    check_native_types(consumer, env, snapshot.with_name("checked-types.rs").read_bytes())


def check_native_types(consumer, env, previous_types):
    policy = consumer / "policy.rs"
    with policy.open("a") as f:
        f.write("""
#[derive(Debug, PartialEq, Eq)]
pub struct Owned { pub bytes: Vec<u8> }
pub struct Ticket(pub u8);
pub enum Choice { Ready, Waiting }
#[derive(Copy, Debug, Clone, Eq, PartialEq,)]
pub enum Light { On, Off }
pub fn select(a: bool, b: bool, c: bool) -> bool {
    if if a { b } else { c } && b { a } else { c }
}
""")
    entry = consumer / "src/main.rs"
    good = entry.read_text().replace("fn main() {", """fn main() {
    use plain::kernel::{Light, Owned};
    let value = Light::On;
    assert_eq!((value, value), (Light::On, Light::On));
    let owned = Owned { bytes: vec![1] };
    assert_eq!(format!("{owned:?}"), "Owned { bytes: [1] }");
    assert_eq!(owned.bytes, vec![1]);
    assert_eq!(plain::kernel::Ticket(7).0, 7);
    for a in [false, true] {
        for b in [false, true] {
            for c in [false, true] {
                let test = (if a { b } else { c }) && b;
                assert_eq!(plain::kernel::select(a, b, c), if test { a } else { c });
            }
        }
    }
""")
    entry.write_text(good)
    checked, _ = build_consumer(consumer, env)
    equal = """import Seal
open IsoRust
example (a b c : Bool) :
    sourceCall Tape.bytes "select" (.pair .flag (.pair .flag .flag)) .flag (a,b,c) =
      some (if (if a then b else c) && b then a else c) := by
  rw [SourceAPI.select]
  cases a <;> cases b <;> cases c <;> rfl
"""
    subprocess.run([env.get("ISORUST_LEAN") or "lean", "--stdin"], input=equal, text=True,
                   env=dict(env, LEAN_PATH=str(checked.parent / "proof")), check=True)
    args = ["cargo", "check", "--release", "--offline", "--locked"]
    inventory = checked.with_name("checked-types.rs")
    current_types = inventory.read_bytes()
    try:
        inventory.write_bytes(previous_types)
        mismatch = subprocess.run(args, cwd=consumer, env=env, text=True, capture_output=True)
        assert mismatch.returncode and "IsoRust snapshot mismatch" in mismatch.stderr, mismatch.stderr
    finally:
        inventory.write_bytes(current_types)
    try:
        types = ["Owned", "Ticket", "Choice"]
        entry.write_text(good + "".join(
            f"\nimpl Drop for plain::kernel::{name} {{ fn drop(&mut self) {{}} }}\n"
            for name in types))
        result = subprocess.run(args, cwd=consumer, env=env, text=True, capture_output=True)
        assert result.returncode and result.stderr.count("error[E0119]") == len(types), result.stderr
        for name in types:
            assert any("IsoRustKernelTypeWithoutDrop" in line and name in line
                       for line in result.stderr.splitlines()), result.stderr
    finally:
        entry.write_text(good)
    subprocess.run(args, cwd=consumer, env=env, check=True)
    accepted = policy.read_bytes()
    published_times = [p.stat().st_mtime_ns for p in (checked, inventory)]
    try:
        policy.write_bytes(accepted.replace(b"Copy, Debug, Clone", b"Copy, Hash, Clone"))
        denied = subprocess.run(args, cwd=consumer, env=env, text=True, capture_output=True)
        assert denied.returncode and "supported derives" in denied.stderr, denied.stderr
        assert checked.read_bytes() == accepted
    finally:
        policy.write_bytes(accepted)
    subprocess.run(args, cwd=consumer, env=env, check=True)
    assert published_times == [p.stat().st_mtime_ns for p in (checked, inventory)]
    print("final crate checked enum, named and tuple struct destructors; owned fields and standard derives passed", flush=True)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--work",type=Path)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument("--mount-test",action="store_true",help="also run the built Linux namespace probe on host-owned disposable fixtures")
    mode.add_argument("--host-consumer",action="store_true",help="run the external consumer and verify rustc inputs on the current host")
    mode.add_argument("--review-contract",action="store_true",help="cold replay of the shipped consumer and two refusal checks in a new work directory")
    args=ap.parse_args()
    work=(args.work or Path(tempfile.mkdtemp(prefix="isorust-clean-sdk-"))).resolve()
    work.mkdir(parents=True,exist_ok=True)
    stamp=work/".isorust-sdk-test"
    if any(work.iterdir()) and (args.review_contract or not stamp.exists()):ap.error("use a dedicated empty directory")
    stamp.touch()
    consumer=work/"consumer"
    stage_consumer(consumer, ROOT if args.host_consumer or args.review_contract else Path("/isorust"))
    if args.review_contract:
        review_contract(consumer, work)
        return
    if args.host_consumer:
        check_host_consumer(consumer, work)
        return
    lean=os.environ.get("ISORUST_LEAN") or shutil.which("lean")
    tool=Path(subprocess.check_output([lean,"--print-prefix"],text=True).strip()).resolve()
    rust=Path(subprocess.check_output(["rustc","--print","sysroot"],text=True).strip()).resolve()
    program="""
set -eu
test ! -e /mnt
for p in charon aeneas z3 python3 rustup; do if command -v "$p"; then exit 77; fi; done
case "$(rustc --version)" in *nightly*|*beta*) exit 78;; esac
rustc --version
lean --version
cargo generate-lockfile --offline --manifest-path /work/consumer/Cargo.toml
cargo run --offline --locked --release --manifest-path /work/consumer/Cargo.toml
cargo build --offline --locked --release --manifest-path /isorust/Cargo.toml -p isorust-overlay -p isorust-frame --examples
/work/target/release/examples/native_probe
"""
    bwrap=["bwrap","--unshare-all","--die-with-parent","--new-session","--cap-drop","ALL",
           "--ro-bind","/usr","/usr","--symlink","usr/lib","/lib","--symlink","usr/lib","/lib64","--symlink","usr/bin","/bin",
           "--dev","/dev","--proc","/proc","--tmpfs","/tmp","--dir","/tools","--dir","/tools/os",
           "--ro-bind",str(rust),"/tools/rust","--ro-bind",str(tool),"/tools/lean","--ro-bind",str(ROOT),"/isorust","--bind",str(work),"/work"]
    for exe in ["cc","ld","as","ar"]:
        bwrap+=["--symlink","/usr/bin/"+exe,"/tools/os/"+exe]
    bwrap+=["--clearenv","--setenv","HOME","/tmp","--setenv","PATH","/tools/rust/bin:/tools/lean/bin:/tools/os",
            "--setenv","CARGO_HOME","/tmp/cargo","--setenv","CARGO_TARGET_DIR","/work/target","--setenv","CARGO_BUILD_JOBS","2",
            "--setenv","ISORUST_LEAN","/tools/lean/bin/lean","--setenv","RUSTC","/tools/rust/bin/rustc","--chdir","/work",
            "--","/usr/bin/sh","-c",program]
    subprocess.run(bwrap,check=True)
    if args.mount_test:
        fixture=Path(tempfile.mkdtemp(dir=work,prefix="overlay-"))
        subprocess.run([work/"target/release/examples/bwrap_probe",fixture],check=True)
    print("isolated artifacts:",work,flush=True)
if __name__=="__main__":main()
