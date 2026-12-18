# IsoRust

IsoRust checks contracts for a small subset of Rust during `cargo build`. You write a Rust function and state its required behavior in Lean. The build checks the proof against the exact source bytes, then passes that snapshot to rustc.

**Research preview for x86-64 Linux** · [Download](https://github.com/cosidcx/isorust/releases) · [What is proved](#what-is-proved) · [ELF verification guide](audit/machine/FrameReview.md)

## A contract that can stop a build

The [example consumer](fixtures/cargo-consumer) requires `increment` to add one modulo 256 for every byte. In particular, `increment(255)` must return `0`.

```rust
pub fn increment(x: u8) -> u8 {
    ::iso_primitives::wrapping_add8(x, 1u8)
}
```

The [Lean contract](fixtures/cargo-consumer/Palette.lean) states that requirement in terms of the source snapshot. Addition on `UInt8` wraps at 256.

```lean
theorem next (x : UInt8) :
    IsoRust.sourceCall Tape.bytes "increment" .byte .byte x = some (x + 1) :=
  SourceAPI.increment x
```

Change `1u8` to `2u8` in [the Rust function](fixtures/cargo-consumer/policy.rs) and the proof fails. Replace the theorem with `True` and Lean can prove it, but Cargo still rejects the build. The consumer's [build script](fixtures/cargo-consumer/build.rs) pins the reviewed statement in [`claims.lock`](fixtures/cargo-consumer/claims.lock).

[Replay both failures](#replay-the-contract) in a disposable copy of the consumer.

## Run the bundled example

The [frame codec](samples/frame/src/kernel.rs) serializes a payload, parses the resulting bytes and checks a one-byte checksum. It uses fixed-width integers, an enum, pattern matching and borrowed slices. The caller handles I/O.

Clone the repository or unpack the [release archive](https://github.com/cosidcx/isorust/releases). The `REVISION` file identifies the source revision used to build the snapshot. The public repository has its own Git history.

On x86-64 Linux with glibc 2.34 or later and `libgcc_s.so.1`, run this command from the project root. The executable runs without Rust or Lean installed.

```sh
./release/native_probe
```

Expected output

```text
512 round trips, 3076 malformed cases, borrowed pointer identity, 0 allocations
```

## What is proved

| Scope | Guarantee | Assumptions and limits |
| --- | --- | --- |
| [Source](lean/IsoRust/Certificate.lean) | For every model input, each certified function agrees with IsoRust's typed interpreter on the exact Rust bytes. The consumer's theorem adds the application requirement. | Review the statement, its premises and the lock. The theorem uses the semantics of the [supported subset](lean/IsoRust/Syntax.lean). |
| [Frame codec](samples/frame/Wire.lean) | A successfully serialized frame parses back to its original kind and payload. Re-encoding an accepted frame reproduces its original bytes. | These are source-level properties. The model represents borrowed values by their contents. Rust checks lifetimes. |
| [Bundled executable](audit/machine/FrameCall.lean) | At one call to `serialize`, lengths 0–255 produce the source checksum with all slice reads in bounds. Lengths of 256 or more reach the rejection branch without reading the slice. | The theorem assumes a readable slice whose addresses do not wrap, the stated registers and relocation, a successful call and [handwritten x86 semantics](audit/machine/ChecksumX86.lean). It ends before the frame writes. |

The [Cargo integration](primitives/src/lib.rs) compiles the checked snapshot. Native execution relies on rustc and LLVM, the [reviewed primitives](primitives/implementation.rs), crate-wide macros and dependencies, the build script and the integrity of build outputs. The caller supplies the actual inputs and handles effects.

The build trusts Lean, its standard library and three allowed axioms (`propext`, `Classical.choice`, `Quot.sound`). Reading the input files, generating declarations and exporting them also rely on the verification tools. Correspondence to an independent ISA specification, other call sites and whole-program behavior remain open.

## Set up the verification tools

The walkthrough uses [Rust and Cargo 1.96.0](https://blog.rust-lang.org/2026/05/28/Rust-1.96.0/), the official Linux distribution of [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) with LeanChecker, Python 3.10 or later and a system C linker. The ELF replay also uses GNU objdump.

With rustup and [elan](https://github.com/leanprover/elan) installed, run the following from the project root.

```sh
rustup toolchain install 1.96.0 --profile minimal
export RUSTUP_TOOLCHAIN=1.96.0
elan toolchain install "$(cat lean-toolchain)"
```

If you installed the toolchains manually, put the Rust tools on `PATH` and set `ISORUST_LEAN` to the absolute path of the Lean executable.

All remaining checks work offline. Use a fresh work directory with a few GiB of free space. If your temporary directory is a small RAM disk, point `TMPDIR` to a disk-backed directory first. Keep the same shell open for the commands below.

```sh
export ISORUST_LEAN="$("${ISORUST_LEAN:-lean}" --print-prefix)/bin/lean"
"$ISORUST_LEAN" --version
rustc --version
work=$(mktemp -d "${TMPDIR:-$PWD/..}/isorust-review.XXXXXXXX")
```

## Replay the contract

```sh
python3 -IB scripts/isolated_sdk.py --review-contract --work "$work/contract"
```

The script starts with empty Cargo and proof caches, builds an external consumer and checks the bytes named in rustc's dependency file against the Lean input. It runs both caller scopes on all 256 byte values. The example deliberately uses `HIGHLIGHT` as a pattern binding, so rustc warns about its name and the unreachable fallback.

Expect four matched claims and two rejected builds.

| Edit | Why the build stops | Diagnostic under `$work/contract/` |
| --- | --- | --- |
| Add two instead of one | The original proof fails in `DomainContract`. | `changed-source.log` |
| Replace `Palette.next` with `True` | The claim lock detects the changed statement. The export check also rejects the resulting proof directory. | `weakened-claim.log` |

Both failures keep the last accepted snapshot and claim report. Check the exit status because an old `checked.rs` may still be present. The script restores the original inputs and rebuilds before it writes `proof.path`.

After the script prints `Review complete`, inspect the accepted claims.

```sh
proof=$(cat "$work/contract/proof.path")
cat "$proof/../claims.txt"
```

To run just the unmodified consumer, use `CARGO_TARGET_DIR="$work/direct" cargo run --release --locked --offline --manifest-path fixtures/cargo-consumer/Cargo.toml`. The [caller](fixtures/cargo-consumer/src/main.rs) contains the native assertions.

### Check the proofs with a second kernel

```sh
python3 -IB scripts/check_export.py consumer "$proof" --work "$work/external-source"
```

A failed build can leave new proof objects beside a previous claim report. Before invoking `leanexport`, the [export script](scripts/check_export.py) checks the candidate lock against the bundled lock, matches the Rust bytes to the published snapshot and verifies module receipts and object hashes against the last successful build.

[Nanoda](https://github.com/ammkrn/nanoda_lib) checks the four palette theorems, the source bindings (`originalTape`, `checkedSnapshot`) and `IsoRust.compiler_sound` with their dependencies. Expect `Checked 5961 declarations with no errors`. In `$work/external-source/`, inspect `checker.json` for the axiom policy and `checked.txt` for the exact statements. Check that `Palette.next` specifies addition by one for every byte.

### Compare rustc with the interpreter

```sh
python3 -IB scripts/conformance.py --objects "$proof" --control-expressions --work "$work/expressions"
```

The [native runner](scripts/conformance.py) and [Lean evaluator](lean/Conformance.lean) read the same generated Rust files. Expect 180 expressions × 216 inputs, or 38,880 matching outputs in each of the debug and optimized builds. This finite comparison tests nested control flow and operator precedence. Compare `whole_if_or` with `or_in_else` in the [expression corpus](fixtures/language/control-expressions.tsv) to see how moving an operator changes the result.

## Verify the bundled ELF

This check runs independently of the consumer example. It reconstructs the proof from the executable, the checked Rust snapshot and the release manifest. Allow about an hour.

```sh
python3 -IB audit/machine/frame_review.py verify release --work "$work/elf-proof"
```

Success ends with `VERIFIED FrameCall.certified`. The generated `verification.json` records the ELF digest, theorem, axioms and 132 replayed modules. After verification succeeds, run the second kernel on the exported theorem and its dependencies.

```sh
python3 -IB scripts/check_export.py frame "$work/elf-proof" --work "$work/external-frame"
```

Expect `Checked 30712 declarations with no errors`. The reference run took about 31 minutes for proof reconstruction and LeanChecker replay, then six minutes for nanoda. Both kernels use the same x86 model.

To reproduce the executable byte for byte or run the three rejection tests, follow the [ELF verification guide](audit/machine/FrameReview.md).

## License

IsoRust uses the [MIT license](LICENSE). The PCG32 example retains its [upstream notice](samples/pcg32/LICENSE-MIT). The archive includes the [Rust standard library notices](release/COPYRIGHT-library.html) for the native executable.
