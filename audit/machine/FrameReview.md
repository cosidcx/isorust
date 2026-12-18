# Verify the checksum in the bundled x86-64 executable

This guide follows one call from `native_probe::main` into `serialize`. The release manifest identifies the entire ELF file. The theorem covers the call, the length check and the checksum calculation up to one of two endpoints. All addresses in the manifest are relative to the load base of the position-independent executable.

## Replay the proof

Use x86-64 Linux, Python 3.10 or later, GNU objdump and the official Lean 4.36.0 distribution with LeanChecker. Put `lean` on `PATH` or set `ISORUST_LEAN` to its absolute path. Rust is only needed for the optional rebuild.

Run the following from the project root. Use a fresh work directory with a few GiB of free space.

```sh
work=$(mktemp -d "${TMPDIR:-$PWD/..}/isorust-frame.XXXXXXXX")
python3 -IB audit/machine/frame_review.py verify release --work "$work/proof"
```

A successful run exits with status zero and prints a final line starting with `VERIFIED FrameCall.certified`. The file `$work/proof/verification.json` records the executable and source digests, call site, theorem, axioms and modules replayed. On failure, check standard error and the files under `$work/proof/log/`.

The verifier reads three inputs from the supplied data directory.

| File | Use |
| --- | --- |
| `release/native_probe` | The ELF program headers, dynamic relocations and instruction bytes determine the call and checksum code. |
| `release/checked.rs` | The verifier reconstructs the source proofs from these Rust bytes. |
| `release/release.json` | The verifier compares the manifest with the file digests, call site, endpoints and verifier identity derived during this run. |

Verification works offline. The verifier regenerates the instruction table and the proofs for lengths 0 through 255, then compiles the project modules from source and replays each one with LeanChecker. You can run the check without the producer's Cargo logs, proof cache or previous verification results.

To use a separately reviewed copy of the verifier, replace `release` in the command with the path to the data directory. The `verifier_sha256` field covers the verification code, theorem and semantics. If you need to authenticate the publisher, obtain the verifier or archive digest through an independent trusted channel.

## Read the theorem

At the selected call site, the instructions move the slice pointer from R14 to RDX and its length from R12 to RCX. Lean checks the RIP-relative displacement of the load from the global offset table (GOT) and the slot address, relocation type, symbol index and addend of the corresponding `Elf64_Rela` entry.

Under the loader model, a successful CALL reaches the verified entry of `serialize`. The return address points to the next instruction in the caller. The memory in the theorem is the memory at callee entry, after CALL has pushed the return address. The slice must be readable, its addresses must fit without wrapping, and RCX must equal its length.

| Slice length | Endpoint and result |
| --- | --- |
| 0–255 bytes | Execution reaches `stop_rva`. The low three bytes of EDI are zero. The high byte equals the sum of the payload bytes modulo 256 and the result of evaluating `checksum` on the Rust snapshot in IsoRust. Every slice read stays in bounds across its full width. |
| 256 bytes or more | Execution reaches the rejection branch at `skip_rva` without reading the slice. |

The theorem starts with the specified values in R14 and R12. Other calls, the Rust return value, subsequent frame writes and I/O fall outside its scope. Actual execution assumes executable code, correct loader relocation, intact code and GOT entries, a working call stack and a processor that follows the modeled instruction semantics.

### Inspect the implementation

All files in the list below are under `audit/machine/`.

- Start with `certified` and `enter` in `FrameCall.lean` to see the statement and the call model.
- Read `execute` and `safe` in `ChecksumSound.lean` for the result and bounds on every read.
- Inspect `ChecksumX86.lean` for instruction decoding and single-step semantics. Comparing this model with an independent ISA specification remains open, particularly for vector additions, wide loads, horizontal reductions and conditional branches.
- See `frame_call.py` for how the verifier finds the raw bytes in the loader's tables. The reviewed call boundaries and digests of the surrounding image are in `checksum-layout-baseline.json`.

Verification trusts file I/O and hashing, the verifier, IsoRust's source semantics and the Lean toolchain. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

References include [ELF dynamic linking](https://gabi.xinuos.com/elf/08-dynamic.html), [x86-64 relocations](https://docs.oracle.com/cd/E19120-01/open.solaris/819-0690/chapter6-54839/index.html) and the [Intel instruction manuals](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html).

## Rebuild the executable

The reference build used stable Rust and Cargo 1.96.0 for `x86_64-unknown-linux-gnu` on Arch Linux with GCC `16.2.1+r23+gd564253eb6c8-1`, glibc `2.44+r95+ga19add984c22-1` and binutils `2.47-4`. The build uses `cargo build --release --locked --offline` with two `--remap-path-prefix` flags to give the source and target directories stable paths.

Run these commands from the project root using the work directory created above.

```sh
python3 -IB audit/machine/frame_review.py rebuild release --work "$work/build"
"$work/build/target/release/examples/native_probe"
```

`REPRODUCED` means the entire rebuilt ELF and the `checked.rs` named in rustc's dependency file match the supplied files byte for byte. A different linker environment may produce a different ELF. In that case the rebuild command reports the actual digest and exits with a nonzero status. The proof replay above always checks the supplied executable.

The frame build warns that its ten named application theorems have no claim lock. The independent ELF verifier fixes the theorem it checks to `FrameCall.certified`.

## Run the rejection tests

After a successful verification, use the same proof directory.

```sh
python3 -IB audit/machine/frame_review_controls.py release --proof "$work/proof"
```

Expect three refusals.

1. Changing the endpoint in the manifest fails the identity check.
2. Substituting a different valid relocation from the same ELF fails the call-site theorem.
3. Changing the initial checksum value in Rust fails the source checksum theorem even after the source digest has been updated.
