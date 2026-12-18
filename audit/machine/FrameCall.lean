import FrameWhole
import CallImage

namespace FrameCall
open X86 Checksum
set_option maxRecDepth 16384

private def le : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * le xs

/-- Recognize the two reviewed sequences. Both copy R14 to RDX and R12 to RCX.
    The RIP used by the GOT load can precede the end of the CALL. -/
private def callDisp : List UInt8 → Option (Nat × Nat × Word)
  | [0x4c,0x89,0xf2,0x4c,0x89,0xe1,0xff,0x15,a,b,c,d] =>
    some (12, 12, (BitVec.ofNat 32 (le [a,b,c,d])).signExtend 64)
  | [0x4c,0x89,0xf2,0x4c,0x89,0xe1,0x48,0x8b,0x2d,a,b,c,d,0xff,0xd5] =>
    some (13, 15, (BitVec.ofNat 32 (le [a,b,c,d])).signExtend 64)
  | _ => none

structure Handoff where
  ip : Word
  rdx : Word
  rcx : Word
  returnAddress : Word

/-- Successful loader relocation and ordinary CALL, projected to the checksum inputs.
    A RELATIVE entry with symbol index zero stores load base + addend in r_offset. -/
def enter (code rela : List UInt8) (site : Nat) (base r14 r12 : Word) : Option Handoff := do
  let (loadEnd, callEnd, disp) ← callDisp code
  guard (rela.length == 24 && le ((rela.drop 8).take 8) == 8)
  let slot := BitVec.ofNat 64 (le (rela.take 8))
  guard (BitVec.ofNat 64 (site + loadEnd) + disp == slot)
  return ⟨addr base (le (rela.drop 16)), r14, r12, addr base (site + callEnd)⟩

def runFromCaller (base r14 r12 : Word) (m : Mem) (scratch : Nat → UInt8) : Option Result :=
  match enter CallImage.caller CallImage.relocation CallImage.site base r14 r12 with
  | none => none
  | some h =>
    if h.ip = addr base ChecksumImage.entry then
      execute ChecksumImage.bytes ChecksumImage.chunks ChecksumImage.entry ChecksumImage.skip
        ChecksumImage.stop base h.rdx h.rcx.toNat m scratch
    else none

/-- Fixed reviewer statement. Readable slice and nonwrapping addresses describe
    memory at callee entry, after CALL has pushed its return address. -/
theorem certified (xs : List UInt8) (m : Mem) (r14 r12 base : Word) (scratch : Nat → UInt8)
    (lengthArg : r12.toNat = xs.length) (readable : slice m r14 xs)
    (nowrap : r14.toNat + xs.length ≤ 2^64) :
    enter CallImage.caller CallImage.relocation CallImage.site base r14 r12 =
      some ⟨addr base ChecksumImage.entry, r14, r12, addr base CallImage.resume⟩ ∧
    (if xs.length < 256 then
      ∃ result rs, runFromCaller base r14 r12 m scratch =
        some (.ready (addr base (ChecksumImage.entry + ChecksumImage.stop)) [0,0,0,result] rs) ∧
        safe m r14 xs rs ∧
        IsoRust.sourceCall (include_iso_bytes "input.rs") "checksum" (.ref (.list .byte)) .byte xs =
          some result ∧ result = xs.foldl (· + ·) 0
     else runFromCaller base r14 r12 m scratch =
        some (.skipped (addr base (ChecksumImage.entry + ChecksumImage.skip)) [])) := by
  have arrived : enter CallImage.caller CallImage.relocation CallImage.site base r14 r12 =
      some ⟨addr base ChecksumImage.entry, r14, r12, addr base CallImage.resume⟩ := by rfl
  refine ⟨arrived, ?_⟩
  have body := FrameWhole.certified xs m r14 r12 base scratch lengthArg readable nowrap
  have runEq : runFromCaller base r14 r12 m scratch =
      execute ChecksumImage.bytes ChecksumImage.chunks ChecksumImage.entry ChecksumImage.skip
        ChecksumImage.stop base r14 r12.toNat m scratch := by
    simp only [runFromCaller, arrived, ↓reduceIte]
  rw [runEq]
  dsimp only at body
  split <;> rename_i threshold
  · rw [ite_eq_left threshold] at body
    obtain ⟨result, rs, ran, bounds, source⟩ := body
    exact ⟨result, rs, ran, bounds, source, Option.some.inj (source.symm.trans (ChecksumSource.sum_spec xs))⟩
  · rw [ite_eq_right threshold] at body
    exact body

#print axioms certified
end FrameCall
