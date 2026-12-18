import ChecksumSound
import ChecksumBinding
import ChecksumCases
import ChecksumSource
namespace FrameWhole
open Checksum X86
/-- The guarded checksum inside serialize. On the eligible edge the full EDI
    at the header-building continuation and every read are specified. On the
    oversized edge execution reaches the None block without touching the slice. -/
def Contract (source bytes : List UInt8) (chunks : List (List UInt8)) (entry skip stop : Nat) : Prop :=
  ∀ (xs : List UInt8) (m : Mem) (ptr rcx loadBase : Word)
    (scratch : Nat → UInt8), rcx.toNat = xs.length → slice m ptr xs →
    ptr.toNat + xs.length ≤ 2^64 →
    let call := execute bytes chunks entry
      skip stop loadBase ptr rcx.toNat m scratch
    if xs.length < 256 then
      ∃ result rs, call = some (.ready (addr loadBase (entry+stop))
                    [0,0,0,result] rs) ∧ safe m ptr xs rs ∧
        IsoRust.sourceCall source "checksum" (.ref (.list .byte)) .byte xs = some result
    else call = some (.skipped (addr loadBase (entry+skip)) [])

theorem establish (source bytes : List UInt8) (chunks : List (List UInt8)) (entry skip stop : Nat) (table : Table)
    (link : linked bytes chunks = some table)
    (covered : ∀ n, n < 256 → checked table skip stop n = true)
    (bypass : ∀ n, 256 ≤ n → ∃ s, run table skip stop n 160 {} = some (.skipped s) ∧ s.pc = skip ∧ s.reads = [])
    (src : ∀ xs, IsoRust.sourceCall source "checksum" (.ref (.list .byte)) .byte xs = some (xs.foldl (·+·) 0)) :
    Contract source bytes chunks entry skip stop := by
  intro xs m ptr rcx loadBase scratch lengthArg readable nowrap
  dsimp only
  rw [lengthArg]
  split
  · rename_i small
    obtain ⟨rs, ran, safeReads⟩ := sound bytes chunks entry skip stop table loadBase ptr xs m scratch
      link (covered xs.length small) readable nowrap
    exact ⟨_,rs,ran,safeReads,src xs⟩
  · rename_i big
    obtain ⟨s, ran, atSkip, empty⟩ := bypass xs.length (by omega)
    simp only [execute, link, Bind.bind, Option.bind, ran, empty, atSkip]
    rfl

theorem certified : Contract (include_iso_bytes "input.rs") ChecksumImage.bytes ChecksumImage.chunks
    ChecksumImage.entry ChecksumImage.skip ChecksumImage.stop :=
  establish (include_iso_bytes "input.rs") ChecksumImage.bytes ChecksumImage.chunks
    ChecksumImage.entry ChecksumImage.skip ChecksumImage.stop ChecksumTable.code ChecksumTable.validated
    ChecksumCases.covered ChecksumCases.bypass ChecksumSource.sum_spec

#print axioms certified
end FrameWhole
