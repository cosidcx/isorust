import IsoRust.Syntax
namespace IsoRust

/-- The literal decoder must preserve the numeric value of every direct ASCII byte.
    This contract is independent of the emitter and includes both mutation witnesses. -/
theorem direct_byte (c : Char) (tail : List Char)
    (lo : 32 ≤ c.toNat) (hi : c.toNat < 127) (quote : c ≠ '\'') (slash : c ≠ '\\') :
    readByte (c :: '\'' :: tail) = .ok (c.toNat.toUInt8,tail) := by
  simp [readByte, lo, hi, quote, slash]

theorem distinct_punctuation :
    readByte ['.','\''] = .ok (46,[]) ∧ readByte ['!','\''] = .ok (33,[]) := ⟨rfl,rfl⟩
end IsoRust
