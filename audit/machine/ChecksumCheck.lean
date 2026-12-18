import ChecksumX86

namespace Checksum

/-- Each stable partition preserves the multiset. Equality with range, not
    a checksum or fingerprint of the indices, certifies exact multiplicity. -/
def order : List Nat → List Nat → List Nat
  | [], xs => xs
  | bit :: bits, xs =>
    let low := fun i : Nat => i &&& bit == 0
    order bits (xs.filter low ++ xs.filter (fun i => !low i))

theorem order_perm (bits xs : List Nat) : (order bits xs).Perm xs := by
  induction bits generalizing xs with
  | nil => exact .refl _
  | cons b bs ih => exact (ih _).trans (List.filter_append_perm _ _)

abbrev bits := [1,2,4,8,16,32,64,128]

def checkByte (e : B) (indices : List Nat) : Bool :=
  match e.form with
  | none => false
  | some f => f.bias == 0 && order bits f.ids == indices

theorem checkByte_sound (e : B) (ids : List Nat) (r old : Nat → UInt8)
    (ok : checkByte e ids = true) : e.eval r old = total r ids := by
  cases h : e.form with
  | none => simp [checkByte,h] at ok
  | some f =>
    obtain ⟨bias, sorted⟩ : f.bias = 0 ∧ order bits f.ids = ids := by simpa [checkByte,h] using ok
    rw [e.form_sound r old f h, bias, UInt8.zero_add, ← sorted]
    exact total_perm r (order_perm ..).symm

def bounded (n : Nat) (q : Read) := decide (0 < q.2 ∧ q.1 + q.2 ≤ n)

def checked (t : Table) (skip stop n : Nat) : Bool :=
  match run t skip stop n 160 {} with
  | some (.ready s) => s.pc == stop && s.reads.all (bounded n) &&
    checkByte (lane s.di 0) [] && checkByte (lane s.di 1) [] &&
    checkByte (lane s.di 2) [] && checkByte (lane s.di 3) (List.range n)
  | _ => false

def linked (bs : List UInt8) (chunks : List (List UInt8)) : Option Table :=
  if chunks.flatten == bs then assemble chunks else none

end Checksum
