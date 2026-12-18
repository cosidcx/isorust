import ChecksumCheck
import Machine

namespace Checksum
open X86
abbrev Mem := Word → Option UInt8
abbrev addr (p : Word) (i : Nat) := p + BitVec.ofNat 64 i

def slice (m : Mem) (p : Word) (xs : List UInt8) : Prop :=
  ∀ i (h : i < xs.length), m (addr p i) = some xs[i]

def safe (m : Mem) (p : Word) (xs : List UInt8) (rs : List Read) : Prop :=
  ∀ q ∈ rs, 0 < q.2 ∧ q.1+q.2 ≤ xs.length ∧
    ∀ j, j < q.2 → p.toNat+(q.1+j) < 2^64 ∧ m (addr p (q.1+j)) = xs[q.1+j]?

def mapped (m : Mem) (p : Word) (rs : List Read) := rs.all fun q =>
  (List.range q.2).all fun j => (m (addr p (q.1+j))).isSome

inductive Result where
  | ready (rip : Word) (ediLE : List UInt8) (reads : List Read)
  | skipped (rip : Word) (reads : List Read)

/-- Denotation of the byte-checked instruction trace. Every full-width load
    must succeed, including lanes that do not contribute to the final value. -/
def execute (bytes : List UInt8) (chunks : List (List UInt8)) (entry skip stop : Nat)
    (base p : Word) (n : Nat) (m : Mem) (old : Nat → UInt8) : Option Result := do
  let t ← linked bytes chunks
  match ← run t skip stop n 160 {} with
  | .skipped s =>
    guard (mapped m p s.reads)
    return .skipped (addr base (entry+s.pc)) s.reads
  | .ready s =>
    guard (mapped m p s.reads)
    let read := fun i => (m (addr p i)).getD 0
    let b := fun k => (lane s.di k).eval read old
    return .ready (addr base (entry+s.pc)) [b 0,b 1,b 2,b 3] s.reads

private theorem total_fold (r : Nat → UInt8) (ids : List Nat) (a : UInt8) :
    (ids.map r).foldl (· + ·) a = a + total r ids := by
  induction ids generalizing a with
  | nil => simp [total]
  | cons i is ih => simp [total,ih,UInt8.add_assoc]

private theorem original_sum (xs : List UInt8) (m : Mem) (p : Word) (h : slice m p xs) :
    total (fun i => (m (addr p i)).getD 0) (List.range xs.length) = xs.foldl (·+·) 0 := by
  let r := fun i => (m (addr p i)).getD 0
  have eq : (List.range xs.length).map r = xs := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [r, h _ hi]
  have sum := total_fold r (List.range xs.length) 0
  rw [eq, UInt8.zero_add] at sum
  exact sum.symm

theorem sound (bytes chunks entry skip stop t base p xs m old)
    (link : linked bytes chunks = some t) (ok : checked t skip stop xs.length = true)
    (readable : slice m p xs) (nowrap : p.toNat + xs.length ≤ 2^64) :
    ∃ rs, execute bytes chunks entry skip stop base p xs.length m old =
      some (.ready (addr base (entry+stop)) [0,0,0,xs.foldl (·+·) 0] rs) ∧ safe m p xs rs := by
  cases ran : run t skip stop xs.length 160 {} with
  | none => simp only [checked, ran, Bool.false_eq_true] at ok
  | some endState =>
    cases endState with
    | skipped => simp only [checked, ran, Bool.false_eq_true] at ok
    | ready s =>
      simp only [checked, ran, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨pc, bounds⟩, b0⟩, b1⟩, b2⟩, b3⟩ := ok
      have rangeOK (q) (hq : q ∈ s.reads) : 0 < q.2 ∧ q.1+q.2 ≤ xs.length := by
        simpa [bounded] using bounds q hq
      have access : mapped m p s.reads = true := by
        apply List.all_eq_true.mpr
        intro q hq
        apply List.all_eq_true.mpr
        intro j hj
        have hj' := List.mem_range.mp hj
        have lim := (rangeOK _ hq).2
        simp [readable (q.1+j) (by omega)]
      let r := fun i => (m (addr p i)).getD 0
      refine ⟨s.reads, ?_, ?_⟩
      · simp only [execute, link, ran, Bind.bind, Option.bind, access, guard, pure, Pure.pure, ↓reduceIte, pc]
        simp [checkByte_sound _ _ r old b0,
          checkByte_sound _ _ r old b1, checkByte_sound _ _ r old b2,
          checkByte_sound _ _ r old b3, total, r, original_sum xs m p readable]
      · intro q hq
        obtain ⟨pos,lim⟩ := rangeOK q hq
        refine ⟨pos,lim,?_⟩
        intro j hj
        have hi : q.1+j < xs.length := by omega
        exact ⟨by omega, (readable _ hi).trans (List.getElem?_eq_getElem hi).symm⟩

end Checksum
