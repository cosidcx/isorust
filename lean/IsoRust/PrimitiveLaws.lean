import IsoRust.Core
namespace IsoRust

/-- A view partitions one fixed backing store. The backing is an index, so an operation
    returning Window base cannot silently substitute another backing store. -/
structure Window (base : List UInt8) where
  before : List UInt8
  data : List UInt8
  after : List UInt8
  partition : before ++ data ++ after = base

def Window.full (xs : List UInt8) : Window xs := ⟨[],xs,[],by simp⟩

def Window.split : Window base → Option (UInt8 × Window base)
  | ⟨_,[],_,_⟩ => none
  | ⟨before,b::bs,after,h⟩ => some (b,⟨before++[b],bs,after,by simpa [List.append_assoc] using h⟩)

def Window.sub (w : Window base) (off len : UInt16) : Option (Window base) :=
  if off.toNat + len.toNat ≤ w.data.length then
    let head := w.data.take off.toNat
    let rest := w.data.drop off.toNat
    some ⟨w.before++head, rest.take len.toNat, rest.drop len.toNat ++ w.after, by
      have left : head ++ rest = w.data := List.take_append_drop _ _
      have right : rest.take len.toNat ++ rest.drop len.toNat = rest := List.take_append_drop _ _
      calc
        _ = w.before ++ (head ++ (rest.take len.toNat ++ rest.drop len.toNat)) ++ w.after := by simp only [List.append_assoc]
        _ = base := by rw [right,left]; exact w.partition⟩
  else none

theorem Window.split_model (w : Window base) :
    (w.split.map fun (b,v) => (b,v.data)) = firstByte w.data := by
  rcases w with ⟨p,d,s,h⟩; cases d <;> rfl

theorem Window.split_position (w v : Window base) (b : UInt8) (h : w.split = some (b,v)) :
    v.before.length = w.before.length+1 ∧ w.data = b :: v.data := by
  rcases w with ⟨p,d,s,part⟩
  cases d with
  | nil => simp [Window.split] at h
  | cons x xs => cases h; simp

theorem Window.sub_model (w : Window base) (off len : UInt16) :
    (w.sub off len).map Window.data = subBytes w.data off len := by
  by_cases h : off.toNat+len.toNat ≤ w.data.length <;> simp [Window.sub,subBytes,h]

theorem Window.sub_position (w v : Window base) (off len : UInt16) (h : w.sub off len = some v) :
    v.before.length = w.before.length+off.toNat ∧ v.data.length = len.toNat ∧
    off.toNat+len.toNat ≤ w.data.length := by
  by_cases ok : off.toNat+len.toNat ≤ w.data.length
  · simp [Window.sub,ok] at h
    subst v
    simp [List.length_take,List.length_drop,Nat.min_eq_left (show off.toNat ≤ w.data.length by omega),
      Nat.min_eq_left (show len.toNat ≤ w.data.length - off.toNat by omega),ok]
  · simp [Window.sub,ok] at h

theorem tryFold_stops (xs rest : List a) (s : b) (step : b → a → Except e b)
    (h : tryFold xs s step = .error err) : tryFold (xs++rest) s step = .error err := by
  unfold tryFold at *
  rw [List.foldlM_append,h]
  rfl

/-- Exactly n consecutive calls returned a new state, from s through t. -/
inductive Continues (step : S → Except E S) : Nat → S → S → Prop where
  | zero (s) : Continues step 0 s s
  | succ (first : step s = .ok t) (rest : Continues step n t u) : Continues step (n+1) s u

/-- Exhaustion takes exactly the entry budget. An exit follows k successful
    calls and uses call k+1, which is still within the budget. -/
theorem boundedLoop_spec (n : Nat) (s : S) (step : S → Except E S) :
    match boundedLoop n s step with
    | .ok t => Continues step n s t
    | .error e => ∃ k < n, ∃ t, Continues step k s t ∧ step t = .error e := by
  induction n generalizing s with
  | zero => exact .zero s
  | succ n ih =>
    cases first : step s with
    | error e =>
      simp only [boundedLoop, first]
      exact ⟨0, Nat.zero_lt_succ _, s, .zero s, first⟩
    | ok next =>
      simp only [boundedLoop, first]
      have tail := ih next
      cases last : boundedLoop n next step with
      | ok t => rw [last] at tail; exact .succ first tail
      | error e =>
        rw [last] at tail
        obtain ⟨k, hk, t, rest, out⟩ := tail
        exact ⟨k+1, Nat.succ_lt_succ hk, t, .succ first rest, out⟩

theorem add8_mod (a b : UInt8) : (a+b).toNat = (a.toNat+b.toNat)%256 := UInt8.toNat_add a b
theorem add16_mod (a b : UInt16) : (a+b).toNat = (a.toNat+b.toNat)%65536 := UInt16.toNat_add a b
theorem checked8_exact (a b : UInt8) : (checked8 a b).isSome = decide (a.toNat+b.toNat < 256) := by
  by_cases h : a.toNat+b.toNat < 256 <;> simp [checked8,h]
theorem checked16_exact (a b : UInt16) : (checked16 a b).isSome = decide (a.toNat+b.toNat < 65536) := by
  by_cases h : a.toNat+b.toNat < 65536 <;> simp [checked16,h]

theorem word_add_mod (w : WordWidth) (a b : w.den) :
    (w.toBits (WordOp.wrappingAdd.apply w a b)).toNat =
      ((w.toBits a).toNat + (w.toBits b).toNat) % 2^w.bits := by cases w <;> rfl
theorem word_mul_mod (w : WordWidth) (a b : w.den) :
    (w.toBits (WordOp.wrappingMul.apply w a b)).toNat =
      ((w.toBits a).toNat * (w.toBits b).toNat) % 2^w.bits := by cases w <;> rfl
theorem word_add_overflow (w : WordWidth) (a b : w.den) :
    WordOp.checkedAdd.apply w a b = none ↔ 2^w.bits ≤ (w.toBits a).toNat + (w.toBits b).toNat := by
  simp [WordOp.apply, BitVec.uaddOverflow]
theorem word_mul_overflow (w : WordWidth) (a b : w.den) :
    WordOp.checkedMul.apply w a b = none ↔ 2^w.bits ≤ (w.toBits a).toNat * (w.toBits b).toNat := by
  simp [WordOp.apply, BitVec.umulOverflow]
theorem word_shr_mod (w : WordWidth) (x : w.den) (n : UInt32) :
    (w.toBits (WordOp.wrappingShr.apply w x n)).toNat = (w.toBits x).toNat >>> (n.toNat % w.bits) := by
  cases w <;> rfl
theorem word_shr_out_of_range (w : WordWidth) (x : w.den) (n : UInt32) :
    WordOp.checkedShr.apply w x n = none ↔ w.bits ≤ n.toNat := by
  simp [WordOp.apply]

#print axioms Window.sub_model
#print axioms tryFold_stops
#print axioms boundedLoop_spec
end IsoRust
