import Init

namespace Checksum

/-- Byte expressions denote the register values of one concrete execution.
    Inputs are offsets from RDX. Incoming scratch bytes need no initial values. -/
inductive B where
  | lit (v : UInt8) | input (i : Nat) | incoming (i : Nat)
  | plus (x y : B) | distance (x y : B)
  | carry (a b c d e f g h : B)
  deriving Inhabited, BEq, Hashable

def absByte (a b : UInt8) : UInt8 := if a ≤ b then b - a else a - b

def B.eval (read old : Nat → UInt8) : B → UInt8
  | .lit v => v | .input i => read i | .incoming i => old i
  | .plus a b => a.eval read old + b.eval read old
  | .distance a b => absByte (a.eval read old) (b.eval read old)
  | .carry a b c d e f g h =>
    UInt8.ofNat (((a.eval read old).toNat + (b.eval read old).toNat +
      (c.eval read old).toNat + (d.eval read old).toNat + (e.eval read old).toNat +
      (f.eval read old).toNat + (g.eval read old).toNat + (h.eval read old).toNat) / 256)

/-- A successful normalization has an independently proved denotation. -/
structure Form where
  bias : UInt8
  ids : List Nat

def B.form : B → Option Form
  | .lit v => some ⟨v, []⟩
  | .input i => some ⟨0, [i]⟩
  | .plus a b => do
    let x ← a.form
    let y ← b.form
    return ⟨x.bias + y.bias, x.ids ++ y.ids⟩
  | _ => none

def total (read : Nat → UInt8) : List Nat → UInt8
  | [] => 0
  | i :: is => read i + total read is

private theorem total_append (r : Nat → UInt8) (a b : List Nat) :
    total r (a ++ b) = total r a + total r b := by
  induction a with
  | nil => simp [total]
  | cons i is ih => simp [total, ih, UInt8.add_assoc]

theorem B.form_sound (e : B) (r old : Nat → UInt8) (f : Form) (ok : e.form = some f) :
    e.eval r old = f.bias + total r f.ids := by
  induction e generalizing f with
  | lit v => simp [B.form] at ok; subst f; simp [eval,total]
  | input i => simp [B.form] at ok; subst f; simp [eval,total]
  | incoming | carry | distance => simp [B.form] at ok
  | plus x y hx hy =>
    cases a : x.form with
    | none => simp [B.form, a] at ok
    | some u =>
      cases b : y.form with
      | none => simp [B.form, a,b] at ok
      | some v =>
        simp [B.form,a,b] at ok
        subst f
        rw [eval, hx _ a, hy _ b, total_append]
        dsimp
        ac_rfl

def diffB : B → B → B
  | .lit 0, y => y
  | x, .lit 0 => x
  | x, y => .distance x y

theorem eval_diffB (x y : B) (r old : Nat → UInt8) :
    (diffB x y).eval r old = absByte (x.eval r old) (y.eval r old) := by
  fun_cases diffB x y <;> simp [B.eval, absByte]
  intro h; simp [h]

theorem total_perm {a b : List Nat} (r : Nat → UInt8) (h : a.Perm b) :
    total r a = total r b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

abbrev V := List B
def lanes (n : Nat) (f : Nat → B) : V := (List.range n).map f
def zero : B := .lit 0
def lane (v : V) (i : Nat) : B := v.getD i (.incoming 200)
def word (n : Nat) : V := lanes 4 fun i => .lit (.ofNat (n / 256^i))
def low (n : Nat) (v : V) : V := lanes 16 fun i => if i < n then lane v i else zero
def padd (a b : V) : V := lanes 16 fun i => .plus (lane a i) (lane b i)

def shuffle (v : V) (imm : Nat) : V := lanes 16 fun i =>
  lane v (4 * (imm / 4^(i / 4) % 4) + i%4)

def unpackLow (a b : V) : V := lanes 16 fun i =>
  lane (if i/4%2 == 0 then a else b) (4*(i/8) + i%4)

/-- PSADBW produces two independent little-endian 64-bit sums of eight
    unsigned absolute differences. Each sum fits in eleven bits. -/
def sad (a b : V) : V := lanes 16 fun i => Id.run do
  let k := 8*(i/8)
  let d := fun j => diffB (lane a (k+j)) (lane b (k+j))
  return match i%8 with
    | 0 => (List.range 8).foldl (fun acc j => .plus acc (d j)) zero
    | 1 => .carry (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)
    | _ => zero

end Checksum
