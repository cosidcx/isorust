import ChecksumData

namespace Checksum
inductive Arg | n | i | i32 | j | imm (v : Nat) deriving Repr, Inhabited
inductive Cond | always | eq | ne | ae deriving Repr, Inhabited

/- Accepted 64-bit mode encodings in the checksum region. The projection keeps
   every control dependency, every data load and all four bytes of EDI at handoff. -/
inductive Op where
  | inert | flagsDead | outside
  | cmp (a b : Arg) | testN (mask : Nat)
  | jump (c : Cond) (disp : Int)
  | clearI | clearAcc | setI | setJ | maskI (mask : Nat) | incI | addJ (k : Nat)
  | load16 (dst disp : Nat) | load4 (dst : Nat) | addByte
  | paddb (dst src : Nat) | pshufd (dst src imm : Nat) | pxorSelf (dst : Nat)
  | psadbw (dst src : Nat) | punpckldq (dst src : Nat)
  | xmmToAcc (src : Nat) | accToXmm (dst : Nat) | zxAcc | accToDi | packDi
  deriving Repr, Inhabited

private def s8 (x : UInt8) : Int := if x.toNat < 128 then x.toNat else (x.toNat : Int) - 256
private def u32 (a b c d : UInt8) := a.toNat + 256*(b.toNat + 256*(c.toNat + 256*d.toNat))
private def s32 (a b c d : UInt8) : Int :=
  let n := u32 a b c d
  if n < 2^31 then n else (n : Int) - 2^32

private def xmmRR (m : UInt8) (f : Nat → Nat → Op) : Option Op := do
  guard (m.toNat / 64 == 3)
  return f (m.toNat / 8 % 8) (m.toNat % 8)

def decode : List UInt8 → Option Op
  | [0x48,0x89,0xf8] | [0x40,0x0f,0xb6,0xf6] => some .inert
  | [0xc1,0xe6,8] | [0x48,0x81,0xc6,0,1,0,0] => some .flagsDead
  | [0x48,0xc7,0x40,8,0,0,0,0] | [0xc3] => some .outside
  | [0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0] => some .inert
  | [0x48,0x81,0xf9,a,b,0,0] => some (.cmp .n (.imm (a.toNat+256*b.toNat)))
  | [0x48,0x83,0xf9,k] => if k.toNat < 128 then some (.cmp .n (.imm k.toNat)) else none
  | [0x83,0xff,k] => if k.toNat < 128 then some (.cmp .i32 (.imm k.toNat)) else none
  | [0x48,0x83,0xff,k] =>
    if k.toNat < 128 then some (.cmp .i (.imm k.toNat)) else none
  | [0x81,0xff,a,b,c,d] => some (.cmp .i32 (.imm (u32 a b c d)))
  | [0x48,0x39,0xf9] => some (.cmp .n .i)
  | [0x4c,0x39,0xcf] => some (.cmp .i .j)
  | [0x48,0x85,0xc9] => some (.testN (2^64-1))
  | [0xf6,0xc1,m] => some (.testN m.toNat)
  | [0x73,d] => some (.jump .ae (s8 d))
  | [0x74,d] => some (.jump .eq (s8 d))
  | [0x75,d] => some (.jump .ne (s8 d))
  | [0xeb,d] => some (.jump .always (s8 d))
  | [0xe9,a,b,c,d] => some (.jump .always (s32 a b c d))
  | [0x0f,0x84,a,b,c,d] => some (.jump .eq (s32 a b c d))
  | [0x31,0xff] => some .clearI
  | [0x45,0x31,0xc0] => some .clearAcc
  | [0x89,0xcf] => some .setI
  | [0x49,0x89,0xf9] => some .setJ
  | [0x81,0xe7,a,b,c,d] => some (.maskI (u32 a b c d))
  | [0x48,0xff,0xc7] => some .incI
  | [0x49,0x83,0xc1,k] => if k.toNat < 128 then some (.addJ k.toNat) else none
  | [0xf3,0x0f,0x6f,m] => if m.toNat / 64 == 0 && m.toNat%8 == 2 then
      some (.load16 (m.toNat/8%8) 0) else none
  | [0xf3,0x0f,0x6f,m,d] => if m.toNat / 64 == 1 && m.toNat%8 == 2 && d.toNat < 128 then
      some (.load16 (m.toNat/8%8) d.toNat) else none
  | [0xf3,0x0f,0x6f,m,a,b,c,0] => if m.toNat / 64 == 2 && m.toNat%8 == 2 then
      some (.load16 (m.toNat/8%8) (u32 a b c 0)) else none
  | [0x66,0x42,0x0f,0x6e,m,0x0a] => if m.toNat / 64 == 0 && m.toNat%8 == 4 then
      some (.load4 (m.toNat/8%8)) else none
  | [0x44,0x02,0x04,0x3a] => some .addByte
  | [0x66,0x0f,0xfc,m] => xmmRR m .paddb
  | [0x66,0x0f,0x70,m,k] => xmmRR m (fun d s => .pshufd d s k.toNat)
  | [0x66,0x0f,0xef,m] => do
    let n := m.toNat
    guard (n/64 == 3 && n/8%8 == n%8)
    return .pxorSelf (n%8)
  | [0x66,0x0f,0xf6,m] => xmmRR m .psadbw
  | [0x66,0x0f,0x62,m] => xmmRR m .punpckldq
  | [0x66,0x41,0x0f,0x7e,m] => if m.toNat/64 == 3 && m.toNat%8 == 0 then
      some (.xmmToAcc (m.toNat/8%8)) else none
  | [0x66,0x41,0x0f,0x6e,m] => if m.toNat/64 == 3 && m.toNat%8 == 0 then
      some (.accToXmm (m.toNat/8%8)) else none
  | [0x45,0x0f,0xb6,0xc0] => some .zxAcc
  | [0x41,0x0f,0xb6,0xf8] => some .accToDi
  | [0xc1,0xe7,24] => some .packDi
  | _ => none

abbrev Ins := Nat × Op
abbrev Table := Array (Option Ins)

/-- Interior bytes have no transition; jump targets must be instruction starts. -/
private def slots : List (List UInt8) → Option (List (Option Ins))
  | [] => some []
  | bs :: rest => do
    let op ← decode bs
    return some (bs.length, op) :: (List.replicate (bs.length-1) none ++ (← slots rest))

def assemble (chunks : List (List UInt8)) : Option Table := List.toArray <$> slots chunks

abbrev Read := Nat × Nat
structure State where
  pc : Nat := 0
  i : Option Nat := none
  j : Option Nat := none
  z : Option Bool := none
  c : Option Bool := none
  di : V := lanes 4 (fun k => .incoming k)
  acc : V := lanes 4 (fun k => .incoming (4+k))
  xmm : List V := (List.range 8).map fun v => lanes 16 (fun k => .incoming (8+16*v+k))
  reads : List Read := []

def State.arg (s : State) (n : Nat) : Arg → Option Nat
  | .i => s.i | .i32 => (· % 2^32) <$> s.i | .j => s.j | .n => some n | .imm k => some k

private def State.setI (s : State) (i : Nat) : State := {s with i := some i, di := word i}
private def State.vec (s : State) (v : Nat) := s.xmm.getD v []
private def State.put (s : State) (v : Nat) (x : V) := {s with xmm := s.xmm.set v x}

def step (n : Nat) (s : State) (ins : Ins) : Option State := do
  let s := {s with pc := s.pc + ins.1}
  match ins.2 with
  | .inert => return s
  | .flagsDead => return {s with z := none, c := none}
  | .outside => none
  | .cmp a b =>
    let x ← s.arg n a
    let y ← s.arg n b
    return {s with z := some (x == y), c := some (x < y)}
  | .testN m => return {s with z := some ((n &&& m) == 0), c := some false}
  | .jump cond disp =>
    let take ← match cond with
      | .always => some true | .eq => s.z | .ne => (! ·) <$> s.z | .ae => (! ·) <$> s.c
    if !take then return s
    let tgt := (s.pc : Int) + disp
    guard (tgt ≥ 0)
    return {s with pc := tgt.toNat}
  | .clearI => return {(s.setI 0) with z := some true, c := some false}
  | .clearAcc => return {s with acc := word 0, z := some true, c := some false}
  | .setI => return s.setI (n%2^32)
  | .setJ => return {s with j := ← s.i}
  | .maskI m =>
    let k := (← s.i) &&& m
    return {(s.setI k) with z := some (k == 0), c := some false}
  | .incI =>
    let k := ((← s.i)+1)%2^64
    return {(s.setI k) with z := some (k == 0)}
  | .addJ d =>
    let k := (← s.j)+d
    return {s with j := some (k%2^64), z := some (k%2^64 == 0), c := some (k ≥ 2^64)}
  | .load16 v off =>
    guard (off + 16 ≤ n)
    return {(s.put v (lanes 16 (fun k => .input (off+k)))) with reads := (off,16)::s.reads}
  | .load4 v =>
    let i ← s.j
    guard (i + 4 ≤ n)
    return {(s.put v (low 4 (lanes 4 (fun k => .input (i+k))))) with reads := (i,4)::s.reads}
  | .addByte =>
    let i ← s.i
    guard (i < n)
    let a := s.acc.set 0 (.plus (lane s.acc 0) (.input i))
    return {s with acc := a, z := none, c := none, reads := (i,1)::s.reads}
  | .paddb d r => return s.put d (padd (s.vec d) (s.vec r))
  | .pshufd d r k => return s.put d (shuffle (s.vec r) k)
  | .pxorSelf d => return s.put d (List.replicate 16 zero)
  | .psadbw d r => return s.put d (sad (s.vec d) (s.vec r))
  | .punpckldq d r => return s.put d (unpackLow (s.vec d) (s.vec r))
  | .xmmToAcc r => return {s with acc := (s.vec r).take 4}
  | .accToXmm d => return s.put d (low 4 s.acc)
  | .zxAcc => return {s with acc := [lane s.acc 0,zero,zero,zero]}
  | .accToDi => return {s with i := none, di := [lane s.acc 0,zero,zero,zero]}
  | .packDi => return {s with i := none, di := [zero,zero,zero,lane s.di 0], z := none, c := none}

inductive Exit where
  | skipped (s : State) | ready (s : State)

def next (t : Table) (skip stop n : Nat) (s : State) : Option State := do
  if s.pc == stop || s.pc == skip then return ← none
  step n s (← t[s.pc]?.join)

def run (t : Table) (skip stop n : Nat) : Nat → State → Option Exit
  | 0, _ => none
  | fuel+1, s => do
    if s.pc == stop then return .ready s
    if s.pc == skip then return .skipped s
    run t skip stop n fuel (← step n s (← t[s.pc]?.join))

def advance (t : Table) (skip stop n : Nat) : Nat → State → Option State
  | 0, s => some s
  | k+1, s => (next t skip stop n s).bind (advance t skip stop n k)

theorem run_advance {t skip stop n k s u} (fuel : Nat)
    (h : advance t skip stop n k s = some u) :
    run t skip stop n (k+fuel) s = run t skip stop n fuel u := by
  induction k generalizing s with
  | zero => simp [advance] at h; subst u; simp
  | succ k ih =>
    by_cases fin : s.pc = stop
    · simp [advance, next, fin] at h
    by_cases skipIt : s.pc = skip
    · simp [advance, next, skipIt] at h
    cases fetched : t[s.pc]?.join with
    | none => simp [advance,next,fin,skipIt,fetched] at h
    | some inst =>
      cases moved : step n s inst with
      | none => simp [advance,next,fin,skipIt,fetched,moved] at h
      | some v =>
        simp only [Nat.succ_add, run]
        simpa [fin,skipIt,fetched,moved] using
          (show run t skip stop n (k+fuel) v = _ from ih (by simpa [advance,next,fin,skipIt,fetched,moved] using h))

end Checksum
