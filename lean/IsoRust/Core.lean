namespace IsoRust

inductive FixedWidth where
  | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64
  deriving Repr, DecidableEq, Inhabited

def FixedWidth.bits : FixedWidth → Nat
  | .u8 => 8
  | .u16 => 16
  | .u32 => 32
  | .u64 => 64
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64

def FixedWidth.signed : FixedWidth → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

@[reducible] def FixedWidth.den : FixedWidth → Type
  | .u8 => UInt8
  | .u16 => UInt16
  | .u32 => UInt32
  | .u64 => UInt64
  | .i8 => Int8
  | .i16 => Int16
  | .i32 => Int32
  | .i64 => Int64

def FixedWidth.toBits : (w : FixedWidth) → w.den → BitVec w.bits
  | .u8, a => a.toBitVec
  | .u16, a => a.toBitVec
  | .u32, a => a.toBitVec
  | .u64, a => a.toBitVec
  | .i8, a => a.toBitVec
  | .i16, a => a.toBitVec
  | .i32, a => a.toBitVec
  | .i64, a => a.toBitVec

def FixedWidth.ofBits : (w : FixedWidth) → BitVec w.bits → w.den
  | .u8, a => UInt8.ofBitVec a
  | .u16, a => UInt16.ofBitVec a
  | .u32, a => UInt32.ofBitVec a
  | .u64, a => UInt64.ofBitVec a
  | .i8, a => Int8.ofBitVec a
  | .i16, a => Int16.ofBitVec a
  | .i32, a => Int32.ofBitVec a
  | .i64, a => Int64.ofBitVec a

inductive WordWidth where
  | w32 | w64
  deriving Repr, DecidableEq, Inhabited

def WordWidth.bits : WordWidth → Nat
  | .w32 => 32 | .w64 => 64

@[reducible] def WordWidth.den : WordWidth → Type
  | .w32 => UInt32 | .w64 => UInt64

def WordWidth.toBits : (w : WordWidth) → w.den → BitVec w.bits
  | .w32, x => x.toBitVec | .w64, x => x.toBitVec

def WordWidth.ofBits : (w : WordWidth) → BitVec w.bits → w.den
  | .w32, x => UInt32.ofBitVec x | .w64, x => UInt64.ofBitVec x

def WordWidth.cast (src dst : WordWidth) (x : src.den) : dst.den :=
  dst.ofBits ((src.toBits x).setWidth dst.bits)

inductive WriteStatus where
  | invalid | tooSmall (required : Nat) | written (count : Nat)
  deriving Repr, DecidableEq

/-- Observable state after the exclusive borrow ends, including the caller's suffix. -/
structure WriteResult where
  status : WriteStatus
  bytes : List UInt8
  deriving Repr, DecidableEq

def writeSegments (out : List UInt8) (segments : Option (Vector UInt8 n × List UInt8)) : WriteResult :=
  match segments with
  | none => ⟨.invalid, out⟩
  | some (header, body) =>
    let size := n + body.length
    if size ≤ out.length then ⟨.written size, header.toList ++ body ++ out.drop size⟩
    else ⟨.tooSmall size, out⟩

/-- The nominal wrapper keeps Rust name equality distinct from structural layout. -/
inductive Ty where
  | unit | flag | byte | word
  | outBytes | writeResult
  | uint (w : WordWidth) | signed (w : FixedWidth)
  | list (elem : Ty) | pair (a b : Ty) | sum (a b : Ty)
  | ref (a : Ty) | vec (a : Ty) | array (length : Nat) (a : Ty)
  | opt (a : Ty) | result (good bad : Ty) | named (id : String) (layout : Ty)
  deriving Repr, DecidableEq, Inhabited

abbrev Ty.u32 := Ty.uint .w32
abbrev Ty.u64 := Ty.uint .w64

@[reducible] def Ty.den : Ty → Type
  | .unit => Unit | .flag => Bool | .byte => UInt8 | .word => UInt16
  | .outBytes => List UInt8 | .writeResult => WriteResult
  | .uint w => w.den | .signed w => w.den
  | .list a => List a.den | .pair a b => a.den × b.den | .sum a b => Sum a.den b.den
  | .ref a => a.den | .vec a => List a.den | .array n a => Vector a.den n
  | .opt a => Option a.den | .result a b => Except b.den a.den | .named _ a => a.den

def Ty.zero : (t : Ty) → t.den
  | .unit => () | .flag => false | .byte => 0 | .word => 0
  | .outBytes => [] | .writeResult => ⟨.invalid, []⟩
  | .uint w => w.ofBits 0 | .signed w => w.ofBits 0
  | .list _ => [] | .pair a b => (a.zero,b.zero) | .sum a _ => .inl a.zero
  | .ref a => a.zero | .vec _ => [] | .array n a => Vector.replicate n a.zero
  | .opt _ => none | .result a _ => .ok a.zero | .named _ a => a.zero

def FixedWidth.ty : FixedWidth → Ty
  | .u8 => .byte
  | .u16 => .word
  | .u32 => .u32
  | .u64 => .u64
  | .i8 => .signed .i8
  | .i16 => .signed .i16
  | .i32 => .signed .i32
  | .i64 => .signed .i64

def Ty.fixed? : Ty → Option FixedWidth
  | .byte => some .u8 | .word => some .u16
  | .uint .w32 => some .u32 | .uint .w64 => some .u64
  | .signed w => if w.signed then some w else none
  | _ => none

/-- Rust's elementwise array equality restricted to the built-in integer widths. -/
def FixedWidth.arrayEq (w : FixedWidth) (a b : Vector w.ty.den n) : Bool :=
  letI : DecidableEq w.ty.den := by
    cases w <;> dsimp [FixedWidth.ty, Ty.den, FixedWidth.den, WordWidth.den, Ty.u32, Ty.u64] <;> infer_instance
  decide (a = b)

@[simp] theorem FixedWidth.arrayEq_iff (w : FixedWidth) (a b : Vector w.ty.den n) :
    w.arrayEq a b = true ↔ a = b := by
  simp [FixedWidth.arrayEq]

def FixedWidth.ofTyBits : (w : FixedWidth) → BitVec w.bits → w.ty.den
  | .u8, a => FixedWidth.ofBits _ a
  | .u16, a => FixedWidth.ofBits _ a
  | .u32, a => FixedWidth.ofBits _ a
  | .u64, a => FixedWidth.ofBits _ a
  | .i8, a => FixedWidth.ofBits _ a
  | .i16, a => FixedWidth.ofBits _ a
  | .i32, a => FixedWidth.ofBits _ a
  | .i64, a => FixedWidth.ofBits _ a

def FixedWidth.toTyBits : (w : FixedWidth) → w.ty.den → BitVec w.bits
  | .u8, a => FixedWidth.toBits _ a
  | .u16, a => FixedWidth.toBits _ a
  | .u32, a => FixedWidth.toBits _ a
  | .u64, a => FixedWidth.toBits _ a
  | .i8, a => FixedWidth.toBits _ a
  | .i16, a => FixedWidth.toBits _ a
  | .i32, a => FixedWidth.toBits _ a
  | .i64, a => FixedWidth.toBits _ a

private def FixedWidth.integer (w : FixedWidth) (x : w.ty.den) : Int :=
  let bits := w.toTyBits x
  if w.signed then bits.toInt else Int.ofNat bits.toNat

/-- Clamp the mathematical result to the selected Rust integer's closed interval. -/
private def FixedWidth.saturate (w : FixedWidth) (x : Int) : w.ty.den :=
  let bound : Int := 2 ^ (if w.signed then w.bits - 1 else w.bits)
  let low := if w.signed then -bound else 0
  w.ofTyBits (BitVec.ofInt w.bits (max low (min (bound - 1) x)))

inductive FixedOp where
  | add | sub | mul | satAdd | satSub | satMul | checkedAdd | checkedSub | checkedMul | div | rem
  | eq | ne | lt | le | gt | ge | band | bor | xor
  | shl | checkedShl | shr | checkedShr | rol | ror
  deriving Repr

abbrev FixedOp.rhs (op : FixedOp) (w : FixedWidth) : Ty :=
  match op with | .shl | .checkedShl | .shr | .checkedShr | .rol | .ror => .u32 | _ => w.ty

abbrev FixedOp.result (op : FixedOp) (w : FixedWidth) : Ty :=
  match op with
  | .eq | .ne | .lt | .le | .gt | .ge => .flag
  | .checkedAdd | .checkedSub | .checkedMul | .div | .rem | .checkedShl | .checkedShr => .opt w.ty
  | _ => w.ty

private def FixedWidth.less (w : FixedWidth) (a b : BitVec w.bits) : Bool :=
  if w.signed then a.slt b else a.ult b

private def FixedWidth.le (w : FixedWidth) (a b : BitVec w.bits) : Bool :=
  if w.signed then a.sle b else a.ule b

private def FixedWidth.invalidDiv (w : FixedWidth) (a b : BitVec w.bits) : Bool :=
  b == 0 || (w.signed && a == BitVec.ofNat w.bits (2^(w.bits-1)) && b == -1)

private def FixedWidth.right (w : FixedWidth) (a : BitVec w.bits) (n : Nat) : BitVec w.bits :=
  if w.signed then a.sshiftRight n else a >>> n

private def FixedWidth.checked (w : FixedWidth) (invalid : Bool) (a : BitVec w.bits) : Option w.ty.den :=
  if invalid then none else some (w.ofTyBits a)

def FixedOp.apply : (op : FixedOp) → (w : FixedWidth) → w.ty.den → (op.rhs w).den → (op.result w).den
  | .add, w, a, b => w.ofTyBits (w.toTyBits a + w.toTyBits b)
  | .sub, w, a, b => w.ofTyBits (w.toTyBits a - w.toTyBits b)
  | .mul, w, a, b => w.ofTyBits (w.toTyBits a * w.toTyBits b)
  | .satAdd, w, a, b => w.saturate (w.integer a + w.integer b)
  | .satSub, w, a, b => w.saturate (w.integer a - w.integer b)
  | .satMul, w, a, b => w.saturate (w.integer a * w.integer b)
  | .checkedAdd, w, a, b =>
      let x := w.toTyBits a; let y := w.toTyBits b
      w.checked (if w.signed then x.saddOverflow y else x.uaddOverflow y) (x+y)
  | .checkedSub, w, a, b =>
      let x := w.toTyBits a; let y := w.toTyBits b
      w.checked (if w.signed then x.ssubOverflow y else x.ult y) (x-y)
  | .checkedMul, w, a, b =>
      let x := w.toTyBits a; let y := w.toTyBits b
      w.checked (if w.signed then x.smulOverflow y else x.umulOverflow y) (x*y)
  | .div, w, a, b =>
      let x := w.toTyBits a; let y := w.toTyBits b
      w.checked (w.invalidDiv x y) (if w.signed then x.sdiv y else x / y)
  | .rem, w, a, b =>
      let x := w.toTyBits a; let y := w.toTyBits b
      w.checked (w.invalidDiv x y) (if w.signed then x.srem y else x % y)
  | .eq, w, a, b => w.toTyBits a == w.toTyBits b
  | .ne, w, a, b => w.toTyBits a != w.toTyBits b
  | .lt, w, a, b => w.less (w.toTyBits a) (w.toTyBits b)
  | .le, w, a, b => w.le (w.toTyBits a) (w.toTyBits b)
  | .gt, w, a, b => w.less (w.toTyBits b) (w.toTyBits a)
  | .ge, w, a, b => w.le (w.toTyBits b) (w.toTyBits a)
  | .band, w, a, b => w.ofTyBits (w.toTyBits a &&& w.toTyBits b)
  | .bor, w, a, b => w.ofTyBits (w.toTyBits a ||| w.toTyBits b)
  | .xor, w, a, b => w.ofTyBits (w.toTyBits a ^^^ w.toTyBits b)
  | .shl, w, a, n => w.ofTyBits (w.toTyBits a <<< (n.toNat % w.bits))
  | .checkedShl, w, a, n =>
      if n.toNat < w.bits then some (w.ofTyBits (w.toTyBits a <<< n.toNat)) else none
  | .shr, w, a, n => w.ofTyBits (w.right (w.toTyBits a) (n.toNat % w.bits))
  | .checkedShr, w, a, n =>
      if n.toNat < w.bits then some (w.ofTyBits (w.right (w.toTyBits a) n.toNat)) else none
  | .rol, w, a, n => w.ofTyBits ((w.toTyBits a).rotateLeft n.toNat)
  | .ror, w, a, n => w.ofTyBits ((w.toTyBits a).rotateRight n.toNat)

def FixedWidth.complement (w : FixedWidth) (a : w.ty.den) : w.ty.den :=
  w.ofTyBits (~~~(w.toTyBits a))

inductive WordOp where
  | wrappingAdd | checkedAdd | wrappingMul | checkedMul | xor | equal
  | wrappingShr | checkedShr | rotateRight
  deriving Repr

abbrev WordOp.rhs (op : WordOp) (w : WordWidth) : Ty := match op with
  | .wrappingShr | .checkedShr | .rotateRight => .u32
  | _ => .uint w

abbrev WordOp.result (op : WordOp) (w : WordWidth) : Ty := match op with
  | .checkedAdd | .checkedMul | .checkedShr => .opt (.uint w)
  | .equal => .flag
  | _ => .uint w

/-- Checked arithmetic tests the full mathematical result. Checked shifts test
    the count. Wrapping shifts and rotations reduce it modulo the word width. -/
def WordOp.apply : (op : WordOp) → (w : WordWidth) → w.den → (op.rhs w).den → (op.result w).den
  | .wrappingAdd, w, a, b => w.ofBits (w.toBits a + w.toBits b)
  | .checkedAdd, w, a, b => if (w.toBits a).uaddOverflow (w.toBits b) then none
      else some (w.ofBits (w.toBits a + w.toBits b))
  | .wrappingMul, w, a, b => w.ofBits (w.toBits a * w.toBits b)
  | .checkedMul, w, a, b => if (w.toBits a).umulOverflow (w.toBits b) then none
      else some (w.ofBits (w.toBits a * w.toBits b))
  | .xor, w, a, b => w.ofBits (w.toBits a ^^^ w.toBits b)
  | .equal, w, a, b => w.toBits a == w.toBits b
  | .wrappingShr, w, a, n => w.ofBits ((w.toBits a) >>> (n.toNat % w.bits))
  | .checkedShr, w, a, n => if n.toNat < w.bits then some (w.ofBits ((w.toBits a) >>> n.toNat)) else none
  | .rotateRight, w, a, n => w.ofBits ((w.toBits a).rotateRight n.toNat)

/-- A constructor partition in the scrutinee's existing value layout. Each inhabited
    case names a source arm whose actual guard must reduce to true on that case. -/
inductive CoverPat where
  | any | flag (b : Bool) | pair (a b : CoverPat)
  | left (a : CoverPat) | right (a : CoverPat)
  | none | some (a : CoverPat) | good (a : CoverPat) | error (a : CoverPat)
  | ordinal (n : Nat) | pastEnd (n : Nat)
  deriving Repr, Inhabited

abbrev MatchCover := List (CoverPat × Option Nat)

/-- Typed first-order object code. Calls contain an already checked, earlier body. -/
inductive Code : Ty → Ty → Type where
  | arg : Code g g
  | unit : Code g .unit
  | flag (x : Bool) : Code g .flag
  | byte (x : UInt8) : Code g .byte
  | word (x : UInt16) : Code g .word
  | wordLit (w : WordWidth) (x : BitVec w.bits) : Code g (.uint w)
  | wordBin (op : WordOp) (w : WordWidth) (a : Code g (.uint w)) (b : Code g (op.rhs w)) : Code g (op.result w)
  | signedLit (w : FixedWidth) (x : BitVec w.bits) : Code g (.signed w)
  | fixedBin (op : FixedOp) (w : FixedWidth) (a : Code g w.ty) (b : Code g (op.rhs w)) : Code g (op.result w)
  | fixedNot (w : FixedWidth) (x : Code g w.ty) : Code g w.ty
  | wordCast (src dst : WordWidth) (x : Code g (.uint src)) : Code g (.uint dst)
  | pair (x : Code g a) (y : Code g b) : Code g (.pair a b)
  | fst (x : Code g (.pair a b)) : Code g a
  | snd (x : Code g (.pair a b)) : Code g b
  | wrap (n : String) (x : Code g a) : Code g (.named n a)
  | unwrap (x : Code g (.named n a)) : Code g a
  | borrow (x : Code g a) : Code g (.ref a)
  | read (x : Code g (.ref a)) : Code g a
  | view (x : Code g (.ref (.vec a))) : Code g (.ref (.list a))
  | inl (b : Ty) (x : Code g a) : Code g (.sum a b)
  | inr (a : Ty) (x : Code g b) : Code g (.sum a b)
  | isLeft (x : Code g (.sum a b)) : Code g .flag
  | left (x : Code g (.sum a b)) : Code g a
  | right (x : Code g (.sum a b)) : Code g b
  | none (a : Ty) : Code g (.opt a)
  | some (x : Code g a) : Code g (.opt a)
  | isSome (x : Code g (.opt a)) : Code g .flag
  | content (x : Code g (.opt a)) : Code g a
  | ok (err : Ty) (x : Code g a) : Code g (.result a err)
  | err (good : Ty) (x : Code g b) : Code g (.result good b)
  | isOk (x : Code g (.result a b)) : Code g .flag
  | good (x : Code g (.result a b)) : Code g a
  | failure (x : Code g (.result a b)) : Code g b
  | add8 (x y : Code g .byte) : Code g .byte
  | sub8 (x y : Code g .byte) : Code g .byte
  | add16 (x y : Code g .word) : Code g .word
  | sub16 (x y : Code g .word) : Code g .word
  | checked8 (x y : Code g .byte) : Code g (.opt .byte)
  | checked16 (x y : Code g .word) : Code g (.opt .word)
  | widen (x : Code g .byte) : Code g .word
  | low (x : Code g .word) : Code g .byte
  | lt8 (x y : Code g .byte) : Code g .flag
  | first (xs : Code g (.ref (.list .byte))) : Code g (.opt (.pair .byte (.ref (.list .byte))))
  | window (xs : Code g (.ref (.list .byte))) (off len : Code g .word) : Code g (.opt (.ref (.list .byte)))
  | len8 (xs : Code g (.ref (.list .byte))) : Code g (.opt .byte)
  | len16 (xs : Code g (.ref (.list .byte))) : Code g (.opt .word)
  | len64 (xs : Code g (.ref (.list .byte))) : Code g .u64
  | writeSegments (out : Code g .outBytes)
      (segments : Code g (.opt (.pair (.array n .byte) (.ref (.list .byte))))) : Code g .writeResult
  | tryFold (xs : Code g (.list a)) (s : Code g b) (f : Code (.pair b a) (.result b e)) : Code g (.result b e)
  | boundedLoop (limit : Code g .word) (s : Code g a) (step : Code a (.result a e)) : Code g (.result a e)
  | arrayEq (w : FixedWidth) (x y : Code g (.array n w.ty)) : Code g .flag
  | arrayNil (a : Ty) : Code g (.array 0 a)
  | arrayPush (xs : Code g (.array n a)) (x : Code g a) : Code g (.array (n+1) a)
  | eq8 (x y : Code g .byte) : Code g .flag
  | eq16 (x y : Code g .word) : Code g .flag
  | both (x y : Code g .flag) : Code g .flag
  | neg (x : Code g .flag) : Code g .flag
  | ite (c : Code g .flag) (yes no : Code g a) : Code g a
  | letE (v : Code g a) (body : Code (.pair g a) b) : Code g b
  | call (f : Code a b) (argument : Code g a) : Code g b
  | matchTotal (guards : Code scrut .flag) (body : Code g a) (cover : MatchCover := []) : Code g a
  | invoke (name : String) (f : Code a b) (argument : Code g a) : Code g b
  | fold (xs : Code g (.list a)) (s : Code g b) (f : Code (.pair b a) b) : Code g b
  | all (xs : Code g (.list a)) (f : Code a .flag) : Code g .flag

def takeLeft (x : Sum a b) (fallback : a) : a := match x with | .inl v => v | _ => fallback
def takeRight (x : Sum a b) (fallback : b) : b := match x with | .inr v => v | _ => fallback

def isGood (r : Except e a) := match r with | .ok _ => true | .error _ => false
def takeGood (r : Except e a) (fallback : a) := match r with | .ok x => x | _ => fallback
def takeFailure (r : Except e a) (fallback : e) := match r with | .error x => x | _ => fallback
def checked8 (a b : UInt8) := if a.toNat + b.toNat < 256 then some (a+b) else none
def checked16 (a b : UInt16) := if a.toNat + b.toNat < 65536 then some (a+b) else none
def firstByte : List UInt8 → Option (UInt8 × List UInt8)
  | [] => none | x::xs => some (x,xs)
def subBytes (xs : List UInt8) (off len : UInt16) : Option (List UInt8) :=
  if off.toNat + len.toNat ≤ xs.length then some ((xs.drop off.toNat).take len.toNat) else none
def lenByte (xs : List UInt8) := if xs.length < 256 then some xs.length.toUInt8 else none
def lenWord (xs : List UInt8) := if xs.length < 65536 then some xs.length.toUInt16 else none
def lenWide (xs : List UInt8) := xs.length.toUInt64
def tryFold (xs : List a) (s : b) (f : b → a → Except e b) : Except e b := xs.foldlM f s

/-- Each call consumes one unit of the entry budget. The first exit wins,
    including on the last permitted call. Exhaustion returns the current state. -/
def boundedLoop : Nat → S → (S → Except E S) → Except E S
  | 0, s, _ => .ok s
  | n+1, s, step =>
    match step s with
    | .ok next => boundedLoop n next step
    | .error exit => .error exit

-- Realize the dependent evaluator's equations once in Core. Generated function
-- certificates can then rewrite calls using their imported correctness theorems.
section
set_option maxHeartbeats 5000000

/-- Big-step semantics, structurally recursive on typed code. Default projections
    are used only behind the corresponding successful pattern tests in checked source. -/
def eval : Code g a → g.den → a.den
  | .arg, x => x
  | .unit, _ => ()
  | .flag b, _ => b | .byte n, _ => n | .word n, _ => n
  | .wordLit w b, _ => w.ofBits b
  | .signedLit w b, _ => w.ofBits b
  | .fixedBin op w a b, x => op.apply w (eval a x) (eval b x)
  | .fixedNot w a, x => w.complement (eval a x)
  | .wordBin op w a b, x => op.apply w (eval a x) (eval b x)
  | .wordCast src dst a, x => src.cast dst (eval a x)
  | .pair a b, x => (eval a x, eval b x)
  | .fst a, x => (eval a x).1 | .snd a, x => (eval a x).2
  | .wrap (a := t) _ a, x => @eval _ t a x | .unwrap (n := k) (a := t) a, x => @eval _ (.named k t) a x
  | .borrow (a := t) a, x => @eval _ t a x | .read (a := t) a, x => @eval _ (.ref t) a x | .view (a := t) a, x => @eval _ (.ref (.vec t)) a x
  | .inl _ a, x => .inl (eval a x) | .inr _ a, x => .inr (eval a x)
  | .isLeft a, x => (eval a x).isLeft
  | .left (a := t) a, x => takeLeft (eval a x) t.zero
  | .right (b := t) a, x => takeRight (eval a x) t.zero
  | .none _, _ => Option.none | .some a, x => Option.some (eval a x)
  | .isSome a, x => (eval a x).isSome
  | .content (a := t) a, x => (eval a x).getD t.zero
  | .ok _ a, x => Except.ok (eval a x) | .err _ a, x => Except.error (eval a x)
  | .isOk a, x => isGood (eval a x)
  | .good (a := t) a, x => takeGood (eval a x) t.zero
  | .failure (b := t) a, x => takeFailure (eval a x) t.zero
  | .add8 a b, x => (eval a x : UInt8) + eval b x
  | .sub8 a b, x => (eval a x : UInt8) - eval b x
  | .add16 a b, x => (eval a x : UInt16) + eval b x
  | .sub16 a b, x => (eval a x : UInt16) - eval b x
  | .checked8 a b, x => checked8 (eval a x) (eval b x)
  | .checked16 a b, x => checked16 (eval a x) (eval b x)
  | .widen a, x => (eval a x : UInt8).toUInt16
  | .low a, x => (eval a x : UInt16).toUInt8
  | .lt8 a b, x => decide ((eval a x : UInt8) < eval b x)
  | .first a, x => firstByte (eval a x)
  | .window a off len, x => subBytes (eval a x) (eval off x) (eval len x)
  | .len8 a, x => lenByte (eval a x)
  | .len16 a, x => lenWord (eval a x)
  | .len64 a, x => lenWide (eval a x)
  | .writeSegments out segs, x => writeSegments (eval out x) (eval segs x)
  | .tryFold xs s f, x => tryFold (eval xs x) (eval s x) (fun acc e => eval f (acc,e))
  | .boundedLoop limit s step, x => boundedLoop (eval limit x : UInt16).toNat (eval s x) (fun t => eval step t)
  | .arrayEq w a b, x => w.arrayEq (eval a x) (eval b x)
  | .arrayNil _, _ => #v[]
  | .arrayPush a b, x => (eval a x).push (eval b x)
  | .eq8 a b, x => eval a x == eval b x | .eq16 a b, x => eval a x == eval b x
  | .both a b, x => eval a x && eval b x | .neg a, x => !(eval a x)
  | .ite c yes no, x => if eval c x then eval yes x else eval no x
  | .letE v body, x => eval body (x, eval v x)
  | .call f a, x => eval f (eval a x)
  | .matchTotal _ body _, x => eval body x
  | .invoke _ f a, x => eval f (eval a x)
  | .fold xs s f, x => (eval xs x).foldl (fun acc e => eval f (acc,e)) (eval s x)
  | .all xs f, x => (eval xs x).all (eval f)

attribute [local simp] eval
end

structure Guard where
  domain : Ty
  test : Code domain .flag
  cover : MatchCover := []

def guards {g t} : Code g t → List Guard
  | .matchTotal (scrut := t) guard body cover => ⟨t,guard,cover⟩ :: guards body
  | .invoke _ _ a => guards a
  | .fixedBin _ _ a b | .wordBin _ _ a b | .arrayEq _ a b | .arrayPush a b | .add8 a b | .sub8 a b | .add16 a b | .sub16 a b | .checked8 a b | .checked16 a b | .lt8 a b
    | .pair a b | .eq8 a b | .eq16 a b | .both a b | .call a b | .letE a b | .all a b | .writeSegments a b => guards a ++ guards b
  | .boundedLoop a b c | .tryFold a b c | .window a b c | .ite a b c | .fold a b c => guards a ++ guards b ++ guards c
  | .fixedNot _ a | .wordCast _ _ a | .widen a | .low a | .ok _ a | .err _ a | .isOk a | .good a | .failure a | .first a | .len8 a | .len16 a | .len64 a
    | .fst a | .snd a | .wrap _ a | .unwrap a | .borrow a | .read a | .view a | .inl _ a
    | .inr _ a | .isLeft a | .left a | .right a | .some a | .isSome a | .content a | .neg a => guards a
  | .arg | .unit | .flag _ | .byte _ | .word _ | .wordLit _ _ | .signedLit _ _ | .none _ | .arrayNil _ => []

def Exhaustive : List Guard → Prop
  | [] => True
  | g::gs => (∀ x, eval g.test x = true) ∧ Exhaustive gs

def guardOr (a b : Code s .flag) : Code s .flag := match a,b with
  | .flag true,_ | _,.flag true => .flag true
  | _,_ => .ite a (.flag true) b

def anyGuard (gs : List (Code s .flag)) := gs.foldr guardOr (.flag false)

def orderedCode (v : Code g s) (arms : List (Code s .flag × Code g t)) (last : Code s .flag × Code g t) (cover : MatchCover := []) : Code g t :=
  .matchTotal (anyGuard ((arms++[last]).map Prod.fst))
    (arms.foldr (fun (test,b) rest => .ite (.call test v) b rest) last.2) cover

def firstHit {a} : List (Bool × a) → Option a
  | [] => none
  | (tested,v)::rest => if tested then some v else firstHit rest

section GuardProofs
set_option maxHeartbeats 5000000

theorem guardOr_meaning (a b : Code s .flag) (v : s.den) :
    eval (guardOr a b) v = (eval a v || eval b v) := by
  unfold guardOr
  split
  · rfl
  · change true = (eval a v || true)
    exact (Bool.or_true _).symm
  · change (if eval a v then true else eval b v) = (eval a v || eval b v)
    cases eval a v <;> rfl

theorem anyGuard_meaning (gs : List (Code s .flag)) (v : s.den) :
    eval (anyGuard gs) v = gs.any (fun a => eval a v) := by
  induction gs with
  | nil => rfl
  | cons a gs ih => simp [anyGuard,List.foldr_cons,guardOr_meaning] at ih ⊢; exact congrArg (fun b => eval a v || b) ih

/-- Follow one branch of the disjunction emitted by guardOr. -/
theorem guard_hit {test tail : Code s .flag} {x : s.den} (h : eval test x = true) :
    eval (.ite test (.flag true) tail) x = true := by simp [eval, h]

theorem guard_later {test tail : Code s .flag} {x : s.den} (h : eval tail x = true) :
    eval (.ite test (.flag true) tail) x = true := by simp [eval, h]

def selectGuard : Nat → Code s .flag → Code s .flag
  | 0, .ite test (.flag true) _ => test
  | n+1, .ite _ (.flag true) tail => selectGuard n tail
  | _, g => g

theorem covered_by (i : Nat) (g : Code s .flag) (x : s.den) :
    eval (selectGuard i g) x = true → eval g x = true := by
  fun_induction selectGuard i g with
  | case1 => exact guard_hit
  | case2 _ _ _ ih => exact fun h => guard_later (ih h)
  | case3 => exact id

private theorem eval_total (guard : Code s .flag) (b : Code g t) (cover : MatchCover) (x : g.den) :
    eval (.matchTotal guard b cover) x = eval b x := rfl
private theorem eval_if (c : Code g .flag) (a b : Code g t) (x : g.den) :
    eval (.ite c a b) x = (if eval c x then eval a x else eval b x) := rfl
private theorem eval_call (f : Code a b) (v : Code g a) (x : g.den) :
    eval (.call f v) x = eval f (eval v x) := rfl

/-- Last-arm default is sound only under a real coverage obligation. The hit is
    the earliest matching source arm, including overlaps. -/
theorem ordered_first (v : Code g s) (arms : List (Code s .flag × Code g t))
    (last : Code s .flag × Code g t) (x : g.den)
    (covered : ((arms++[last]).any fun a => eval a.1 (eval v x)) = true) (cover : MatchCover := []) :
    firstHit ((arms++[last]).map fun a => (eval a.1 (eval v x),eval a.2 x)) =
      some (eval (orderedCode v arms last cover) x) := by
  induction arms with
  | nil => simpa [firstHit,orderedCode,eval_total,eval_if,eval_call] using (show eval last.1 (eval v x) = true from by simpa using covered)
  | cons arm rest ih =>
    rcases arm with ⟨test,b⟩
    cases h : eval test (eval v x) with
    | true => simp [firstHit,orderedCode,eval_total,eval_if,eval_call,h]
    | false =>
      have tail : ((rest++[last]).any fun a => eval a.1 (eval v x)) = true := by simpa [h] using covered
      simpa [firstHit,orderedCode,eval_total,eval_if,eval_call,h] using ih tail

end GuardProofs

structure Cell (g : Ty) where
  ty : Ty
  code : Code g ty
  doc : String

def expect (t : Ty) (c : Cell g) : Except String (Code g t) :=
  if h : c.ty = t then .ok (h ▸ c.code) else .error "type mismatch"

structure Function where
  name : String
  dom : Ty
  cod : Ty
  code : Code dom cod

def Function.atTypes (f : Function) (a b : Ty) : Option (Code a b) :=
  if ha : f.dom = a then
    if hb : f.cod = b then some (ha ▸ hb ▸ f.code) else none
  else none

end IsoRust
