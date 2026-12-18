import Init

/- Register/PC projection of 64-bit user-mode x86. Accepted instructions cannot
   read flags or access data memory. The only memory read is RET's stack word. -/
namespace X86

abbrev Word := BitVec 64
inductive Reg | ax | cx | dx | si | di deriving BEq, DecidableEq, Repr
abbrev Regs := Reg → Word

inductive Op
  | imm (dst : Reg) (v : Word)
  | mov (dst src : Reg)
  | mul (dst src : Reg)
  | add (dst src : Reg)
  | shr (dst : Reg) (count : Nat)
  | xor32 (dst src : Reg)
  | ror32cl (dst : Reg)
  | ret
  deriving DecidableEq, Repr

private def reg : Nat → Option Reg
  | 0 => some .ax | 1 => some .cx | 2 => some .dx
  | 6 => some .si | 7 => some .di | _ => none

private def modRM (b : UInt8) : Option (Reg × Reg) := do
  guard (b.toNat / 64 == 3)
  return (← reg (b.toNat % 8), ← reg (b.toNat / 8 % 8))

private def groupRM (group : Nat) (b : UInt8) : Option Reg := do
  guard (b.toNat / 8 == 24 + group)
  reg (b.toNat % 8)

private def little : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * little bs

def decodeOne : List UInt8 → Option (Op × List UInt8)
  | 0x48 :: 0x0f :: 0xaf :: m :: bs => do
    let (src, dst) ← modRM m
    return (.mul dst src, bs)
  | 0x48 :: 0x89 :: m :: bs => do
    let (dst, src) ← modRM m
    return (.mov dst src, bs)
  | 0x48 :: 0x01 :: m :: bs => do
    let (dst, src) ← modRM m
    return (.add dst src, bs)
  | 0x48 :: 0xc1 :: m :: n :: bs => do
    return (.shr (← groupRM 5 m) n.toNat, bs)
  | 0x48 :: op :: a :: b :: c :: d :: e :: f :: g :: h :: bs => do
    guard (op.toNat ≥ 0xb8 && op.toNat ≤ 0xbf)
    return (.imm (← reg (op.toNat - 0xb8)) (.ofNat 64 (little [a,b,c,d,e,f,g,h])), bs)
  | 0x31 :: m :: bs => do
    let (dst, src) ← modRM m
    return (.xor32 dst src, bs)
  | 0xd3 :: m :: bs => do
    return (.ror32cl (← groupRM 1 m), bs)
  | 0xc3 :: bs => some (.ret, bs)
  | _ => none

/-- Lengths come from bytes actually consumed, including prefixes. -/
def decode : Nat → List UInt8 → Option (List (Nat × Op))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, b :: bs => do
    let (op, rest) ← decodeOne (b :: bs)
    return (bs.length + 1 - rest.length, op) :: (← decode fuel rest)

structure CPU where
  r : Regs
  ip : Word
  sp : Word

def write (r : Regs) (dst : Reg) (v : Word) : Regs := fun i => if i = dst then v else r i

/-- 32-bit destination writes clear bits 63..32. CL contributes its low five bits. -/
def alu (r : Regs) : Op → Option Regs
  | .imm d k => some (write r d k)
  | .mov d s => some (write r d (r s))
  | .mul d s => some (write r d (r d * r s))
  | .add d s => some (write r d (r d + r s))
  | .shr d n => some (write r d (r d >>> (n % 64)))
  | .xor32 d s => some (write r d (((r d).setWidth 32 ^^^ (r s).setWidth 32).setWidth 64))
  | .ror32cl d => some (write r d (((r d).setWidth 32 |>.rotateRight ((r .cx).toNat % 32)).setWidth 64))
  | .ret => none

inductive Exit | fallthrough | returned deriving DecidableEq, Repr
abbrev Stack := Word → Option Word

def exec (stack : Stack) : List (Nat × Op) → CPU → Option (Exit × CPU)
  | [], s => some (.fallthrough, s)
  | [(_, .ret)], s => do
    let dest ← stack s.sp
    return (.returned, {s with ip := dest, sp := s.sp + 8})
  | (n, op) :: ops, s => do
    let regs ← alu s.r op
    exec stack ops {s with r := regs, ip := s.ip + .ofNat 64 n}

def run (bytes : List UInt8) (stack : Stack) (s : CPU) : Option (Exit × CPU) :=
  (decode bytes.length bytes).bind fun ops => exec stack ops s

end X86
