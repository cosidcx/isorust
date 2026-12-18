import IsoRust.Schema
namespace IsoRust

private def u8 := Ty.byte
private def u16 := Ty.word
private def buffer := Ty.ref (.list .byte)

def WordOp.ofRust? : String → Option WordOp
  | "^" => some .xor
  | "wrapping_add" => some .wrappingAdd | "checked_add" => some .checkedAdd
  | "wrapping_mul" => some .wrappingMul | "checked_mul" => some .checkedMul
  | "wrapping_shr" => some .wrappingShr | "checked_shr" => some .checkedShr
  | "rotate_right" => some .rotateRight
  | _ => none

def wordBinary (op : WordOp) (w : WordWidth) (x y : Cell g) : Res (Cell g) := do
  return ⟨op.result w, .wordBin op w (← expect (.uint w) x) (← expect (op.rhs w) y),
    appText "IsoRust.WordOp.apply" [reprStr op, reprStr w, x.doc, y.doc]⟩

def FixedOp.ofRust? : String → Option FixedOp
  | "wrapping_add" => some .add | "wrapping_sub" => some .sub | "wrapping_mul" => some .mul
  | "saturating_add" => some .satAdd | "saturating_sub" => some .satSub | "saturating_mul" => some .satMul
  | "checked_add" => some .checkedAdd | "checked_sub" => some .checkedSub | "checked_mul" => some .checkedMul
  | "checked_div" => some .div | "checked_rem" => some .rem
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le
  | ">" => some .gt | ">=" => some .ge
  | "&" => some .band | "|" => some .bor | "^" => some .xor
  | "wrapping_shl" => some .shl | "checked_shl" => some .checkedShl
  | "wrapping_shr" => some .shr | "checked_shr" => some .checkedShr
  | "rotate_left" => some .rol | "rotate_right" => some .ror
  | _ => none

def fixedBinary (op : FixedOp) (w : FixedWidth) (x y : Cell g) : Res (Cell g) := do
  return ⟨op.result w, .fixedBin op w (← expect w.ty x) (← expect (op.rhs w) y),
    appText "IsoRust.FixedOp.apply" [reprStr op, reprStr w, x.doc, y.doc]⟩

def arrayComparison (name : String) (w : FixedWidth) (n : Nat) (x y : Cell g) : Res (Cell g) := do
  let ty := Ty.array n w.ty
  let eq := Code.arrayEq w (← expect ty x) (← expect ty y)
  let text := appText "IsoRust.FixedWidth.arrayEq" [reprStr w, x.doc, y.doc]
  if name == "!=" then return ⟨.flag,.neg eq,"(!" ++ text ++ ")"⟩
  return ⟨.flag,eq,text⟩

def primInputs (name : String) : Option (List Ty) := match name with
  | "::iso_primitives::wrapping_add8" | "::iso_primitives::wrapping_sub8"
  | "::iso_primitives::checked_add8" | "::iso_primitives::lt8" | "::iso_primitives::eq8" => some [u8,u8]
  | "::iso_primitives::wrapping_add16" | "::iso_primitives::wrapping_sub16"
  | "::iso_primitives::checked_add16" | "::iso_primitives::eq16" => some [u16,u16]
  | "::iso_primitives::widen8" => some [u8]
  | "::iso_primitives::low8" => some [u16]
  | "::iso_primitives::split_first" | "::iso_primitives::length8"
  | "::iso_primitives::length16" | "::iso_primitives::length64" => some [buffer]
  | "::iso_primitives::bounded_view" => some [buffer,u16,u16]
  | _ => none

def primCell (name : String) (vs : List (Cell g)) : Res (Cell g) := do
  let text := fun n => appText n (vs.map Cell.doc)
  let infixDoc := fun (x y : Cell g) op => "("++x.doc++" "++op++" "++y.doc++")"
  match name, vs with
  | "::iso_primitives::wrapping_add8",[x,y] => return ⟨.byte,.add8 (← expect .byte x) (← expect .byte y),infixDoc x y "+"⟩
  | "::iso_primitives::wrapping_sub8",[x,y] => return ⟨.byte,.sub8 (← expect .byte x) (← expect .byte y),infixDoc x y "-"⟩
  | "::iso_primitives::wrapping_add16",[x,y] => return ⟨.word,.add16 (← expect .word x) (← expect .word y),infixDoc x y "+"⟩
  | "::iso_primitives::wrapping_sub16",[x,y] => return ⟨.word,.sub16 (← expect .word x) (← expect .word y),infixDoc x y "-"⟩
  | "::iso_primitives::checked_add8",[x,y] => return ⟨.opt .byte,.checked8 (← expect .byte x) (← expect .byte y),text "IsoRust.checked8"⟩
  | "::iso_primitives::checked_add16",[x,y] => return ⟨.opt .word,.checked16 (← expect .word x) (← expect .word y),text "IsoRust.checked16"⟩
  | "::iso_primitives::eq8",[x,y] => return ⟨.flag,.eq8 (← expect .byte x) (← expect .byte y),infixDoc x y "=="⟩
  | "::iso_primitives::eq16",[x,y] => return ⟨.flag,.eq16 (← expect .word x) (← expect .word y),infixDoc x y "=="⟩
  | "::iso_primitives::lt8",[x,y] => return ⟨.flag,.lt8 (← expect .byte x) (← expect .byte y),"(decide "++infixDoc x y "<"++")"⟩
  | "::iso_primitives::widen8",[x] => return ⟨.word,.widen (← expect .byte x),"("++x.doc++").toUInt16"⟩
  | "::iso_primitives::low8",[x] => return ⟨.byte,.low (← expect .word x),"("++x.doc++").toUInt8"⟩
  | "::iso_primitives::split_first",[x] => return ⟨.opt (.pair .byte buffer),.first (← expect buffer x),text "IsoRust.firstByte"⟩
  | "::iso_primitives::length8",[x] => return ⟨.opt .byte,.len8 (← expect buffer x),text "IsoRust.lenByte"⟩
  | "::iso_primitives::length16",[x] => return ⟨.opt .word,.len16 (← expect buffer x),text "IsoRust.lenWord"⟩
  | "::iso_primitives::length64",[x] => return ⟨.u64,.len64 (← expect buffer x),text "IsoRust.lenWide"⟩
  | "::iso_primitives::bounded_view",[x,o,l] => return ⟨.opt buffer,.window (← expect buffer x) (← expect .word o) (← expect .word l),text "IsoRust.subBytes"⟩
  | _,_ => reject "unknown primitive or arity"
end IsoRust
