import Lean
import IsoRust.Certificate

open Lean Elab Command Meta

namespace IsoRust.PublicAPI

private def packArgs : List Expr → MetaM Expr
  | [] => pure (toExpr ())
  | [x] => pure x
  | x::y::xs => do mkAppM ``Prod.mk #[x, ← packArgs (y::xs)]

private def auditedTheorem (name : Name) : MetaM TheoremVal := do
  let .thmInfo thm ← getConstInfo name | throwError "missing required theorem {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms name do
    unless allowed.contains ax do throwError "unapproved axiom {ax} in {name}"
  return thm

/-- Pin the two sides of each source-facing theorem independently of the printer. -/
private def checkTheorem (decl : Decl) : MetaM Unit := do
  let key := decl.fn.name
  let thm ← auditedTheorem (Name.str `SourceAPI key)
  forallTelescope thm.type fun args eqn => do
    unless args.size == decl.params.length && eqn.isAppOfArity ``Eq 3 do
      throwError "unexpected public signature for {key}"
    let lhs := eqn.getAppArgs[1]!
    let rhs := eqn.getAppArgs[2]!
    unless lhs.isAppOfArity ``sourceCall 5 && rhs.isAppOfArity ``Option.some 2 do
      throwError "expected a sourceCall/shallow equation for {key}"
    let xs := lhs.getAppArgs
    let packed ← packArgs args.toList
    unless xs[0]!.isConstOf `Tape.bytes && (← isDefEq xs[1]! (toExpr key)) &&
        (← isDefEq xs[4]! packed) do
      throwError "incorrect source name or argument order for {key}"
    let view := mkAppN (mkConst (Name.str `Shallow key)) args
    unless ← isDefEq rhs.appArg! view do
      throwError "incorrect shallow function or argument order for {key}"

private def checkConstant (c : Constant) : MetaM Unit := do
  let thm ← auditedTheorem (Name.str `SourceAPI c.name)
  let eqn := thm.type
  unless eqn.isAppOfArity ``Eq 3 do throwError "expected a constant equation for {c.name}"
  let lhs := eqn.getAppArgs[1]!
  let rhs := eqn.getAppArgs[2]!
  let ty := match c.value with
    | .byte _ => mkConst ``Ty.byte | .word _ => mkConst ``Ty.word | .flag _ => mkConst ``Ty.flag
    | .uint .w32 _ => mkConst ``Ty.u32 | .uint .w64 _ => mkConst ``Ty.u64
    | .signed w _ => mkApp (mkConst ``Ty.signed)
        (mkConst (Name.str ``FixedWidth (match w with
          | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64"
          | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64")))
  unless lhs.isAppOfArity ``sourceConst 3 && lhs.getAppArgs[0]!.isConstOf `Tape.bytes &&
      (← isDefEq lhs.getAppArgs[1]! (toExpr c.name)) && lhs.appArg! == ty &&
      rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isConstOf (Name.str `Shallow c.name) do
    throwError "incorrect source constant or shallow name for {c.name}"

syntax "check_iso_claim " ident : command
elab_rules : command
  | `(check_iso_claim $n:ident) => liftTermElabM do
    discard <| auditedTheorem n.getId

syntax "check_iso_exports " str : command
elab_rules : command
  | `(check_iso_exports $raw:str) => do
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let bytes ← IO.FS.readBinFile (dir / raw.getString)
    let .ok program := checkedFile bytes.data.toList | throwError "invalid original IsoRust source"
    let emitted ← IO.FS.readFile (dir / "modules")
    let modules := emitted.splitOn "\n"
    let types ← IO.FS.readFile (dir / "native-types")
    unless types == String.intercalate "\n" (program.shapes.map (·.name)) do
      throwError "native type inventory disagrees with original source"
    let original := program.definitions.map (·.fn.name)
    for prefix_ in ["View_", "Fn_"] do
      unless modules.filter (·.startsWith prefix_) == original.map (prefix_ ++ ·) do
        throwError "emitted function inventory disagrees with original source"
    liftTermElabM do
      for c in program.constants do checkConstant c
      for decl in program.functions do checkTheorem decl

end IsoRust.PublicAPI
