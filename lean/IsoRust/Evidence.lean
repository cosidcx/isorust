import Lean
import IsoRust.Certificate

namespace IsoRust.Evidence

/-- The consumer defines which worlds can produce an observation and what may be authorized. -/
structure Model (Observation : Type) where
  World : Type
  compatible : Observation → World → Prop
  permits : World → Prop

/-- An affirmative decision has a possible origin and is justified in every compatible world. -/
def Model.Supports {Observation : Type} (model : Model Observation) (o : Observation) : Prop :=
  (∃ w, model.compatible o w) ∧ ∀ w, model.compatible o w → model.permits w

/-- A decision may conservatively decline even when a particular observation would suffice. -/
def Sufficient {Observation : Type} (model : Model Observation)
    (call : Observation → Option Bool) : Prop :=
  ∀ o, call o = some true → model.Supports o

end IsoRust.Evidence

namespace IsoRust.Evidence
open Lean Elab Term Meta

/-- Recover the *packed* source call from the certified export. In particular a missing
    or non-Boolean entry cannot make the premise of Sufficient vacuously false. -/
syntax "iso_source_decision " str str : term
elab_rules : term
  | `(iso_source_decision $file:str $key:str) => do
    let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
    let bytes ← IO.FS.readBinFile (dir / file.getString)
    let .ok program := checkedFile bytes.data.toList | throwError "invalid original IsoRust source"
    let name := key.getString
    let some decl := program.functions.find? (fun d => d.fn.name == name)
      | throwError "unknown IsoRust decision function {name}"
    unless decl.fn.cod == .flag do throwError "IsoRust decision {name} must return bool"
    let .thmInfo source ← getConstInfo (Name.str `SourceAPI name)
      | throwError "missing source theorem for decision {name}"
    forallTelescope source.type fun _ eqn => do
      unless eqn.isAppOfArity ``Eq 3 do throwError "invalid source theorem for {name}"
      let lhs := eqn.getAppArgs[1]!
      unless lhs.isAppOfArity ``sourceCall 5 do throwError "expected a source call for {name}"
      return lhs.appFn!

end IsoRust.Evidence
