import Exports
open IsoRust Shallow

namespace Overlay
abbrev Path := List String
def parent : Path := ["area"]
def protectedPath : Path := ["area","guard"]

/-- A fresh writable bind covers every old entry below its mount point, and a
    later read-only child covers that subtree. Sources have no hidden submounts. -/
def target (r : Rule) : Path := if At.is_Parent (Rule.get_at r) then parent else protectedPath
def applyMount (old : Path → Mode) (r : Rule) (path : Path) : Mode :=
  if (target r).isPrefixOf path then Rule.get_mode r else old path
def tree (rules : List Rule) : Path → Mode := rules.foldl applyMount (fun _ => Mode.ReadOnly)
def readMode (v : Visible) (path : Path) : Mode :=
  if protectedPath.isPrefixOf path then Visible.get_protected v else
  if parent.isPrefixOf path then Visible.get_parent v else Mode.ReadOnly

private theorem below_parent (path : Path) (h : protectedPath.isPrefixOf path = true) :
    parent.isPrefixOf path = true := by
  apply List.isPrefixOf_iff_prefix.mpr
  have prefixProof : List.IsPrefix parent protectedPath := ⟨["guard"],rfl⟩
  exact prefixProof.trans (List.isPrefixOf_iff_prefix.mp h)

theorem one_layer (v : Visible) (rule : Rule) (path : Path) :
    readMode (layer v rule) path = applyMount (readMode v) rule path := by
  rcases rule with ⟨at_,m⟩
  rcases at_ with ⟨⟩ | ⟨⟩ <;>
    by_cases hp : parent.isPrefixOf path = true <;> by_cases hg : protectedPath.isPrefixOf path = true <;>
      simp_all [readMode,layer,applyMount,target,At.is_Parent,Rule.get_at,Rule.get_mode,
                Visible.mk,Visible.get_protected,Visible.get_parent,below_parent path]

theorem fold_layers (rules : List Rule) (v : Visible) :
    readMode (rules.foldl layer v) = rules.foldl applyMount (readMode v) := by
  induction rules generalizing v with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,ih]
    rw [show readMode (layer v r) = applyMount (readMode v) r by funext p; exact one_layer v r p]

theorem final_tree (rules : List Rule) : readMode (final_view rules) = tree rules := by
  unfold final_view tree
  rw [fold_layers]
  congr 1
  funext p
  simp [readMode,Visible.mk,Visible.get_parent,Visible.get_protected]

theorem protected_readonly (rules : List Rule) (admitted : safe rules = true)
    (path : Path) (under : List.IsPrefix protectedPath path) : tree rules path = Mode.ReadOnly := by
  have h := List.isPrefixOf_iff_prefix.mpr under
  rw [← final_tree]
  simp only [readMode,h,↓reduceIte]
  unfold safe at admitted
  generalize final_view rules = v at *
  rcases v with ⟨outer,child⟩
  rcases child with ⟨⟩ | ⟨⟩ <;> first | rfl | cases admitted

/-- Relates the policy word the original .rs returned to every final visible descendant. -/
theorem source_safe (rules : List Rule)
    (granted : sourceCall Tape.bytes "safe" (.ref (.list Layouts.Rule)) .flag rules = some true)
    (path : Path) (under : List.IsPrefix protectedPath path) : tree rules path = Mode.ReadOnly := by
  exact protected_readonly rules (Option.some.inj ((SourceAPI.safe rules).symm.trans granted)) path under

def parentRW := Rule.mk At.Parent Mode.ReadWrite
def childRO := Rule.mk At.Protected Mode.ReadOnly

theorem order_matters :
    safe [parentRW,childRO] = true ∧ tree [parentRW,childRO] ["area","free"] = Mode.ReadWrite ∧
    safe [childRO,parentRW] = false ∧ tree [childRO,parentRW] ["area","guard","x"] = Mode.ReadWrite :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms source_safe
#print axioms order_matters
end Overlay
