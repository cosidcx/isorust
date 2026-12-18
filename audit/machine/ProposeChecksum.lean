import ChecksumImage
import Lean
open Checksum
namespace Propose

structure Pool where
  nodes : Std.HashMap B String := {}
  vecs : Std.HashMap V String := {}
  states : Std.HashMap String String := {}
  text : Array String := #[]

abbrev M := StateM Pool
def emit (s : String) : M Unit := modify fun p => {p with text := p.text.push s}

def node (v : B) : M String := do
  if let some name := (← get).nodes[v]? then return name
  let term ← match v with
    | .lit x => pure s!".lit {x}"
    | .input i => pure s!".input {i}"
    | .incoming i => pure s!".incoming {i}"
    | .plus a b => do pure s!".plus {← node a} {← node b}"
    | .distance a b => do pure s!".distance {← node a} {← node b}"
    | .carry a b c d e f g h => do
      pure s!".carry {← node a} {← node b} {← node c} {← node d} {← node e} {← node f} {← node g} {← node h}"
  let name := s!"b{(← get).nodes.size}"
  modify fun p => {p with nodes := p.nodes.insert v name}
  emit s!"def {name} : B := {term}"
  return name

def vec (v : V) : M String := do
  if let some name := (← get).vecs[v]? then return name
  let bs ← v.mapM node
  let name := s!"v{(← get).vecs.size}"
  modify fun p => {p with vecs := p.vecs.insert v name}
  emit s!"def {name} : V := [{String.intercalate "," bs}]"
  return name

def state (s : State) : M String := do
  let regs ← s.xmm.mapM vec
  let term := "{" ++ s!"pc:={s.pc},i:={reprStr s.i},j:={reprStr s.j},z:={reprStr s.z},c:={reprStr s.c},di:={← vec s.di},acc:={← vec s.acc},xmm:=[{String.intercalate "," regs}],reads:={reprStr s.reads}" ++ "}"
  if let some name := (← get).states[term]? then return name
  let name := s!"s{(← get).states.size}"
  modify fun p => {p with states := p.states.insert term name}
  emit s!"def {name} : State := {term}"
  return name

/-- Untrusted computation of proposed checkpoints. Only kernel-checked
    advance equations and a final normalization can make a theorem. -/
def suggest (tab : Table) (skip stop n stride : Nat) : M (Option Lean.Json) := do
  let mut s : State := {}
  let mut points := #[]
  for i in [:160] do
    if s.pc == stop then
      if i%stride != 0 then points := points.push (i, ← state s)
      let some f := (lane s.di 3).form | return none
      return some (Lean.toJson (n, points, f.ids))
    if s.pc == skip then return none
    let some inst := tab[s.pc]?.join | return none
    let some after := step n s inst | return none
    s := after
    if (i+1)%stride == 0 then points := points.push (i+1, ← state s)
  return none

end Propose

open Propose ChecksumImage in
def main (args : List String) : IO Unit := do
  let [groupSize, path] := args | throw (IO.userError "group size and output directory required")
  let size := groupSize.toNat!
  unless size > 0 do throw (IO.userError "empty group")
  let dir := System.FilePath.mk path
  for q in [:(256+size-1)/size] do
    let low := q*size
    let group := s!"Group{low}"
    let (rows, pool) := ((List.range' low (min size (256-low))).mapM fun n =>
      suggest table skip stop n 3).run {}
    unless rows.all Option.isSome do throw (IO.userError s!"unsupported execution in {group}")
    IO.FS.writeFile (dir / s!"{group}Data.lean") ("import ChecksumTable\nnamespace " ++ group ++
      "\nopen Checksum\nset_option Elab.async false\n" ++ String.intercalate "\n" pool.text.toList ++ "\nend " ++ group ++ "\n")
    IO.FS.writeFile (dir / s!"{group}.json") (Lean.toJson (rows.filterMap id)).compress
  IO.FS.writeFile (dir / "ChecksumTable.lean") ("import ChecksumCheck\nopen Checksum\nnamespace ChecksumTable\n" ++
    "def code : Table := (" ++ reprStr table.toList ++ " : List (Option Ins)).toArray\nend ChecksumTable\n")
