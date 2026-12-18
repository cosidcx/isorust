import IsoRust.Packets
open IsoRust

private def need {α} : Except String α → IO α
  | .ok x => pure x | .error msg => throw (IO.userError msg)
private def label : List Tok → Option String
  | .id kind :: .id name :: rest =>
    if ["fn","struct","enum","const"].contains kind then some (kind ++ " " ++ name)
    else label (.id name :: rest)
  | _ :: rest => label rest
  | [] => none

-- Recover the declaration being read after the authoritative decoder reports an error.
-- Token prefixes and their labels are used only in error messages.
private def failingPiece : Nat → List Tok → Option String
  | 0, ts => label ts
  | _+1, [] => none
  | fuel+1, ts =>
    match takeTop 0 [] ts with
    | .error _ => label ts
    | .ok (item,rest) =>
      if (itemOf item).isOk then failingPiece fuel rest else label item

private def goodPrefix : List UInt8 → List Tok
  | [] => []
  | rev@(_ :: rest) =>
    match lexLine rev.reverse with
    | .ok ts => ts
    | .error _ => goodPrefix rest

private def decodeLabel (bytes : List UInt8) : Option String := Id.run do
  let mut flat := #[]
  for line in bytes.splitOn 10 do
    match lexLine line with
    | .ok ts => flat := flat ++ ts.toArray
    | .error _ =>
      let ts := flat.toList ++ goodPrefix line.reverse
      return failingPiece (ts.length+1) ts
  return failingPiece (flat.size+1) flat.toList

private def contextual (where_ : Option String) (msg : String) :=
  let msg := if msg == "non-exhaustive or unsupported pattern coverage" then
    msg ++ ". Check constructor fields and remaining scalar values (signed integer columns require a default)"
    else msg
  match where_ with | some owner => owner ++ ": " ++ msg | none => msg

private def program (bytes : List UInt8) : Res Program := do
  let items ← (decode bytes).mapError (fun msg => contextual (decodeLabel bytes) msg)
  items.foldlM (fun p item =>
    (addItem syntaxBudget p item).mapError fun msg =>
      let kind := match item with | .fnD .. => "fn" | .enumD .. => "enum" | .structD .. => "struct" | .constD .. => "const"
      contextual (some (kind ++ " " ++ Emit.itemName item)) msg) {}

private def save (dir : System.FilePath) (name text : String) : IO Unit := do
  let dest := dir / name
  if ← dest.pathExists then
    if (← IO.FS.readFile dest) == text then return
  IO.FS.writeFile dest text

def main (args : List String) : IO Unit := do
  let [actualPath, proposalPath, output] := args | throw (IO.userError "usage: driver ORIGINAL.rs PROPOSAL.rs OUT")
  let actual ← IO.FS.readFile actualPath
  let proposal ← IO.FS.readFile proposalPath
  let original ← need (program actual.toUTF8.data.toList)
  let candidate ← need (program proposal.toUTF8.data.toList)
  let dir := System.FilePath.mk output
  IO.FS.createDirAll dir
  save dir "native-types" (String.intercalate "\n" (original.shapes.map (·.name)))
  save dir "Layout.lean" (← need (Emit.schemas original))
  let mut modules := ["Layout"]
  for d in candidate.definitions do
    let id := Emit.moduleId d.fn.name
    save dir (Emit.shallowId d.fn.name++".lean") (Emit.renderShallow d)
    save dir (id++".lean") (← need (Emit.renderFn d))
    modules := modules++[Emit.shallowId d.fn.name,id]
  for u in (← need (Emit.packets actual.toUTF8.data.toList original)) do
    save dir (u.name++".lean") u.source
    modules := modules++[u.name]
  save dir "modules" (String.intercalate "\n" modules++"\n")
