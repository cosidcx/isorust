import Lean
open Lean Meta Elab Term

/-- Read the snapshot as consecutive rows, retaining each actual LF byte and
the (possibly empty) final row. The expression never inserts a separator. -/
private def snapshotRows (path : String) : TermElabM Expr := do
  let dir ← getFileName
  let parent := (System.FilePath.mk dir).parent.getD "."
  let data ← IO.FS.readBinFile (parent / path)
  let mut rows : Array Expr := #[]
  let mut row : List UInt8 := []
  for x in data.data do
    row := x :: row
    if x == 10 then
      rows := rows.push (toExpr row.reverse)
      row := []
  rows := rows.push (toExpr row.reverse)
  mkListLit (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) rows.toList

syntax "include_iso_byte_rows " str : term
syntax "include_iso_bytes " str : term
elab_rules : term
  | `(include_iso_byte_rows $path:str) => snapshotRows path.getString
  | `(include_iso_bytes $path:str) => do mkAppM ``List.flatten #[← snapshotRows path.getString]
