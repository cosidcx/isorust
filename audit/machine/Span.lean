import Lean

open Lean Elab Term in
/-- Elaborates a bounded file interval directly from the release image. The
    resulting closed octet literal is retained in the checked declaration. -/
elab "elf_bytes " file:str start:num len:num : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let image ← IO.FS.readBinFile (dir / file.getString)
  let off := start.getNat
  let stop := off + len.getNat
  unless stop ≤ image.size do throwError "ELF interval outside file"
  return toExpr (image.data.extract off stop).toList
