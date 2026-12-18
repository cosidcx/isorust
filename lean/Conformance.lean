import IsoRust.Compiler
import IsoRust.Framing
open IsoRust

private def input (s : String) : IO (UInt8 × UInt16 × List UInt8) := do
  let [x,y,body] := s.splitOn " " | throw (IO.userError "invalid conformance input")
  let some a := x.toNat? | throw (IO.userError "byte")
  let some b := y.toNat? | throw (IO.userError "word")
  let mut bs := []
  if body != "-" then
    for k in body.splitOn "," do
      let some n := k.toNat? | throw (IO.userError "slice byte")
      bs := n.toUInt8 :: bs
  return (a.toUInt8,b.toUInt16,bs.reverse)

def main (args : List String) : IO Unit := do
  let [manifest,inputs] := args | throw (IO.userError "manifest and inputs required")
  let cases ← ((← IO.FS.readFile inputs).splitOn "\n" |>.filter (!·.isEmpty)).mapM input
  let argTy := Ty.pair .byte (.pair .word (.ref (.list .byte)))
  for path in (← IO.FS.readFile manifest).splitOn "\n" do
    if path.isEmpty then continue
    let bytes := (← IO.FS.readBinFile path).data.toList
    let .ok p := checkedFile bytes | throw (IO.userError ("rejected corpus source "++path++": "++toString (match checkedFile bytes with | .error e => e | _ => "")))
    let .ok f := findFn p "test" | throw (IO.userError "missing entry")
    let some code := f.fn.atTypes argTy .word | throw (IO.userError "wrong corpus signature")
    for (x,y,bs) in cases do
      IO.println (toString ((eval code (x,y,bs) : UInt16).toNat))
