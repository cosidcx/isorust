import IsoRust.Framing
open IsoRust

private def checkedProgram (path : String) : IO Program := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  match checkedFile bytes with
  | .ok p => return p
  | .error message => throw (IO.userError (path ++ ": " ++ message))

private def entry (p : Program) (name : String) (dom cod : Ty) : IO (Code dom cod) := do
  let .ok f := findFn p name | throw (IO.userError ("missing " ++ name))
  let some c := f.fn.atTypes dom cod | throw (IO.userError ("wrong signature for " ++ name))
  return c

private def rows (path : String) : IO (List String) := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)

private def readWord (w : WordWidth) (text : String) : IO w.den := do
  let some n := text.toNat? | throw (IO.userError text)
  unless n < 2^w.bits do throw (IO.userError ("out of range: " ++ text))
  return w.ofBits (BitVec.ofNat w.bits n)

private def display [ToString α] (xs : Vector (Option α) 10) : String :=
  String.intercalate " " (xs.toList.map fun x => (x.map toString).getD "-")

private def rejected : List String := [
  "fn f(a:u32,b:u32)->u32 { a + b }",
  "fn f(a:u64,b:u64)->u64 { a * b }",
  "fn f(a:u64,n:u32)->u64 { a >> n }",
  "fn f(a:u32,n:u32)->u32 { a << n }",
  "fn f(a:u32,b:u64)->u32 { a ^ b }",
  "fn f(a:u64,b:u32)->u64 { a.wrapping_add(b) }",
  "fn f(a:u64,n:u64)->u64 { a.wrapping_shr(n) }",
  "fn f(a:u32,b:u32)->u32 { a.checked_add(b) }",
  "fn f(a:u64)->u32 { a }",
  "fn f()->u32 { 4294967296u32 }",
  "fn f()->u64 { 18446744073709551616u64 }",
  "fn f(a:u64)->u64 { match a { 18446744073709551616u64 => a, _ => a, } }",
  "fn f(a:u32)->u32 { match a { 4294967295u32 => a, } }",
  "struct u64 { value:bool }"]

def main (args : List String) : IO Unit := do
  match args with
  | ["reject"] =>
    for source in rejected do
      if (checkedFile source.toUTF8.data.toList).isOk then
        throw (IO.userError ("unexpectedly accepted " ++ source))
    IO.println s!"{rejected.length} out-of-subset sources rejected"
  | ["pcg", path, inputs] =>
    let f ← entry (← checkedProgram path) "step" (.pair .u64 .u64) (.pair .u64 .u32)
    for row in ← rows inputs do
      let [s,i] := row.splitOn " " | throw (IO.userError row)
      let state ← readWord .w64 s
      let increment ← readWord .w64 i
      let (next, output) := eval f (state, increment)
      IO.println s!"{next} {output}"
  | ["words", path, inputs] =>
    let p ← checkedProgram path
    let f32 ← entry p "probe32" (.pair .u32 (.pair .u32 .u32)) (.array 10 (.opt .u32))
    let f64 ← entry p "probe64" (.pair .u64 (.pair .u64 .u32)) (.array 10 (.opt .u64))
    for row in ← rows inputs do
      let [x,y,k] := row.splitOn " " | throw (IO.userError row)
      let a ← readWord .w64 x
      let b ← readWord .w64 y
      let n ← readWord .w32 k
      IO.println (display (eval f32 (a.toUInt32, b.toUInt32, n)) ++ " " ++ display (eval f64 (a, b, n)))
  | _ => throw (IO.userError "expected reject, pcg SNAPSHOT INPUTS or words SNAPSHOT INPUTS")
