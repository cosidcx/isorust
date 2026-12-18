import IsoRust.Emit
namespace IsoRust.Emit

private def packNames : List String → String
  | [] => "()" | [a] => a | a::b::rest => "("++a++","++packNames (b::rest)++")"

def fieldsText (fs : List (String × Ty)) :=
  "["++String.intercalate "," (fs.map fun (n,t) => "("++str n++","++ty t++")")++"]"
def shapeText (s : Shape) :=
  let cs := s.ctors.map fun (n,fields) =>
    let payload := match fields with
      | .unit => ".unit"
      | .tuple ts => ".tuple ["++String.intercalate "," (ts.map ty)++"]"
      | .record fs => ".record "++fieldsText fs
    "("++str n++","++payload++")"
  "⟨"++str s.name++","++toString s.isEnum++","++toString s.tupleStruct++","++fieldsText s.fields++",["++String.intercalate "," cs++"]⟩"

def splitAtoms : Nat → List Tok → Res (List (List Tok))
  | 0,_ => reject "cannot partition token tape"
  | _+1,[] => pure []
  | n+1,ts => do
    let (head,rest) ← takeTop 0 [] ts
    return head :: (← splitAtoms n rest)

def itemName : Item → String
  | .constD n .. | .fnD n .. | .enumD n .. | .structD n .. => n

structure FileUnit where
  name : String
  source : String

def packets (data : List UInt8) (original : Program) : Res (List FileUnit) := do
  let mut units := []
  let rows := data.splitOn 10
  let mut lineSrc := "import IsoRust.Bytes\nimport IsoRust.Framing\nopen IsoRust\n"++options++"namespace Tape\n"
  let mut rowIds := []
  let mut flat := []
  for (row,i) in rows.zipIdx do
    let ts ← lexLine row
    let n := "l"++toString i
    lineSrc := lineSrc ++ "def "++n++" : Line where\n  raw := "++reprStr row++"\n  atoms := "++reprStr ts++
      "\n  cut := by decide\n  correct := by rfl\n"
    rowIds := rowIds++[n]; flat := flat++ts
  lineSrc := lineSrc ++ "def lines : List Line := ["++String.intercalate "," rowIds++"]\n"++
    "def rawRows : List (List UInt8) := include_iso_byte_rows \"input.rs\"\n"++
    "def bytes : List UInt8 := rawRows.flatten\n"++
    "theorem exactRows : rawRows = packRawRows (lines.map Line.raw) := by rfl\n"++
    "theorem exactBytes : bytes = [10].intercalate (lines.map Line.raw) :=\n"++
    "  (congrArg List.flatten exactRows).trans (flatten_packRawRows _)\nend Tape\n"
  units := [⟨"Tape",lineSrc⟩]
  let chunks ← splitAtoms (flat.length+1) flat
  let mut prev := ""
  let mut steps := []
  let mut pieces := []
  for atoms in chunks do
    let it ← itemOf atoms
    let n := itemName it
    let piece := "Piece_"++n; let binding := "Bind_"++n
    let stamp := "Stamps."++ident n
    let state := "States."++ident n
    let previous := if prev=="" then "({} : Program)" else "States."++ident prev
    let mut read := "import IsoRust.Framing\nopen IsoRust\n"++options++"namespace Stamps\ndef "++ident n++" : Piece where\n"
    read := read++"  atoms := "++reprStr atoms++"\n  item := ("++(reprStr it).replace "\n" "\n    "++")"++
      "\n  nonempty := by intro h; cases h\n  boundary := by intro tail; rfl\n  correct := by rfl\nend Stamps\n"
    units := units++[⟨piece,read⟩]; pieces := pieces++[stamp]
    let mut imports := "import Layout\nimport "++piece++"\n"++(if prev=="" then "" else "import Bind_"++prev++"\n")
    let mut update := ""
    match it with
    | .constD .. =>
      let some c := original.constant? n | reject ("missing constant "++n)
      imports := imports++"import "++moduleId n++"\n"
      update := "constants := "++previous++".constants ++ ["++reprStr c++"]"
    | .fnD .. =>
      let d ← findFn original n
      imports := imports++"import "++moduleId n++"\n"
      update := "functions := "++previous++".functions ++ [⟨Certified."++ident n++".fn,"++fieldsText d.params++",\"\"⟩]"
    | _ =>
      let s ← shapeAt original n
      update := "shapes := "++previous++".shapes ++ ["++shapeText s++"]"
    let step := "States."++ident ("step_"++n)
    let link := imports++"open IsoRust\n"++options++"namespace States\ndef "++ident n++
      " : Program := {"++previous++" with "++update++"}\ntheorem "++ident ("step_"++n)++
      " : advanceProgram "++previous++" "++stamp++".item = .ok "++state++" := by rfl\nend States\n"
    units := units++[⟨binding,link⟩]; steps := steps++[step]; prev := n
  require (!prev.isEmpty) "empty module"
  let entryNames := original.definitions.map (fun d => "Certified."++ident d.fn.name)
  let final := "States."++ident prev
  let trace := steps.foldr (fun s rest => "(.next "++s++" "++rest++")") "(.done _)"
  let anchor := "import Tape\nimport Bind_"++prev++"\nimport IsoRust.Certificate\nopen IsoRust\n"++options++
    "namespace Anchor\ndef pieces : List Piece := ["++String.intercalate "," pieces++"]\n"++
    "def entries : List Entry := ["++String.intercalate "," entryNames++"]\n"++
    "theorem read_original : decode Tape.bytes = .ok (pieces.map Piece.item) :=\n"++
    "  source_items Tape.bytes Tape.lines pieces (by intro h; cases h) Tape.exactBytes (by rfl)\n"++
    "theorem checked_original : checkedFile Tape.bytes = .ok "++final++" :=\n  checked_from read_original "++trace++"\n"++
    "theorem sealed : Bound Tape.bytes entries :=\n"++
    "  bind_from _ _ "++final++" _ read_original "++trace++" (by rfl)\n"++
    "theorem faithful (i : Nat) (e : Entry) (h : entries[i]? = some e) (x : e.fn.dom.den) :\n"++
    "    atIndex Tape.bytes i e.fn.dom e.fn.cod x = some (e.run x) := compiler_sound _ _ sealed i e h x\n"++
    "#print axioms sealed\n#print axioms faithful\nend Anchor\n"
  let mut layoutProof := "import Anchor\nopen IsoRust\n"++options++"namespace SchemaAPI\n"
  for s in original.shapes do
    let key := ident s.name
    let ref := "SchemaAPI."++key
    layoutProof := layoutProof++"def "++key++" : Shape := "++shapeText s++"\ntheorem "++ident ("original_"++s.name)++
      " : sourceShape Tape.bytes "++str s.name++" = some "++ref++" := by rw [sourceShape, Anchor.checked_original] <;> rfl\n"
    let ctors := if s.isEnum then s.ctors else [("mk",s.structFields)]
    for (variant,fields) in ctors do
      let ts := fields.values
      let args := ts.zipIdx.map (fun (t,i) => ("x"++toString i,t))
      let vals := args.map (fun (n,_) => ident n)
      let params := String.join (args.map fun (n,t) => " ("++ident n++" : ("++ty t++").den)")
      let body := appText ("Shallow."++key++"."++ident variant) vals
      layoutProof := layoutProof++"theorem "++ident (s.name++"_make_"++variant)++params++
        " : ctorMeaning "++ref++" "++str variant++" ["++String.intercalate "," (ts.map ty)++"] "++packNames vals++
        " = some "++body++" := by rfl\n"
      if s.isEnum then
        let prefixName := "Shallow."++key++"."
        layoutProof := layoutProof++"theorem "++ident (s.name++"_read_"++variant)++" (x : "++ref++".ty.den) : variantMeaning "++
          ref++" "++str variant++" "++ty (packTy ts)++" x = some ("++prefixName++ident ("is_"++variant)++
          " x, "++prefixName++ident ("payload_"++variant)++" x) := by rfl\n"
    for (field,t) in s.fields do
      layoutProof := layoutProof++"theorem "++ident (s.name++"_field_"++field)++" (x : "++ref++".ty.den) : fieldMeaning "++
        ref++" "++str field++" "++ty t++" x = some (Shallow."++key++"."++ident ("get_"++field)++" x) := by rfl\n"
  layoutProof := layoutProof++"end SchemaAPI\n"
  let mut exports := "import LayoutCertificates\nimport Anchor\nopen IsoRust\n"++options++"namespace Exported\n"
  for (d,i) in original.definitions.zipIdx do
    let input : Cell d.fn.dom := ⟨d.fn.dom,.arg,"input"⟩
    let projections ← unpackCells (d.params.map Prod.snd) input
    let view := appText ("Shallow."++ident d.fn.name) (projections.map Cell.doc)
    exports := exports++"theorem "++ident d.fn.name++" (input : ("++ty d.fn.dom++").den) :\n  atIndex Tape.bytes "++toString i++
      " "++ty d.fn.dom++" "++ty d.fn.cod++" input = some ("++view++") :=\n  Anchor.faithful "++toString i++" Certified."++ident d.fn.name++" (by rfl) input\n#print axioms "++ident d.fn.name++"\n"
  exports := exports++"end Exported\nnamespace SourceAPI\n"
  for c in original.constants do
    let n := ident c.name
    exports := exports++"theorem "++n++" : sourceConst Tape.bytes "++str c.name++" "++ty c.decl.fn.cod++
      " = some Shallow."++n++" := by rw [sourceConst, Anchor.checked_original] <;> rfl\n#print axioms "++n++"\n"
  for d in original.functions do
    let vals := d.params.map (fun (n,_) => ident n)
    let params := String.join (d.params.map fun (n,t) => " ("++ident n++" : ("++ty t++").den)")
    let n := ident d.fn.name
    let input := packNames vals
    exports := exports++"theorem "++n++params++" : sourceCall Tape.bytes "++str d.fn.name++" "++ty d.fn.dom++" "++ty d.fn.cod++
      " "++input++" = some ("++appText ("Shallow."++n) vals++") := by\n  rw [sourceCall, Anchor.checked_original]\n"++
      "  exact congrArg some (Certified."++ident ("law_"++d.fn.name)++" "++input++")\n#print axioms "++n++"\n"
  return units++[⟨"Anchor",anchor⟩,⟨"LayoutCertificates",layoutProof⟩,⟨"Exports",exports++"end SourceAPI\n"⟩]

end IsoRust.Emit
