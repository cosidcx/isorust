import IsoRust.Certificate

namespace IsoRust
namespace Emit

def str (s : String) := reprStr s

def ty : Ty → String
  | .unit => "Ty.unit" | .flag => "Ty.flag" | .byte => "Ty.byte" | .word => "Ty.word"
  | .outBytes => "Ty.outBytes" | .writeResult => "Ty.writeResult"
  | .uint .w32 => "Ty.u32" | .uint .w64 => "Ty.u64"
  | .signed w => appText "Ty.signed" [reprStr w]
  | .list a => appText "Ty.list" [ty a] | .ref a => appText "Ty.ref" [ty a]
  | .vec a => appText "Ty.vec" [ty a] | .opt a => appText "Ty.opt" [ty a]
  | .pair a b => appText "Ty.pair" [ty a,ty b] | .sum a b => appText "Ty.sum" [ty a,ty b]
  | .result a b => appText "Ty.result" [ty a,ty b]
  | .array n a => appText "Ty.array" [toString n,ty a]
  | .named n _ => "Layouts."++ident n

def quoted {g t : Ty} (e : Code g t) : String := Id.run do
  let inner := match e with
    | .arg => "Code.arg" | .unit => "Code.unit"
    | .byte b => appText "Code.byte" [toString b.toNat]
    | .word n => appText "Code.word" [toString n.toNat]
    | .wordLit w n => appText "Code.wordLit" [reprStr w, toString n.toNat]
    | .signedLit w n => appText "Code.signedLit" [reprStr w, toString n.toNat]
    | .fixedBin op w a b => appText "Code.fixedBin" [reprStr op, reprStr w, quoted a, quoted b]
    | .fixedNot w x => appText "Code.fixedNot" [reprStr w, quoted x]
    | .wordBin op w a b => appText "Code.wordBin" [reprStr op, reprStr w, quoted a, quoted b]
    | .wordCast src dst a => appText "Code.wordCast" [reprStr src, reprStr dst, quoted a]
    | .flag b => appText "Code.flag" [toString b]
    | .pair a b => appText "Code.pair" [quoted a,quoted b]
    | .fst a => appText "Code.fst" [quoted a] | .snd a => appText "Code.snd" [quoted a]
    | .wrap n a => appText "Code.wrap" [str n,quoted a] | .unwrap a => appText "Code.unwrap" [quoted a]
    | .borrow a => appText "Code.borrow" [quoted a] | .read a => appText "Code.read" [quoted a]
    | .view a => appText "Code.view" [quoted a]
    | .inl t a => appText "Code.inl" [ty t,quoted a] | .inr t a => appText "Code.inr" [ty t,quoted a]
    | .isLeft a => appText "Code.isLeft" [quoted a] | .left a => appText "Code.left" [quoted a]
    | .right a => appText "Code.right" [quoted a]
    | .none a => appText "Code.none" [ty a] | .some a => appText "Code.some" [quoted a]
    | .isSome a => appText "Code.isSome" [quoted a] | .content a => appText "Code.content" [quoted a]
    | .ok t a => appText "Code.ok" [ty t,quoted a]
    | .err t a => appText "Code.err" [ty t,quoted a]
    | .isOk a => appText "Code.isOk" [quoted a]
    | .good a => appText "Code.good" [quoted a]
    | .failure a => appText "Code.failure" [quoted a]
    | .first a => appText "Code.first" [quoted a]
    | .len8 a => appText "Code.len8" [quoted a]
    | .len16 a => appText "Code.len16" [quoted a]
    | .len64 a => appText "Code.len64" [quoted a]
    | .writeSegments a b => appText "Code.writeSegments" [quoted a,quoted b]
    | .add8 a b => appText "Code.add8" [quoted a,quoted b]
    | .sub8 a b => appText "Code.sub8" [quoted a,quoted b]
    | .add16 a b => appText "Code.add16" [quoted a,quoted b]
    | .sub16 a b => appText "Code.sub16" [quoted a,quoted b]
    | .checked8 a b => appText "Code.checked8" [quoted a,quoted b]
    | .checked16 a b => appText "Code.checked16" [quoted a,quoted b]
    | .lt8 a b => appText "Code.lt8" [quoted a,quoted b]
    | .window a b c => appText "Code.window" [quoted a,quoted b,quoted c]
    | .tryFold a b c => appText "Code.tryFold" [quoted a,quoted b,quoted c]
    | .boundedLoop a b c => appText "Code.boundedLoop" [quoted a,quoted b,quoted c]
    | .widen a => appText "Code.widen" [quoted a] | .low a => appText "Code.low" [quoted a]
    | .arrayEq w a b => appText "Code.arrayEq" [reprStr w,quoted a,quoted b]
    | .arrayNil a => appText "Code.arrayNil" [ty a]
    | .arrayPush a b => appText "Code.arrayPush" [quoted a,quoted b]
    | .eq8 a b => appText "Code.eq8" [quoted a,quoted b] | .eq16 a b => appText "Code.eq16" [quoted a,quoted b]
    | .both a b => appText "Code.both" [quoted a,quoted b] | .neg a => appText "Code.neg" [quoted a]
    | .ite c a b => appText "Code.ite" [quoted c,quoted a,quoted b]
    | .call f a => appText "Code.call" [quoted f,quoted a]
    | .letE v b => appText "Code.letE" [quoted v,quoted b]
    | .matchTotal test b cover => appText "Code.matchTotal" [quoted test,quoted b,"("++reprStr cover++")"]
    | .invoke n _ a => appText "Code.invoke" [str n,"Deep."++ident n,quoted a]
    | .fold xs s f => appText "Code.fold" [quoted xs,quoted s,quoted f]
    | .all xs f => appText "Code.all" [quoted xs,quoted f]
  return "("++inner++" : Code "++ty g++" "++ty t++")"

def decl (n : String) (args : List (String × Ty)) (ret body : String) :=
  "def "++n++String.join (args.map fun (k,t) => " ("++ident k++" : "++typeText t++")")++
    " : "++ret++" :=\n  "++body.replace "\n" "\n  "++"\n"

private def indexed (args : List Ty) := args.zipIdx.map (fun (t,i) => ("v"++toString i,t))
-- Build display projections using actual input variables; no fabricated values are needed.
private def params (args : List (String × Ty)) : Res (List (Cell (packTy (args.map Prod.snd)))) := do
  let ts := args.map Prod.snd
  let xs ← unpackCells ts ⟨packTy ts,.arg,"input"⟩
  return (xs.zip args).map fun (v,(name,_)) => shown v (ident name)

def schemas (p : Program) : Res String := do
  let mut body := "import IsoRust.Core\nopen IsoRust\nnamespace Layouts\n"
  for s in p.shapes do
    body := body ++ "def "++ident s.name++" : Ty := Ty.named "++str s.name++" "++ty s.layout++"\n"
  body := body ++ "end Layouts\nnamespace Shallow\n"
  for s in p.shapes do
    let n := ident s.name
    body := body ++ "abbrev "++n++" := "++typeText s.layout++"\n"
    let self : Cell s.layout := ⟨s.layout,.arg,ident "value"⟩
    let vals := [("value",s.ty)]
    if s.isEnum then
      for (k,fields) in s.ctors do
        let ts := fields.values
        let args := match fields with | .record fs => fs | _ => indexed ts
        let cs ← params args
        let made ← inject s.ctors k (packCell cs)
        let (test,payload) ← narrow s.ctors k self
        body := body ++ decl (n++"."++ident k) args n made.doc
        body := body ++ decl (n++"."++ident ("is_"++k)) vals "Bool" test.doc
        body := body ++ decl (n++"."++ident ("payload_"++k)) vals (typeText (packTy ts)) payload.doc
    else
      let ts := s.fields.map Prod.snd
      let vs ← params (indexed ts)
      body := body ++ decl (n++".mk") (indexed ts) n (packCell vs).doc
      for ((k,t),v) in s.fields.zip (← unpackCells ts self) do
        body := body ++ decl (n++"."++ident ("get_"++k)) vals (typeText t) v.doc
  return body ++ "end Shallow\n"

def options := "set_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n"
def moduleId (n : String) := "Fn_" ++ n

def dependencies {g t} : Code g t → List String
  | .matchTotal guard b _ => dependencies guard ++ dependencies b
  | .invoke n _ a => n :: dependencies a
  | .fixedBin _ _ a b | .wordBin _ _ a b | .arrayEq _ a b | .arrayPush a b | .add8 a b | .sub8 a b | .add16 a b | .sub16 a b | .checked8 a b | .checked16 a b | .lt8 a b
    | .pair a b | .eq8 a b | .eq16 a b | .both a b | .call a b | .letE a b | .all a b | .writeSegments a b => dependencies a ++ dependencies b
  | .boundedLoop a b c | .tryFold a b c | .window a b c | .ite a b c | .fold a b c => dependencies a ++ dependencies b ++ dependencies c
  | .fixedNot _ a | .wordCast _ _ a | .widen a | .low a | .ok _ a | .err _ a | .isOk a | .good a | .failure a | .first a | .len8 a | .len16 a | .len64 a
    | .fst a | .snd a | .wrap _ a | .unwrap a | .borrow a | .read a | .view a | .inl _ a
    | .inr _ a | .isLeft a | .left a | .right a | .some a | .isSome a | .content a | .neg a => dependencies a
  | .arg | .unit | .flag _ | .byte _ | .word _ | .wordLit _ _ | .signedLit _ _ | .none _ | .arrayNil _ => []

def shallowId (n : String) := "View_"++n

def renderShallow (d : Decl) : String :=
  let deps := (dependencies d.fn.code).eraseDups
  let imports := String.join (deps.map fun n => "import "++shallowId n++"\n")
  "import Layout\n"++imports++options++"namespace Shallow\n"++
    decl (ident d.fn.name) d.params (typeText d.fn.cod) d.text++"end Shallow\n"

private def casePattern : CoverPat → String
  | .any => "_" | .flag b => toString b
  | .pair a b => "⟨" ++ casePattern a ++ ", " ++ casePattern b ++ "⟩"
  | .left a => "(Sum.inl " ++ casePattern a ++ ")"
  | .right a => "(Sum.inr " ++ casePattern a ++ ")"
  | .none => "Option.none" | .some a => "(Option.some " ++ casePattern a ++ ")"
  | .good a => "(Except.ok " ++ casePattern a ++ ")"
  | .error a => "(Except.error " ++ casePattern a ++ ")"
  | .ordinal n => "⟨⟨⟨" ++ toString n ++ ", _⟩⟩⟩"
  | .pastEnd n => "⟨⟨⟨k + " ++ toString n ++ ", h⟩⟩⟩"

private def guardProof (g : Guard) : String := Id.run do
  if let .flag true := g.test then return "(fun _ => rfl)"
  let branches := g.cover.map fun (pat, arm) =>
    let result := match arm with
      | none => "by omega"
      | some i => "covered_by " ++ toString i ++ " _ _ rfl"
    "    | " ++ casePattern pat ++ " => " ++ result
  return "(fun value => match value with\n" ++ String.intercalate "\n" branches ++ ")"

private def totalProof (gs : List Guard) : String :=
  gs.foldr (fun g rest => "⟨" ++ guardProof g ++ ", " ++ rest ++ "⟩") "True.intro"

def renderFn (d : Decl) : Res String := do
  let f := d.fn; let n := ident f.name
  let deps := (dependencies f.code).eraseDups
  let imports := deps.map fun dep => "import "++moduleId dep++"\n"
  let mut buf := "import IsoRust.Certificate\nimport "++shallowId f.name++"\n"++String.join imports++"open IsoRust\n"++options
  buf := buf ++ "namespace Deep\ndef "++n++" : Code "++ty f.dom++" "++ty f.cod++" :=\n  "++quoted f.code++"\nend Deep\n"
  let input : Cell f.dom := ⟨f.dom,.arg,"input"⟩
  let unpacked ← unpackCells (d.params.map Prod.snd) input
  let view := appText ("Shallow."++n) (unpacked.map Cell.doc)
  let eqn := ident ("law_"++f.name)
  let laws := deps.map (fun k => ", Certified."++ident ("law_"++k))
  buf := buf ++ "namespace Certified\ntheorem "++eqn++" (input : ("++ty f.dom++").den) : eval Deep."++n++" input = "++view++" := by\n  "
  if deps.isEmpty then
    buf := buf ++ "rfl\n"
  else
    buf := buf ++ "simp only [Deep."++n++", eval"++String.join laws++"]\n  all_goals rfl\n"
  buf := buf ++ "def "++n++" : Entry where\n  fn := ⟨"++str f.name++", "++ty f.dom++", "++ty f.cod++", Deep."++n++"⟩\n  run := fun input => "++view++"\n  exhaustive := "++totalProof (guards f.code)++"\n  faithful := "++eqn++"\n#print axioms "++n++"\nend Certified\n"
  return buf

end Emit
end IsoRust
