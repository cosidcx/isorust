import Lean
import IsoRust.Packets

open Lean Meta

namespace IsoRust.ClaimManifest

/-- The original source inventory comes from the same parser used by the source seal. -/
private structure Context where
  program : Program
  localModules : NameSet
  sdkModules : NameSet
  snapshotHash : String

private structure Node where
  key : String
  core : Json
  text : String
  structural : Bool
  deriving Inhabited

private structure Graph where
  seen : NameSet := {}
  pending : List Name := []
  nodes : Std.TreeMap String Node := {}
  functions : Std.TreeSet String := {}
  constants : Std.TreeSet String := {}
  layouts : Std.TreeSet String := {}
  unresolved : Std.TreeSet String := {}
  unavailable : Std.TreeSet String := {}

private abbrev Work := IO.Ref Graph

private def tag (s : String) (xs : Array Json := #[]) : Json := .arr (#[.str s] ++ xs)

private def nameKey : Name → Json
  | .anonymous => .arr #[]
  | .str p s => .arr #[nameKey p, .str s]
  | .num p n => .arr #[nameKey p, toJson n]

private def levelKey (params : List Name) : Level → MetaM Json
  | .zero => pure (tag "zero")
  | .succ u => return tag "succ" #[← levelKey params u]
  | .max a b => return tag "max" #[← levelKey params a, ← levelKey params b]
  | .imax a b => return tag "imax" #[← levelKey params a, ← levelKey params b]
  | .param n => do
    let some i := params.idxOf? n | throwError "unbound universe {n} in claim"
    return tag "param" #[toJson i]
  | .mvar _ => throwError "unresolved universe in checked claim"

private def putNode (w : Work) (key : String) (core : Json) (text : String)
    (structural := false) : MetaM Unit := do
  if let some old := (← w.get).nodes.get? key then
    unless old.core == core do throwError "ambiguous claim dependency {key}"
  else
    w.modify fun g => {g with nodes := g.nodes.insert key ⟨key, core, text, structural⟩}

private def enqueue (w : Work) (n : Name) : MetaM Unit :=
  w.modify fun g => if g.seen.contains n then g else
    {g with seen := g.seen.insert n, pending := n :: g.pending}

private def layoutNames : Ty → List String
  | .named n t => n :: layoutNames t
  | .list t | .ref t | .vec t | .opt t | .array _ t => layoutNames t
  | .pair a b | .sum a b | .result a b => layoutNames a ++ layoutNames b
  | .unit | .flag | .byte | .word | .outBytes | .writeResult | .uint _ | .signed _ => []

private partial def layout (ctx : Context) (w : Work) (n : String) : MetaM Unit := do
  if (← w.get).layouts.contains n then return
  let some s := ctx.program.shapes.find? (·.name == n) | throwError "unknown source layout {n}"
  w.modify fun g => {g with layouts := g.layouts.insert n}
  let desc := Emit.shapeText s
  putNode w ("layout " ++ n) (.str desc) desc
  for t in s.fields.map Prod.snd ++ s.ctors.flatMap (·.2.values) do
    for nested in layoutNames t do layout ctx w nested

private def sourceItem (ctx : Context) (w : Work) (n : String) (isConst : Bool) : MetaM Unit := do
  let d? := if isConst then (ctx.program.constant? n).map Constant.decl
            else ctx.program.functions.find? (·.fn.name == n)
  let some d := d? | do
    w.modify fun g => {g with unresolved := g.unresolved.insert n}
    return
  let kind := if isConst then "constant" else "function"
  let signature := "(" ++ String.intercalate ", " (d.params.map (Emit.ty ·.2)) ++ ") → " ++ Emit.ty d.fn.cod
  putNode w (kind ++ " " ++ n) (.str signature) signature
  w.modify fun g => if isConst then {g with constants := g.constants.insert n}
    else {g with functions := g.functions.insert n}
  for s in layoutNames d.fn.dom ++ layoutNames d.fn.cod do layout ctx w s

private def owner (n : Name) : MetaM Name := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | throwError "missing module for checked declaration {n}"
  return env.header.moduleNames[idx]!

private def reference (ctx : Context) (w : Work) (n : Name) : MetaM Unit := do
  let m ← owner n
  if !ctx.localModules.contains m || ctx.sdkModules.contains m then return
  if let .str `Shallow key := n then
    if m == Name.mkSimple ("View_" ++ key) then
      sourceItem ctx w key (ctx.program.constant? key).isSome
      return
  if m == `Layout then
    for s in ctx.program.shapes do
      if (Name.str `Shallow s.name).isPrefixOf n || n == Name.str `Layouts s.name then
        layout ctx w s.name
        return
  if m == `LayoutCertificates then
    if let .str `SchemaAPI key := n then
      if ctx.program.shapes.any (·.name == key) then
        layout ctx w key
        return
  if m == `Tape && n == `Tape.bytes then
    -- A direct observation of the bytes is itself a snapshot-specific business commitment.
    putNode w "snapshot Tape.bytes" (.str ctx.snapshotHash) ctx.snapshotHash
    return
  enqueue w n

private def binding : BinderInfo → String
  | .default => "explicit" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instance"

/-- Resolve a direct chain of business aliases without reducing the certified function or tape. -/
private partial def aliasHead (ctx : Context) (e : Expr) : MetaM Name := do
  let some n := e.consumeMData.constName? | return .anonymous
  if n == `Tape.bytes then return n
  let m ← owner n
  unless ctx.localModules.contains m && !ctx.sdkModules.contains m do return n
  let .defnInfo d ← getConstInfo n | return n
  if d.value.consumeMData.isConst then aliasHead ctx d.value else return n

/-- Encode checked expressions with positional binders. Proof irrelevance applies to inhabitants
    of propositions, including proofs embedded in data, while predicates retain their bodies. -/
private partial def exprKey (ctx : Context) (w : Work) (us : List Name)
    (scope : Array FVarId) (e : Expr) : MetaM Json := do
  let go := exprKey ctx w us scope
  if ← isProof e then return tag "proof" #[← go (← inferType e)]
  if e.getAppNumArgs == 2 then
    let api ← aliasHead ctx e.getAppFn
    if [`IsoRust.sourceCall, `IsoRust.sourceConst, `IsoRust.sourceShape, `IsoRust.atIndex].contains api &&
        (← aliasHead ctx e.getAppArgs[0]!) == `Tape.bytes then
      let key := e.getAppArgs[1]!
      let reduced ← whnf key
      if api == `IsoRust.atIndex then
        if let some d := (← getNatValue? reduced).bind (ctx.program.definitions[·]?) then
          sourceItem ctx w d.fn.name (ctx.program.constant? d.fn.name).isSome
        else w.modify fun g => {g with unresolved := g.unresolved.insert "<unknown source index>"}
      else if let some n := getStringValue? reduced then
        if api == `IsoRust.sourceShape then
          if ctx.program.shapes.any (·.name == n) then layout ctx w n
          else w.modify fun g => {g with unresolved := g.unresolved.insert n}
        else sourceItem ctx w n (api == `IsoRust.sourceConst)
      else w.modify fun g => {g with unresolved := g.unresolved.insert "<dynamic source name>"}
      return tag api.toString #[← go key]
  match e with
  | .mdata _ b => go b
  | .const n ls =>
    reference ctx w n
    return tag "const" #[nameKey n, toJson (← ls.mapM (levelKey us))]
  | .sort u => return tag "sort" #[← levelKey us u]
  | .app f a => return tag "app" #[← go f, ← go a]
  | .fvar id =>
    let some i := scope.idxOf? id | throwError "free variable in claim"
    return tag "var" #[toJson (scope.size - i - 1)]
  | .bvar _ | .mvar _ => throwError "open checked claim"
  | .lit (.natVal n) => return tag "nat" #[toJson n]
  | .lit (.strVal s) => return tag "string" #[toJson s]
  | .proj n i b =>
    reference ctx w n
    return tag "proj" #[nameKey n, toJson i, ← go b]
  | .forallE n d b bi | .lam n d b bi =>
    let dom ← go d
    withLocalDecl n bi d fun x => do
      let body ← exprKey ctx w us (scope.push x.fvarId!) (b.instantiate1 x)
      return tag (if e.isForall then "forall" else "lambda") #[.str (binding bi), dom, body]
  | .letE n t v b _ =>
    let ty ← go t
    let val ← go v
    withLetDecl n t v fun x => do
      return tag "let" #[ty, val, ← exprKey ctx w us (scope.push x.fvarId!) (b.instantiate1 x)]

private def display (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 120

-- Stable names for the copy printed in the lock. The manifest keeps the author's names.
private def stableBinders (e : Expr) (depth : Nat := 0) : Expr :=
  let n := Name.mkSimple ("x" ++ toString depth)
  match e with
  | .mdata _ b => stableBinders b depth
  | .lam _ d b bi => .lam n (stableBinders d depth) (stableBinders b (depth+1)) bi
  | .forallE _ d b bi => .forallE n (stableBinders d depth) (stableBinders b (depth+1)) bi
  | .letE _ t v b flag => .letE n (stableBinders t depth) (stableBinders v depth)
      (stableBinders b (depth+1)) flag
  | .app f a => .app (stableBinders f depth) (stableBinders a depth)
  | .proj s i b => .proj s i (stableBinders b depth)
  | other => other

private def lockText (us : List Name) (e : Expr) : MetaM String :=
  display (stableBinders (e.instantiateLevelParams us
    (us.zipIdx.map fun (_, i) => .param (Name.mkSimple ("u" ++ toString i)))))

private def declaration (ctx : Context) (w : Work) (n : Name) : MetaM Unit := do
  let ci ← getConstInfo n
  let enc := exprKey ctx w ci.levelParams #[]
  let ty ← enc ci.type
  let mut view ← lockText ci.levelParams ci.type
  let value ← match ci with
    | .defnInfo d => pure (some ("def", d.value))
    | .opaqueInfo d => pure (some ("opaque", d.value))
    | _ => pure none
  let body ← match value with
    | some (kind, v) => do
      if !(← isProof v) then view := view ++ " := " ++ (← lockText ci.levelParams v)
      pure (tag kind #[← enc v])
    | none => match ci with
      | .thmInfo _ => pure (tag "theorem")
      | .inductInfo d => do
        (d.all ++ d.ctors).forM (enqueue w)
        pure (tag "inductive" #[toJson d.numParams, toJson d.numIndices, toJson d.numNested,
          toJson (d.all.map nameKey), toJson (d.ctors.map nameKey), toJson d.isRec, toJson d.isReflexive])
      | .ctorInfo d => do
        enqueue w d.induct
        pure (tag "constructor" #[nameKey d.induct, toJson d.cidx, toJson d.numParams, toJson d.numFields])
      | .recInfo d => do
        d.all.forM (enqueue w)
        let rules ← d.rules.mapM fun r => do
          enqueue w r.ctor
          return tag "rule" #[nameKey r.ctor, toJson r.nfields, ← enc r.rhs]
        pure (tag "recursor" #[toJson (d.all.map nameKey), toJson d.numParams, toJson d.numIndices,
          toJson d.numMotives, toJson d.numMinors, toJson d.k, toJson rules])
      | _ => do
        w.modify fun g => {g with unavailable := g.unavailable.insert n.toString}
        pure (tag "body unavailable")
  -- Classify by kernel and elaborator metadata. Match helpers can contain business logic.
  let env ← getEnv
  let structural := match ci with
    | .ctorInfo _ | .recInfo _ => true
    | _ => env.isProjectionFn n || isCasesOnRecursor env n
  putNode w ("declaration " ++ n.toString) (tag "decl" #[nameKey n,
    toJson ci.levelParams.length, ty, body]) view structural

private def graph (ctx : Context) (us : List Name) (scope : Array FVarId) (e : Expr) :
    MetaM Graph := do
  let w ← IO.mkRef ({} : Graph)
  let root ← exprKey ctx w us scope e
  putNode w "proposition" (tag "claim" #[toJson us.length, root]) (← lockText us e)
  repeat
    let n :: more := (← w.get).pending | break
    w.modify fun g => {g with pending := more}
    declaration ctx w n
  return ← w.get

private def interfaces (g : Graph) := Json.mkObj [
  ("functions", toJson g.functions.toList), ("constants", toJson g.constants.toList),
  ("layouts", toJson g.layouts.toList), ("unresolved", toJson g.unresolved.toList)]

private partial def findSyntax? (k : Name) (s : Syntax) : Option Syntax := Id.run do
  if s.getKind == k then return some s
  return s.getArgs.findSome? (findSyntax? k)

/-- Source excerpts are for display only. The checked telescope remains authoritative for
    synthesized, anonymous and macro-generated binders. Never search inside the proof body. -/
private structure SourceSignature where
  text : Option String := none
  binders : NameMap (List String) := {}
  arrows : List String := []

private partial def arrowSources (e : Syntax) : List String := Id.run do
  let t := Parser.Term.dropParens e
  if t.getKind != `Lean.Parser.Term.arrow then return []
  let some s := t[0].getSubstring? false false | return []
  return s.toString :: arrowSources t[2]

private def sourceBinders (n : Name) : MetaM SourceSignature := do
  unless (← owner n) == `DomainContract do return {}
  let some ranges ← findDeclarationRanges? n | return {}
  let src ← IO.FS.readFile "DomainContract.lean"
  let fm := FileMap.ofString src
  let r := ranges.range
  let snippet := (fm.ofPosition r.pos).extract src (fm.ofPosition r.endPos)
  let .ok cmd := Parser.runParserCategory (← getEnv) `command snippet | return {}
  let some sig := findSyntax? `Lean.Parser.Command.declSig cmd | return {}
  let mut result := {}
  for b in sig[0].getArgs do
    if let some raw := b.getSubstring? false false then
      for id in b[1].getArgs do
        if id.isIdent then
          result := result.insert id.getId ((result.find? id.getId).getD [] ++ [raw.toString])
  return ⟨(sig.getSubstring? false false).map (·.toString), result, arrowSources sig[1][1]⟩

private def saveClaim (ctx : Context) (n : Name) (dir : System.FilePath) : MetaM Unit := do
  let .thmInfo thm ← getConstInfo n | throwError "missing registered theorem {n}"
  let g ← graph ctx thm.levelParams #[] thm.type
  let literal ← sourceBinders n
  let mut human := s!"theorem {n} : {← display thm.type}\n"
  let (binders, lines) ← forallTelescopeReducing thm.type fun xs _ => do
    let mut bs := #[]
    let mut lines := ""
    let mut scope := #[]
    let mut arrows := literal.arrows
    let mut named := literal.binders
    for x in xs do
      let d ← getFVarLocalDecl x
      let prop ← isProp d.type
      let rel ← graph ctx thm.levelParams scope d.type
      let kind := if !prop then "variable" else if !rel.unresolved.isEmpty || !rel.unavailable.isEmpty then "caller: unresolved"
        else if rel.functions.isEmpty && rel.constants.isEmpty then "caller: input relation"
        else "caller: references source behavior"
      let text ← display d.type
      let mut source := none
      if let some (s :: rest) := named.find? d.userName then
        source := some s
        named := named.insert d.userName rest
      else if d.userName == addMacroScope `_internal `a reservedMacroScope then
        if let a :: rest := arrows then
          source := some a
          arrows := rest
      bs := bs.push <| Json.mkObj [("name", toJson d.userName.toString), ("type", toJson text),
        ("source", toJson source), ("binding", toJson (binding d.binderInfo)),
        ("kind", toJson kind), ("interfaces", interfaces rel)]
      lines := lines ++ s!"  {kind}  " ++ source.getD s!"{d.userName} : {text}" ++ "\n"
      scope := scope.push x.fvarId!
    return (bs, lines)
  if let some sig := literal.text then human := human ++ s!"  source signature  {sig}\n"
  human := human ++ lines
  let nodes := g.nodes.toList.map Prod.snd
  let mut rows := ""
  for node in nodes do
    rows := rows ++ (toJson node.key).compress ++ "\t" ++ node.core.compress ++ "\t" ++
      toString node.text.utf8ByteSize ++ "\n" ++ node.text ++ "\n"
    if node.key != "proposition" && !node.structural then human := human ++ s!"  {node.key}  {node.text}\n"
  let generated := nodes.filterMap fun node =>
    if node.structural then some (node.key.drop 12).toString else none
  if !generated.isEmpty then
    human := human ++ s!"  structural declarations ({generated.length}, full definitions in claims.json)  {String.intercalate ", " generated}\n"
  for key in g.unresolved.toList do
    rows := rows ++ (toJson ("unresolved source " ++ key)).compress ++ "\t" ++
      (toJson key).compress ++ "\t" ++ toString key.utf8ByteSize ++ "\n" ++ key ++ "\n"
  for key in g.unavailable.toList do
    rows := rows ++ (toJson ("unavailable declaration " ++ key)).compress ++ "\t" ++
      (toJson key).compress ++ "\t" ++ toString key.utf8ByteSize ++ "\n" ++ key ++ "\n"
  let axes := ((← collectAxioms n).map Name.toString).qsort (· < ·)
  if g.functions.isEmpty then human := human ++ "  review: no source function in the proposition\n"
  if !g.unresolved.isEmpty then human := human ++ s!"  unresolved source names: {g.unresolved.toList}\n"
  if !g.unavailable.isEmpty then human := human ++ s!"  unavailable business declarations: {g.unavailable.toList}\n"
  human := human ++ s!"  axioms: {axes.toList}\n"
  let record := Json.mkObj [("name", toJson n.toString), ("proposition", toJson (← display thm.type)),
    ("source_signature", toJson literal.text), ("binders", toJson binders),
    ("interfaces", interfaces g), ("axioms", toJson axes),
    ("no_source_function", toJson g.functions.isEmpty), ("unavailable_definitions", toJson g.unavailable.toList),
    ("definitions", toJson (nodes.filterMap fun node => if node.key.startsWith "declaration " then
      some (Json.mkObj [("name", toJson (node.key.drop 12).toString), ("text", toJson node.text)]) else none))]
  IO.FS.writeFile (dir / s!"{n}.rows") rows
  IO.FS.writeFile (dir / s!"{n}.txt") human
  IO.FS.writeFile (dir / s!"{n}.json") record.pretty

def review : Elab.Command.CommandElabM Unit := Elab.Command.liftTermElabM do
  let dir : System.FilePath := "claim-review"
  let list := fun (file : String) => do
    return ((← IO.FS.readFile (dir / file)).splitOn "\n").filter (!·.isEmpty)
  let localNames ← list "local-modules"
  let sdk ← list "sdk-modules"
  let bytes ← IO.FS.readBinFile "input.rs"
  let .ok p := checkedFile bytes.data.toList | throwError "invalid claim source inventory"
  let ctx : Context := ⟨p, NameSet.ofList (localNames.map String.toName),
    NameSet.ofList (sdk.map String.toName), ← IO.FS.readFile (dir / "snapshot")⟩
  let env ← getEnv
  IO.FS.writeFile (dir / "imported") (String.intercalate "\n"
    (localNames.filter fun m => (env.getModuleIdx? m.toName).isSome))
  withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.proofs false
    |>.set `pp.proofs.threshold (0 : Nat) |>.set `pp.maxSteps (1000000 : Nat)
    |>.set `pp.deepTerms.threshold (1000000 : Nat)) do
    for claim in ← list "names" do saveClaim ctx claim.toName dir

end IsoRust.ClaimManifest
