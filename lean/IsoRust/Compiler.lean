import IsoRust.Ops
import IsoRust.Coverage

namespace IsoRust
abbrev Locals (g : Ty) := List (String × Cell g)

private def fresh (p : Program) (ctx : Locals g) (n : String) : Res Unit :=
  require (validName n && !(ctx.any (·.1 == n)) && (p.constant? n).isNone && !(p.shapes.any (·.name == n)) &&
    !(p.functions.any (·.fn.name == n)) && (WordWidth.ofRust? n).isNone && (FixedWidth.signedOfRust? n).isNone &&
    !(["true","false","None","Some","Ok","Err","Option","Result","Vec","Self","bool","u8","u16"].contains n))
    ("invalid or shadowed name " ++ n)

def shapeAt (p : Program) (n : String) : Res Shape :=
  match p.shapes.find? (·.name == n) with | some s => .ok s | none => reject ("unknown type " ++ n)

def recordField (p : Program) (x : Cell g) (f : String) : Res (Cell g) := do
  match x.ty with
  | .named n _ =>
    let s ← shapeAt p n
    require (!s.isEnum) "enum has no record fields"
    let vals ← unpackCells (s.fields.map Prod.snd) (← unname s x)
    let some (_,v) := ((s.fields.map Prod.fst).zip vals).find? (·.1 == f) | reject ("unknown field "++f)
    return shown v (appText (ident n ++ "." ++ ident ("get_"++f)) [x.doc])
  | .pair a b =>
    let v ← expect (.pair a b) x
    if f=="0" then return ⟨a,.fst v,"("++x.doc++").1"⟩
    if f=="1" then return ⟨b,.snd v,"("++x.doc++").2"⟩
    reject "pair index"
  | _ => reject "field selection requires an explicit record value"

private def pathPartsGo (rev : List Char) : List Char → List String
  | [] => [String.ofList rev.reverse]
  | ':' :: ':' :: rest => String.ofList rev.reverse :: pathPartsGo [] rest
  | c :: cs => pathPartsGo (c::rev) cs

private def pathParts (n : String) := pathPartsGo [] n.toList

private def sig (p : Program) (n : String) (hint : Option Ty) : Res (VariantFields Ty × Ty) := do
  match pathParts n with
  | ["Option",k] =>
    let some (.opt a) := hint | reject "Option needs a concrete type"
    if k=="Some" then return (.tuple [a],.opt a)
    if k=="None" then return (.unit,.opt a)
    reject "Option variant"
  | ["Result",k] =>
    let some (.result a b) := hint | reject "Result needs both type arguments"
    if k=="Ok" then return (.tuple [a],.result a b)
    if k=="Err" then return (.tuple [b],.result a b)
    reject "Result variant"
  | [ty,k] =>
    let s ← shapeAt p ty
    let some (_,args) := s.ctors.find? (·.1 == k) | reject ("unknown variant " ++ n)
    return (args,s.ty)
  | [ty] =>
    let s ← shapeAt p ty; require (!s.isEnum) "expected struct"
    return (s.structFields,s.ty)
  | _ => reject ("unknown constructor "++n)

private def construct (p : Program) (n : String) (ty : Ty) (args : List (Cell g)) : Res (Cell g) := do
  match pathParts n, ty, args with
  | ["Option","None"],.opt a,[] => return ⟨.opt a,.none a,"Option.none"⟩
  | ["Option","Some"],.opt a,[v] => return ⟨.opt a,.some (← expect a v),appText "Option.some" [v.doc]⟩
  | ["Result","Ok"],.result a b,[v] => return ⟨.result a b,.ok b (← expect a v),appText "Except.ok" [v.doc]⟩
  | ["Result","Err"],.result a b,[v] => return ⟨.result a b,.err a (← expect b v),appText "Except.error" [v.doc]⟩
  | [owner,k],_,_ =>
    let s ← shapeAt p owner
    let v ← nameCell s (← inject s.ctors k (packCell args))
    return shown v (appText (ident owner ++ "." ++ ident k) (args.map Cell.doc))
  | [owner],_,_ =>
    let s ← shapeAt p owner
    return shown (← nameCell s (packCell args)) (appText (ident owner ++ ".mk") (args.map Cell.doc))
  | _,_,_ => reject "constructor shape"

private def openCtor (p : Program) (x : Cell g) (n : String) (fields : VariantFields Raw) :
    Res (Cell g × List (Cell g × Raw)) := do
  let (decl,ty) ← sig p n (some x.ty)
  require (ty==x.ty) "pattern type mismatch"
  let pats ← decl.arguments fields
  let bind := fun (test : Cell g) (vs : List (Cell g)) => (test, vs.zip pats)
  match pathParts n, ty with
  | ["Option",k],.opt a =>
    let v ← expect (.opt a) x
    let yes : Cell g := ⟨.flag,.isSome v,"("++x.doc++").isSome"⟩
    if k=="Some" then return bind yes [⟨a,.content v,appText ("("++x.doc++").getD") [zeroText a]⟩]
    return bind ⟨.flag,.neg (← expect .flag yes),"(!"++yes.doc++")"⟩ []
  | ["Result",k],.result a b =>
    let v ← expect (.result a b) x
    let yes : Cell g := ⟨.flag,.isOk v,appText "IsoRust.isGood" [x.doc]⟩
    if k=="Ok" then return bind yes [⟨a,.good v,appText "IsoRust.takeGood" [x.doc,zeroText a]⟩]
    return bind ⟨.flag,.neg (← expect .flag yes),"(!"++yes.doc++")"⟩
            [⟨b,.failure v,appText "IsoRust.takeFailure" [x.doc,zeroText b]⟩]
  | [owner,k],_ =>
    let s ← shapeAt p owner
    let (guard,payload) ← narrow s.ctors k (← unname s x)
    let head := ident owner ++ "."
    let guard := shown guard (appText (head++ident ("is_"++k)) [x.doc])
    let payload := shown payload (appText (head++ident ("payload_"++k)) [x.doc])
    return bind guard (← unpackCells decl.values payload)
  | [owner],_ =>
    let s ← shapeAt p owner
    if let .record fs := decl then
      return bind (truth true) (← fs.mapM fun (field,_) => recordField p x field)
    return bind (truth true) (← unpackCells decl.values (← unname s x))
  | _,_ => reject "unknown constructor pattern"

private def literal (n : String) (hint : Option Ty := none) : Option Scalar := do
  if n=="true" then return .flag true
  if n=="false" then return .flag false
  let negative := n.toList.head? == some '-'
  let raw := if negative then n.toList.drop 1 else n.toList
  let (ds,suffix) := raw.span (fun c => '0' ≤ c && c ≤ '9')
  guard (!ds.isEmpty)
  let ty ← if suffix.isEmpty then hint else
    (match String.ofList suffix with
    | "u8" => some Ty.byte | "u16" => some Ty.word
    | name => match WordWidth.ofRust? name with
      | some w => some (Ty.uint w)
      | none => (FixedWidth.signedOfRust? name).map Ty.signed)
  let v := ds.foldl (fun acc c => 10*acc + (c.toNat-48)) 0
  match ty with
  | .byte => guard (!negative && v < 256); return .byte v.toUInt8
  | .word => guard (!negative && v < 65536); return .word v.toUInt16
  | .uint w => guard (!negative && v < 2^w.bits); return .uint w (BitVec.ofNat w.bits v)
  | .signed w =>
    let limit := 2^(w.bits-1)
    guard (if negative then v ≤ limit else v < limit)
    return .signed w (BitVec.ofInt w.bits (if negative then -(Int.ofNat v) else Int.ofNat v))
  | _ => none

private def eqCell (x lit : Cell g) : Res (Cell g) := do
  let text := "("++x.doc++" == "++lit.doc++")"
  match lit.ty with
  | .byte => return ⟨.flag,.eq8 (← expect .byte x) (← expect .byte lit),text⟩
  | .word => return ⟨.flag,.eq16 (← expect .word x) (← expect .word lit),text⟩
  | .uint w => wordBinary .equal w x lit
  | .signed w => fixedBinary .eq w x lit
  | .flag =>
    let v ← expect .flag x
    match (← expect .flag lit) with
    | .flag true => return x | .flag false => return ⟨.flag,.neg v,"(!"++x.doc++")"⟩
    | test => return ⟨.flag,.ite test v (.neg v),"(if "++lit.doc++" then "++x.doc++" else !"++x.doc++")"⟩
  | _ => reject "literal pattern"

def pattern (p : Program) : Nat → Locals g → Cell g → Raw → Res (Cell g × Locals g)
  | 0,_,_,_ => reject "pattern depth"
  | n+1,ctx,x,pat => do
    let mut guard := truth true
    let mut parts : List (Cell g × Raw) := []
    match pat with
    | .ident "_" => return (guard,[])
    | .byte b => return (← eqCell x ⟨.byte,.byte b,"("++toString b.toNat++" : UInt8)"⟩,[])
    | .ident k =>
      if let some lit := literal k then return (← eqCell x lit.cell,[])
      if let some c := p.constant? k then return (← eqCell x c.ref,[])
      if !k.toList.contains ':' then
        fresh p ctx k
        return (guard,[(k,x)])
      let (test,_) ← openCtor p x k .unit; return (test,[])
    | .tuple ps =>
      let .pair a b := x.ty | reject "pair pattern requires a pair, without coercion"
      require (ps.length==2) "pair arity"
      parts := (← unpackCells [a,b] x).zip ps
    | .record k fs =>
      let (test,ps) ← openCtor p x k (.record fs)
      guard := test; parts := ps
    | .call k ps =>
      let (test,children) ← openCtor p x k (.tuple ps)
      guard := test; parts := children
    | _ => reject "unsupported Rust pattern"
    let mut bound := []
    for (v,sub) in parts do
      let (test,more) ← pattern p n (bound++ctx) v sub
      guard ← conjunct guard test
      bound := bound++more
    return (guard,bound)

def findFn (p : Program) (n : String) : Res Decl :=
  match p.functions.find? (·.fn.name == n) with
  | some f => pure f | none => reject ("unknown or forward function " ++ n)

private def checkHint (hint : Option Ty) (v : Cell g) : Res (Cell g) := do
  if let some t := hint then require (v.ty == t) "implicit conversion rejected"
  return v

def elaborate (p : Program) : Nat → Locals g → Option Ty → Raw → Res (Cell g)
  | 0, _, _, _ => reject "expression depth"
  | n+1, ctx, hint, e => do
    let sub := elaborate p n ctx
    let ctor : String → VariantFields Raw → Res (Cell g) := fun k fields => do
      let (decl,ty) ← sig p k hint
      let args ← decl.arguments fields
      let vals ← (decl.values.zip args).mapM fun (t,v) => sub (some t) v
      construct p k ty vals
    let out : Cell g ← do
      match e with
      | .byte b => return ⟨.byte,.byte b,"("++toString b.toNat++" : UInt8)"⟩
      | .ident k =>
        if let some lit := literal k hint then return lit.cell
        if let some (_,v) := ctx.find? (·.1 == k) then return v
        if let some c := p.constant? k then return c.ref
        return ← ctor k .unit
      | .array xs =>
        let hintElem := match hint with | some (.array _ t) => some t | _ => none
        let vals ← xs.mapM (sub hintElem)
        let some elem := hintElem.orElse (fun _ => vals.head?.map Cell.ty) | reject "empty array needs a type"
        let mut acc : Cell g := ⟨.array 0 elem,.arrayNil elem,"#v[]"⟩
        for v in vals do
          let .array count _ := acc.ty | reject "array construction"
          let prev ← expect (.array count elem) acc
          acc := ⟨.array (count+1) elem,.arrayPush prev (← expect elem v),""⟩
        return shown acc ("#v["++String.intercalate ", " (vals.map Cell.doc)++"]")
      | .tuple xs =>
        require (xs.isEmpty || xs.length==2) "only unit and pairs are source tuples"
        return packCell (← xs.mapM (sub none))
      | .field x k => return ← recordField p (← sub none x) k
      | .wordBinary name lhs rhs =>
        let equality := name == "==" || name == "!="
        let x ← match sub none lhs, lhs with
          | .error msg, .array elems => do
            -- An empty left literal has no element whose integer type rustc can infer.
            if !equality || elems.isEmpty then reject msg else
              let other ← sub none rhs
              sub (some other.ty) lhs
          | result, _ => result
        if let .array len elem := x.ty then
          require equality "fixed arrays support only == and !="
          let some w := elem.fixed? | reject "array comparison requires built-in integer elements"
          return ← arrayComparison name w len x (← sub (some x.ty) rhs)
        if let .uint w := x.ty then
          if let some op := WordOp.ofRust? name then
            return ← wordBinary op w x (← sub (some (op.rhs w)) rhs)
        let some op := FixedOp.ofRust? name | reject ("unsupported integer operation " ++ name)
        let some w := x.ty.fixed? | reject "operation requires a fixed-width integer"
        return ← fixedBinary op w x (← sub (some (op.rhs w)) rhs)
      | .complement x =>
        let v ← sub hint x
        if v.ty == .flag then
          return ⟨.flag,.neg (← expect .flag v), "(!" ++ v.doc ++ ")"⟩
        let some w := v.ty.fixed? | reject "complement requires a fixed-width integer or bool"
        return ⟨w.ty,.fixedNot w (← expect w.ty v),appText "IsoRust.FixedWidth.complement" [reprStr w, v.doc]⟩
      | .cast value target =>
        let x ← sub none value
        let .uint src := x.ty | reject "word cast requires u32 or u64"
        let some dst := WordWidth.ofRust? target | reject "word cast target requires u32 or u64"
        return ⟨.uint dst, .wordCast src dst (← expect (.uint src) x),
          appText "IsoRust.WordWidth.cast" [reprStr src, reprStr dst, x.doc]⟩
      | .borrow x =>
        let v ← sub none x; return ⟨.ref v.ty,.borrow v.code,v.doc⟩
      | .deref x =>
        let v ← sub none x
        let .ref a := v.ty | reject "only built-in shared dereference"
        return ⟨a,.read (← expect (.ref a) v),v.doc⟩
      | .local k ty val body =>
        fresh p ctx k
        let a ← typeOf p n ty; let v ← sub (some a) val
        let liftLocal := fun (entry : String × Cell g) =>
          (entry.1, (⟨entry.2.ty,.call entry.2.code (.fst .arg),entry.2.doc⟩ : Cell (.pair g a)))
        let binding : Cell (.pair g a) := ⟨a,.snd .arg,ident k⟩
        let b ← elaborate p n ((k,binding)::ctx.map liftLocal) hint body
        return ⟨b.ty,.letE (← expect a v) b.code,"(let "++ident k++" := "++v.doc++"; "++b.doc++")"⟩
      | .cond c y no =>
        let test ← sub (some .flag) c; let yes ← sub hint y; let other ← sub (some yes.ty) no
        return ⟨yes.ty,.ite (← expect .flag test) yes.code (← expect yes.ty other),
          "(if "++test.doc++" then "++yes.doc++" else "++other.doc++")"⟩
      | .record k fields => ctor k (.record fields)
      | .cases v arms =>
        let scrut ← sub none v
        let some cover := Coverage.cover p n scrut.ty (arms.map Prod.fst)
          | reject "non-exhaustive or unsupported pattern coverage"
        let mut found := hint
        let mut branches := []

        for (pat,body) in arms do
          let (guard,bindings) ← pattern p n [] (⟨scrut.ty,.arg,scrut.doc⟩ : Cell scrut.ty) pat
          let mut locals : Locals g := []
          for (key,binding) in bindings do
            fresh p (locals++ctx) key
            locals := (key, (⟨binding.ty,.call binding.code scrut.code,binding.doc⟩ : Cell g))::locals
          let bodyCtx := (locals.map fun (k,c) => (k,shown c (ident k))) ++ ctx
          let b ← elaborate p n bodyCtx found body
          found := some b.ty
          let text := locals.foldr (fun (k,c) rest => "(let "++ident k++" := "++c.doc++"; "++rest++")") b.doc
          branches := (guard,shown b text)::branches
        let some t := found | reject "empty match"
        let (lastGuard,last)::earlier := branches | reject "empty match"
        -- Coverage and ordered matching make the final branch unconditional on remaining inputs.
        -- Its bindings are projected from the scrutinized value like the other branches.
        let mut text := last.doc
        let mut ordered := []
        for (guard,b) in earlier do
          ordered := ((← expect .flag guard),(← expect t b))::ordered
          text := "if "++guard.doc++" then "++b.doc++" else\n"++text
        let code := orderedCode scrut.code ordered (← expect .flag lastGuard,← expect t last) cover
        return ⟨t,code,"(\n"++text++"\n)"⟩
      | .call k args =>
        require (p.constant? k).isNone ("constant is not callable: " ++ k)
        if let some ps := primInputs k then
          require (args.length==ps.length) "primitive arity"
          return ← primCell k (← (ps.zip args).mapM (fun (t,v) => sub (some t) v))
        if k=="::iso_primitives::view" then
          let [x] := args | reject "view arity"
          let v ← sub none x
          let .ref (.vec a) := v.ty | reject "view needs &Vec"
          return ⟨.ref (.list a),.view (← expect (.ref (.vec a)) v),v.doc⟩
        if k=="::iso_primitives::bounded_loop" then
          let [limit, initial, .ident cb] := args | reject "bounded_loop needs a limit, state and named step"
          let f ← findFn p cb
          let [(_,state)] := f.params | reject "bounded_loop step takes one state"
          let .result _ exitTy := f.fn.cod | reject "bounded_loop step must return Result"
          let some step := f.fn.atTypes state (.result state exitTy) | reject "bounded_loop step must preserve state type"
          let bound ← sub (some .word) limit
          let init ← sub (some state) initial
          return ⟨.result state exitTy, .boundedLoop (← expect .word bound) (← expect state init) (.invoke cb step .arg),
            appText "IsoRust.boundedLoop" ["("++bound.doc++").toNat", init.doc, ident cb]⟩
        if k=="::iso_primitives::fold_slice" || k=="::iso_primitives::try_fold_slice" || k=="::iso_primitives::all_slice" then
          let x::rest := args | reject "missing slice"
          let xs ← sub none x
          let .ref (.list a) := xs.ty | reject "fold needs an explicit shared slice"
          let slice := Code.read (← expect (.ref (.list a)) xs)
          if k != "::iso_primitives::all_slice" then
            let [s,.ident cb] := rest | reject "fold arity and named callback"
            let init ← sub none s; let f ← findFn p cb
            require (f.params.map Prod.snd == [init.ty,.ref a]) "fold callback inputs"
            if k=="::iso_primitives::try_fold_slice" then
              let .result state err := f.fn.cod | reject "try_fold callback returns Result"
              require (state==init.ty) "try_fold state"
              let some func := f.fn.atTypes (.pair init.ty (.ref a)) (.result init.ty err) | reject "try_fold callback"
              let adapt := Code.invoke cb func (Code.pair (.fst .arg) (.borrow (.snd .arg)))
              return ⟨.result init.ty err,.tryFold slice init.code adapt,
                appText "IsoRust.tryFold" [xs.doc,init.doc,ident cb]⟩
            let some func := f.fn.atTypes (.pair init.ty (.ref a)) init.ty | reject "fold callback"
            let adapt := Code.invoke cb func (Code.pair (.fst .arg) (.borrow (.snd .arg)))
            return ⟨init.ty,.fold slice init.code adapt,
              "(("++xs.doc++").foldl "++ident cb++" "++init.doc++")"⟩
          let [.ident cb] := rest | reject "all arity and named callback"
          let f ← findFn p cb
          let some func := f.fn.atTypes (.ref a) .flag | reject "all callback"
          return ⟨.flag,.all slice (.invoke cb func (.borrow .arg)),"(("++xs.doc++").all "++ident cb++")"⟩
        if let some f := p.functions.find? (·.fn.name == k) then
          require (f.fn.cod != .writeResult) "a write entry cannot be called as a pure expression"
          require (args.length==f.params.length) "function arity"
          let vals ← (f.params.zip args).mapM (fun ((_,t),v) => sub (some t) v)
          return ⟨f.fn.cod,.invoke k f.fn.code (← expect f.fn.dom (packCell vals)),appText (ident k) (vals.map Cell.doc)⟩
        return ← ctor k (.tuple args)
    checkHint hint out

private def entrySignature (p : Program) (depth : Nat) (args : List (String × ST)) (ret : ST) :
    Res (List (String × Ty) × Ty) := do
  let params := fun (xs : List (String × ST)) => xs.mapM fun (k,t) => do return (k,← typeOf p depth t)
  match args, ret with
  | (dst,.outBytes)::ins, .writeStatus => return ((dst,.outBytes)::(← params ins), .writeResult)
  | _, _ => return (← params args, ← typeOf p depth ret)

/-- The destination occurs exactly once as the first operand of the outermost write.
    Elaborate the segment producer in the ordinary language, with only its read-only inputs. -/
private def entryBody (p : Program) (depth : Nat) (ctx : Locals g) (cod : Ty) (body : Raw) :
    Res (Cell g) := do
  if cod != .writeResult then return ← elaborate p depth ctx (some cod) body
  let .call "::iso_primitives::write_segments" [.ident key, plan] := body
    | reject "expected a single terminal write_segments(destination, segments)"
  let some (name,dst) := ctx.find? (·.2.ty == .outBytes) | reject "missing output buffer"
  require (name == key) "expected the entry's output buffer"
  let segs ← elaborate p depth (ctx.filter (·.1 != name)) none plan
  let .opt (.pair (.array n .byte) (.ref (.list .byte))) := segs.ty
    | reject "expected an optional fixed byte header and borrowed byte body"
  let parts ← expect (.opt (.pair (.array n .byte) (.ref (.list .byte)))) segs
  return ⟨.writeResult, .writeSegments (← expect .outBytes dst) parts,
    appText "IsoRust.writeSegments" [dst.doc, segs.doc]⟩

def addItem (depth : Nat) (p : Program) (it : Item) : Res Program := do
  let id := match it with | .constD n .. | .fnD n .. | .structD n .. | .enumD n .. => n
  fresh p ([] : Locals .unit) id
  match it with
  | .constD n ty value =>
    -- Rust items are in scope even before their declaration, including in binding patterns.
    require p.functions.isEmpty "constants must precede all functions"
    let t ← typeOf p depth ty
    let scalar ← match value with
      | .byte b => pure (Scalar.byte b)
      | .ident k => (literal k (some t)).elim (reject "expected an in-range scalar literal") pure
      | _ => reject "expected a scalar literal"
    require ((scalar.cell (g := .unit)).ty == t) "constant type mismatch"
    return {p with constants := p.constants ++ [⟨n,scalar⟩]}
  | .fnD n args ret body =>
    let (ps,cod) ← entrySignature p depth args ret
    let dom := packTy (ps.map Prod.snd)
    let vals ← unpackCells (ps.map Prod.snd) (⟨dom,Code.arg,"input"⟩ : Cell dom)
    let mut ctx := []
    for ((k,_),v) in ps.zip vals do
      fresh p ctx k; ctx := (k,shown v (ident k))::ctx
    let v ← entryBody p depth ctx cod body
    return {p with functions := p.functions ++ [⟨⟨n,dom,cod,← expect cod v⟩,ps,v.doc⟩]}
  | _ => return {p with shapes := p.shapes ++ [← makeShape p depth it]}

def checkItems (depth : Nat) (items : List Item) : Res Program := items.foldlM (addItem depth) {}
def checkSource (source : String) : Res Program := do checkItems (source.toList.length+2) (← parse source)

def runAs (p : Program) (n : String) (a b : Ty) (input : a.den) : Option b.den := do
  let decl ← (findFn p n).toOption
  let code ← decl.fn.atTypes a b
  return eval code input

def evalSource (source n : String) (a b : Ty) (x : a.den) : Option b.den := do
  let p ← (checkSource source).toOption
  runAs p n a b x

end IsoRust
