import IsoRust.Core
import IsoRust.Syntax

namespace IsoRust

abbrev Res := Except String
def reject {a} (msg : String) : Res a := .error msg
def require (ok : Bool) (msg : String) : Res Unit := if ok then .ok () else .error msg

def ident (s : String) := "«" ++ s ++ "»"
def validName (s : String) : Bool := match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && s != "_" && cs.all (fun k => k.isAlphanum || k == '_')
  | _ => false

def packTy : List Ty → Ty
  | [] => .unit | [t] => t | t::u::ts => .pair t (packTy (u::ts))

/-- Match field names once, for expressions, pattern bindings and coverage columns.
    Equal length and one occurrence of every declared name rule out extras and duplicates. -/
def VariantFields.arguments (decl : VariantFields Ty) (use : VariantFields Raw) : Res (List Raw) := do
  match decl, use with
  | .unit, .unit => return []
  | .tuple ts, .tuple xs =>
    require (ts.length == xs.length) "constructor arity"
    return xs
  | .record fields, .record xs =>
    require (fields.length == xs.length) "incorrect record fields"
    fields.mapM fun (name,_) => do
      let some (_,v) := xs.find? (·.1 == name) | reject ("missing record field " ++ name)
      return v
  | _, _ => reject "incorrect constructor form"

def sumTy : List (String × VariantFields Ty) → Ty
  | [] => .unit | [(_,fs)] => packTy fs.values
  | (_,fs)::c::cs => .sum (packTy fs.values) (sumTy (c::cs))

structure Shape where
  name : String
  isEnum : Bool
  tupleStruct : Bool
  fields : List (String × Ty)
  ctors : List (String × VariantFields Ty)
  deriving Repr, Inhabited

def Shape.layout (s : Shape) : Ty :=
  if s.isEnum then sumTy s.ctors else packTy (s.fields.map Prod.snd)
def Shape.ty (s : Shape) := Ty.named s.name s.layout
def Shape.structFields (s : Shape) : VariantFields Ty :=
  if s.tupleStruct then .tuple (s.fields.map Prod.snd) else .record s.fields

def WordWidth.ofRust? : String → Option WordWidth
  | "u32" => some .w32 | "u64" => some .w64 | _ => none

def FixedWidth.signedOfRust? : String → Option FixedWidth
  | "i8" => some .i8 | "i16" => some .i16 | "i32" => some .i32 | "i64" => some .i64
  | _ => none

structure Decl where
  fn : Function
  params : List (String × Ty)
  text : String

inductive Scalar where
  | flag (v : Bool) | byte (v : UInt8) | word (v : UInt16)
  | uint (w : WordWidth) (v : BitVec w.bits)
  | signed (w : FixedWidth) (v : BitVec w.bits)
  deriving Repr

def Scalar.cell : Scalar → Cell g
  | .flag v => ⟨.flag,.flag v,toString v⟩
  | .byte v => ⟨.byte,.byte v,"("++toString v.toNat++" : UInt8)"⟩
  | .word v => ⟨.word,.word v,"("++toString v.toNat++" : UInt16)"⟩
  | .uint w v => ⟨.uint w,.wordLit w v,"("++toString v.toNat++" : UInt"++toString w.bits++")"⟩
  | .signed w v => ⟨.signed w,.signedLit w v,
    "(IsoRust.FixedWidth.ofBits " ++ reprStr w ++ " " ++ toString v.toNat ++ ")"⟩

def Scalar.patternKey : Scalar → String
  | .flag v => toString v
  | .byte v => toString v.toNat ++ "u8"
  | .word v => toString v.toNat ++ "u16"
  | .uint w v => toString v.toNat ++ "u" ++ toString w.bits
  | .signed w v => toString v.toInt ++ "i" ++ toString w.bits

structure Constant where
  name : String
  value : Scalar
  deriving Repr

-- Use the existing closed-code certificate and dependency edge for a scalar value.
def Constant.decl (c : Constant) : Decl :=
  let v : Cell .unit := c.value.cell
  ⟨⟨c.name,.unit,v.ty,v.code⟩,[],v.doc⟩

def Constant.ref (c : Constant) : Cell g :=
  let v : Cell .unit := c.value.cell
  ⟨v.ty,.invoke c.name v.code .unit,ident c.name⟩

structure Program where
  shapes : List Shape := []
  functions : List Decl := []
  constants : List Constant := []

def Program.constant? (p : Program) (n : String) := p.constants.find? (·.name == n)

def Program.definitions (p : Program) := p.constants.map Constant.decl ++ p.functions

def typeOf (p : Program) : Nat → ST → Res Ty
  | 0, _ => reject "type nesting"
  | _+1, .atom n => match n with
    | "bool" => pure .flag | "u8" => pure .byte | "u16" => pure .word
    | _ => do
      if let some w := WordWidth.ofRust? n then return .uint w
      if let some w := FixedWidth.signedOfRust? n then return .signed w
      let some s := p.shapes.find? (·.name == n) | reject ("unknown type " ++ n)
      return s.ty
  | f+1, .array n x => return .array n (← typeOf p f x)
  | f+1, .slice x => return .list (← typeOf p f x)
  | f+1, .borrow x => return .ref (← typeOf p f x)
  | f+1, .tuple args => do
    require (args.isEmpty || args.length == 2) "only unit and pairs are source tuples"
    return packTy (← args.mapM (typeOf p f))
  | f+1, .app "Vec" [a] => return .vec (← typeOf p f a)
  | f+1, .app "Option" [a] => return .opt (← typeOf p f a)
  | f+1, .app "Result" [a,b] => return .result (← typeOf p f a) (← typeOf p f b)
  | _+1, .outBytes | _+1, .writeStatus => reject "output types require a terminal write entry"
  | _+1, _ => reject "unsupported generic type"

def typeText : Ty → String
  | .unit => "Unit" | .flag => "Bool" | .byte => "UInt8" | .word => "UInt16"
  | .outBytes => "(List UInt8)" | .writeResult => "IsoRust.WriteResult"
  | .uint .w32 => "UInt32" | .uint .w64 => "UInt64"
  | .signed w => "(IsoRust.FixedWidth.den " ++ reprStr w ++ ")"
  | .list a | .vec a => "(List " ++ typeText a ++ ")"
  | .array n a => "(Vector "++typeText a++" "++toString n++")"
  | .ref a => typeText a
  | .pair a b => "(" ++ typeText a ++ " × " ++ typeText b ++ ")"
  | .sum a b => "(Sum " ++ typeText a ++ " " ++ typeText b ++ ")"
  | .opt a => "(Option " ++ typeText a ++ ")"
  | .result a b => "(Except " ++ typeText b ++ " " ++ typeText a ++ ")"
  | .named s _ => ident s

def zeroText : Ty → String
  | .unit => "()" | .flag => "false" | .byte => "(0 : UInt8)" | .word => "(0 : UInt16)"
  | .outBytes => "[]" | .writeResult => "(IsoRust.WriteResult.mk .invalid [])"
  | .uint w => "(0 : " ++ typeText (.uint w) ++ ")"
  | .signed w => "(IsoRust.FixedWidth.ofBits " ++ reprStr w ++ " 0)"
  | .array n a => "(Vector.replicate "++toString n++" "++zeroText a++")"
  | .list _ | .vec _ => "[]" | .ref a | .named _ a => zeroText a
  | .pair a b => "(" ++ zeroText a ++ ", " ++ zeroText b ++ ")"
  | .sum a _ => "(Sum.inl " ++ zeroText a ++ ")"
  | .opt _ => "Option.none" | .result a _ => "(Except.ok " ++ zeroText a ++ ")"

def shown (x : Cell g) (s : String) : Cell g := {x with doc := s}
def appText (fn : String) (args : List String) := if args.isEmpty then fn else
  "(" ++ String.intercalate " " (fn::args) ++ ")"

def truth (b : Bool) : Cell g := ⟨.flag,.flag b,toString b⟩
def conjunct (l r : Cell g) : Res (Cell g) := do
  let a ← expect .flag l; let b ← expect .flag r
  match a,b with
  | .flag true, _ => return r
  | _, .flag true => return l
  | _, _ => return ⟨.flag,.both a b,"(" ++ l.doc ++ " && " ++ r.doc ++ ")"⟩

def pairCell (x y : Cell g) : Cell g :=
  ⟨.pair x.ty y.ty,.pair x.code y.code,"(" ++ x.doc ++ ", " ++ y.doc ++ ")"⟩
def packCell : List (Cell g) → Cell g
  | [] => ⟨.unit,.unit,"()"⟩ | [c] => c | c::d::cs => pairCell c (packCell (d::cs))

def unpackCells : List Ty → Cell g → Res (List (Cell g))
  | [], _ => pure []
  | [t], c => do return [⟨t,← expect t c,c.doc⟩]
  | t::u::ts, c => do
    let tail := packTy (u::ts)
    let v ← expect (.pair t tail) c
    let a : Cell g := ⟨t,.fst v,"(" ++ c.doc ++ ").1"⟩
    let b : Cell g := ⟨tail,.snd v,"(" ++ c.doc ++ ").2"⟩
    return a::(← unpackCells (u::ts) b)

def inject : List (String × VariantFields Ty) → String → Cell g → Res (Cell g)
  | [], _, _ => reject "unknown variant"
  | [(n,args)], k,x => do
    require (n==k) "unknown last variant"
    return ⟨packTy args.values,← expect (packTy args.values) x,x.doc⟩
  | (n,args)::c::cs, k,x => do
    let l := packTy args.values; let r := sumTy (c::cs)
    if n==k then return ⟨.sum l r,.inl r (← expect l x),appText "Sum.inl" [x.doc]⟩
    let right ← inject (c::cs) k x
    return ⟨.sum l r,.inr l (← expect r right),appText "Sum.inr" [right.doc]⟩

def narrow : List (String × VariantFields Ty) → String → Cell g → Res (Cell g × Cell g)
  | [], _, _ => reject "unknown pattern variant"
  | [(n,args)], k,x => do
    require (n==k) "unknown pattern variant"; return (truth true, ⟨packTy args.values,← expect (packTy args.values) x,x.doc⟩)
  | (n,args)::c::cs, k,x => do
    let l := packTy args.values; let r := sumTy (c::cs); let v ← expect (.sum l r) x
    let isL : Cell g := ⟨.flag,.isLeft v,"(" ++ x.doc ++ ").isLeft"⟩
    if n==k then return (isL, ⟨l,.left v,appText "IsoRust.takeLeft" [x.doc,zeroText l]⟩)
    let rv : Cell g := ⟨r,.right v,appText "IsoRust.takeRight" [x.doc,zeroText r]⟩
    let (guard,payload) ← narrow (c::cs) k rv
    let isR : Cell g := ⟨.flag,.neg (← expect .flag isL),"(!" ++ isL.doc ++ ")"⟩
    return (← conjunct isR guard,payload)

def unname (s : Shape) (x : Cell g) : Res (Cell g) := do
  return ⟨s.layout,.unwrap (← expect s.ty x),x.doc⟩
def nameCell (s : Shape) (x : Cell g) : Res (Cell g) := do
  return ⟨s.ty,.wrap s.name (← expect s.layout x),x.doc⟩

def makeShape (p : Program) (depth : Nat) (it : Item) : Res Shape := do
  let unique := fun (xs : List String) => xs.all validName && xs.eraseDups.length == xs.length
  let typeFields := fun (fs : List (String × ST)) => fs.mapM fun (k,t) => do return (k,← typeOf p depth t)
  match it with
  | .enumD n cs =>
    require (!cs.isEmpty && unique (cs.map Prod.fst)) "empty or duplicate enum"
    let ct ← cs.mapM fun (v,fs) => do
      let payload ← match fs with
        | .unit => pure .unit
        | .tuple ts => pure (.tuple (← ts.mapM (typeOf p depth)))
        | .record fields => do
          require (unique (fields.map Prod.fst)) "invalid or duplicate variant field"
          pure (.record (← typeFields fields))
      return (v,payload)
    return ⟨n,true,false,[],ct⟩
  | .structD n tup fs =>
    require (!fs.isEmpty && (tup || unique (fs.map Prod.fst))) "empty or duplicate record field"
    let fields ← typeFields fs
    return ⟨n,false,tup,fields,[]⟩
  | _ => reject "expected type declaration"
end IsoRust
