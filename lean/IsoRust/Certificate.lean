import IsoRust.Framing
namespace IsoRust

structure Entry where
  fn : Function
  run : fn.dom.den → fn.cod.den
  exhaustive : Exhaustive (guards fn.code)
  faithful : ∀ x, eval fn.code x = run x

def functionsOf (source : List UInt8) : Option (List Function) :=
  (checkedFile source).toOption.map fun p => p.definitions.map Decl.fn

/-- Covers the entire ordered source, including unused/private definitions. -/
def Bound (source : List UInt8) (entries : List Entry) : Prop :=
  functionsOf source = some (entries.map Entry.fn)

/-- Stable, name-based public interpretation of the exact source snapshot. -/
def sourceCall (bytes : List UInt8) (name : String) (a b : Ty) (input : a.den) : Option b.den := do
  let p ← (checkedFile bytes).toOption
  runAs p name a b input

def sourceConst (bytes : List UInt8) (name : String) (t : Ty) : Option t.den := do
  let p ← (checkedFile bytes).toOption
  let c ← p.constant? name
  let value ← c.decl.fn.atTypes .unit t
  return eval value ()

def atIndex (source : List UInt8) (i : Nat) (a b : Ty) (input : a.den) : Option b.den := do
  let fs ← functionsOf source
  let f ← fs[i]?
  let code ← f.atTypes a b
  return eval code input

/-- Compose decoding and the verified transitions without evaluating the concrete source again. -/
theorem checked_from (readOK : decode bytes = .ok items) (trace : Steps {} items final) :
    checkedFile bytes = .ok final := by
  simp only [checkedFile, readOK, bindGood, trace.correct]

theorem bind_from (bytes : List UInt8) (items : List Item) (final : Program) (es : List Entry)
    (readOK : decode bytes = .ok items) (trace : Steps {} items final)
    (allFns : final.definitions.map Decl.fn = es.map Entry.fn) : Bound bytes es := by
  simp [Bound, functionsOf, checked_from readOK trace, Except.toOption, allFns]

theorem compiler_sound (s : List UInt8) (es : List Entry) (checked : Bound s es)
    (i : Nat) (e : Entry) (present : es[i]? = some e) (x : e.fn.dom.den) :
    atIndex s i e.fn.dom e.fn.cod x = some (e.run x) := by
  unfold Bound at checked
  unfold atIndex
  simp [checked, List.getElem?_map, present, Function.atTypes, e.faithful]


def sourceShape (raw : List UInt8) (n : String) : Option Shape := do
  let p ← (checkedFile raw).toOption
  (shapeAt p n).toOption

def ctorMeaning (s : Shape) (k : String) (ts : List Ty) (input : (packTy ts).den) : Option s.ty.den := do
  let arg : Cell (packTy ts) := ⟨packTy ts,.arg,""⟩
  let payload ← if s.isEnum then do
    let (_,fs) ← s.ctors.find? (·.1==k)
    if fs.values != ts then none else (inject s.ctors k arg).toOption
  else if k=="mk" && s.fields.map Prod.snd==ts then some arg else none
  let box ← (nameCell s payload).toOption
  let code ← (expect s.ty box).toOption
  return eval code input

def variantMeaning (s : Shape) (k : String) (payload : Ty) (input : s.ty.den) : Option (Bool × payload.den) := do
  let (test,v) ← (narrow s.ctors k (⟨s.layout,.arg,""⟩ : Cell s.layout)).toOption
  let check ← (expect .flag test).toOption
  let get ← (expect payload v).toOption
  return (eval check input, eval get input)

def fieldMeaning (s : Shape) (field : String) (t : Ty) (input : s.ty.den) : Option t.den := do
  let vs ← (unpackCells (s.fields.map Prod.snd) (⟨s.layout,.arg,""⟩ : Cell s.layout)).toOption
  let (_,v) ← ((s.fields.map Prod.fst).zip vs).find? (·.1==field)
  let get ← (expect t v).toOption
  return eval get input

end IsoRust
