import IsoRust.Schema
namespace IsoRust
namespace Coverage
def wild (p : Program) : Raw → Bool
  | .ident s => s=="_" || (validName s && (p.constant? s).isNone && !(["true","false","None","Some","Ok","Err"].contains s))
  | _ => false
private def pack : List CoverPat → CoverPat
  | [] => .any | [a] => a | a::b::rest => .pair a (pack (b::rest))

private structure Head where
  name : String
  fields : VariantFields Ty
  layout : CoverPat → CoverPat

-- Match the nested sum representation used by inject and narrow, including
-- its unwrapped last variant and the single-variant case.
private def enumHeads (owner : String) : List (String × VariantFields Ty) → List Head
  | [] => []
  | [(k,fields)] => [⟨owner++"::"++k, fields, id⟩]
  | (k,fields)::b::bs => ⟨owner++"::"++k, fields, .left⟩ ::
      (enumHeads owner (b::bs)).map fun h => {h with layout := .right ∘ h.layout}

private def heads (p : Program) : Ty → List Head
  | .flag => [⟨"false",.unit,fun _ => .flag false⟩, ⟨"true",.unit,fun _ => .flag true⟩]
  | .opt t => [⟨"Option::None",.unit,fun _ => .none⟩, ⟨"Option::Some",.tuple [t],.some⟩]
  | .result a b => [⟨"Result::Ok",.tuple [a],.good⟩, ⟨"Result::Err",.tuple [b],.error⟩]
  | .pair a b => [⟨"pair",.tuple [a,b],id⟩]
  | .named n _ => match p.shapes.find? (·.name == n) with
    | none => [] | some s =>
      if s.isEnum then enumHeads n s.ctors else [⟨n,s.structFields,id⟩]
  | _ => []

/-- Keep scalar keys reducible in the raw-byte binding proof as well as executable in the producer. -/
private def decimalHead (s : String) : Option (Nat × List Char) := do
  let (ds, suffix) := s.toList.span (fun c => '0' ≤ c && c ≤ '9')
  guard (!ds.isEmpty)
  return (ds.foldl (fun n c => 10*n + (c.toNat - '0'.toNat)) 0, suffix)

private def canonical (s : String) : String :=
  match decimalHead s with
  | some (value, suffix) => toString value ++ String.ofList suffix
  | none => s

private def asHead (p : Program) : Raw → String × VariantFields Raw
  | .ident s => (((p.constant? s).map (·.value.patternKey)).getD (canonical s),.unit)
  | .call n xs => (n,.tuple xs) | .tuple xs => ("pair",.tuple xs)
  | .record n fs => (n,.record fs) | .byte b => (toString b.toNat++"u8",.unit)
  | _ => ("",.unit)

private abbrev Row := List Raw × Nat
private abbrev Leaf := List CoverPat × Option Nat

private def specialize (p : Program) (k : String) (fields : VariantFields Ty) (row : Row) : Option Row := do
  let h::rest := row.1 | none
  if wild p h then return (List.replicate fields.values.length (.ident "_") ++ rest, row.2)
  let (ctor,ps) := asHead p h
  guard (ctor == k)
  return ((← (fields.arguments ps).toOption) ++ rest, row.2)

private def prepend (pat : CoverPat) (leaves : List Leaf) : List Leaf :=
  leaves.map fun (ps,arm) => (pat::ps,arm)

/-- Each leaf selects a source arm covering the whole constructor region. Rows
    containing a wildcard in this column can cover it for every scalar value. -/
private def partition (p : Program) : Nat → List Ty → List Row → Option (List Leaf)
  | 0,_,_ => none
  | fuel+1,types,rows => do
    if let some (_,arm) := rows.find? (fun (r,_) => r.length == types.length && r.all (wild p)) then
      return [(List.replicate types.length .any, some arm)]
    guard (!rows.isEmpty)
    let t::ts := types | none
    let defaults := rows.filterMap fun (r,arm) => do
      let h::tail := r | none
      guard (wild p h)
      return (tail,arm)
    if let some leaves := partition p fuel ts defaults then return prepend .any leaves
    let known := heads p t
    if !known.isEmpty then
      return (← known.mapM fun head => do
        let fs := head.fields.values
        let leaves ← partition p fuel (fs ++ ts) (rows.filterMap (specialize p head.name head.fields))
        return leaves.map fun (ps,arm) =>
          (head.layout (pack (ps.take fs.length)) :: ps.drop fs.length, arm)).flatten
    let size := match t with | .byte => 256 | .word => 65536 | .uint w => 2^w.bits | _ => 0
    let keys := ((rows.filterMap (fun row => row.1.head?)).filter (fun h => !wild p h)).map (fun h => (asHead p h).1)
    let ks := keys.eraseDups
    guard (size != 0 && ks.length == size)
    let leaves ← ks.mapM fun k => do
      let (value,_) ← decimalHead k
      let rest ← partition p fuel ts (rows.filterMap (specialize p k .unit))
      return prepend (.ordinal value) rest
    return leaves.flatten ++ [(.pastEnd size :: List.replicate ts.length .any, none)]

def matrix (p : Program) (fuel : Nat) (types : List Ty) (rows : List (List Raw)) : Bool :=
  (partition p fuel types rows.zipIdx).isSome

def cover (p : Program) (fuel : Nat) (t : Ty) (patterns : List Raw) : Option MatchCover := do
  let leaves ← partition p fuel [t] (patterns.zipIdx.map fun (pat,i) => ([pat],i))
  leaves.mapM fun (ps,arm) => do
    let [pat] := ps | none
    return (pat,arm)

end Coverage
end IsoRust
