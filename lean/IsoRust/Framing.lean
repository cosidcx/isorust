import IsoRust.Compiler

namespace IsoRust
@[simp] theorem bindGood (x : a) (f : a → Res b) : (Except.ok x >>= f) = f x := rfl
@[simp] theorem mapGood (f : a → b) (x : a) : (f <$> (Except.ok x : Res a)) = Except.ok (f x) := rfl
@[simp] theorem pureGood (x : a) : (pure x : Res a) = Except.ok x := rfl

def syntaxBudget := 65536

def scanLines : List (List UInt8) → Res (List Tok)
  | [] => .ok []
  | l :: ls => do return (← lexLine l) ++ (← scanLines ls)

/-- Read one complete top-level item. Delimiters inside literals and comments have already been decoded. -/
def takeTop (depth : Nat) (rev : List Tok) : List Tok → Res (List Tok × List Tok)
  | [] => .error "incomplete top-level item"
  | t :: rest =>
    let buf := t::rev
    if t.isSym "{" || t.isSym "[" || t.isSym "(" then takeTop (depth+1) buf rest
    else if t.isSym "}" || t.isSym "]" || t.isSym ")" then
      if depth==0 then .error "unexpected close" else
      if depth==1 && t.isSym "}" then .ok (buf.reverse,rest) else takeTop (depth-1) buf rest
    else if depth==0 && t.isSym ";" then .ok (buf.reverse,rest)
    else takeTop depth buf rest

def itemOf (atoms : List Tok) : Res Item := do
  let groups ← groupTokens atoms
  let [i] ← parseItems syntaxBudget (groups.length+1) groups | reject "one declaration required"
  pure i

def readTops : Nat → List Tok → Res (List Item)
  | 0, _ => reject "item budget"
  | _+1, [] => pure []
  | n+1, t::ts => do
    let (a,rest) ← takeTop 0 [] (t::ts)
    return (← itemOf a) :: (← readTops n rest)

def decode (bytes : List UInt8) : Res (List Item) := do
  let atoms ← scanLines (bytes.splitOn 10)
  readTops (atoms.length+1) atoms

def advanceProgram (p : Program) (it : Item) : Res Program := do
  let next ← addItem syntaxBudget p it
  return {next with functions := next.functions.map fun d => {d with text := ""}}

def checkedFile (bytes : List UInt8) : Res Program := do
  (← decode bytes).foldlM advanceProgram {}

structure Line where
  raw : List UInt8
  atoms : List Tok
  cut : (10 : UInt8) ∉ raw
  correct : lexLine raw = .ok atoms

/-- The proof-facing form of newline-separated rows compares one bounded
row at a time, with the separator still inside that row. -/
def packRawRows : List (List UInt8) → List (List UInt8)
  | [] => []
  | [r] => [r]
  | r :: s :: rs => (r ++ [10]) :: packRawRows (s :: rs)

theorem flatten_packRawRows (rs : List (List UInt8)) :
    (packRawRows rs).flatten = [10].intercalate rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [packRawRows]
    | cons s ss =>
      simp only [packRawRows, List.flatten_cons, ih, List.intercalate_cons_cons,
        List.append_assoc]

structure Piece where
  atoms : List Tok
  item : Item
  nonempty : atoms ≠ []
  boundary : ∀ tail, takeTop 0 [] (atoms ++ tail) = .ok (atoms,tail)
  correct : itemOf atoms = .ok item

theorem scan_lines (ls : List Line) :
    scanLines (ls.map Line.raw) = .ok ((ls.map Line.atoms).flatten) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [scanLines, l.correct, ih]

private theorem count_pieces (ps : List Piece) : ps.length ≤ (ps.map Piece.atoms).flatten.length := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have h : 0 < p.atoms.length := List.length_pos_iff.mpr p.nonempty
    simp only [List.map_cons,List.flatten_cons,List.length_cons,List.length_append]
    omega

theorem read_pieces (ps : List Piece) (fuel : Nat) (enough : ps.length < fuel) :
    readTops fuel (ps.map Piece.atoms).flatten = .ok (ps.map Piece.item) := by
  induction ps generalizing fuel with
  | nil => cases fuel <;> simp_all [readTops]
  | cons p ps ih =>
    cases fuel with
    | zero => simp at enough
    | succ k =>
      have rem := ih k (by simpa using enough)
      have bd := p.boundary (ps.map Piece.atoms).flatten
      have ne := p.nonempty
      cases h : p.atoms with
      | nil => exact (ne h).elim
      | cons a as =>
        simp only [h,List.cons_append] at bd
        have cor := p.correct
        rw [h] at cor
        simp [readTops, h, bd, cor, rem]

theorem source_items (bytes : List UInt8) (ls : List Line) (ps : List Piece)
    (nonempty : ls ≠ []) (raw : bytes = [10].intercalate (ls.map Line.raw))
    (tape : (ls.map Line.atoms).flatten = (ps.map Piece.atoms).flatten) :
    decode bytes = .ok (ps.map Piece.item) := by
  have hl : ∀ l ∈ ls.map Line.raw, (10 : UInt8) ∉ l := by
    intro l mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact v.cut
  have hsplit : bytes.splitOn 10 = ls.map Line.raw := by
    rw [raw, List.splitOn_intercalate]
    · exact hl
    · simpa using nonempty
  unfold decode
  simp only [hsplit, scan_lines, tape]
  exact read_pieces ps _ (by have := count_pieces ps; omega)

inductive Steps : Program → List Item → Program → Prop where
  | done (p) : Steps p [] p
  | next (h : advanceProgram p i = .ok q) (rest : Steps q is final) : Steps p (i::is) final

theorem Steps.correct (s : Steps p is q) : is.foldlM advanceProgram p = .ok q := by
  induction s with
  | done => rfl
  | next h _ ih => simp [List.foldlM_cons,h,ih]
end IsoRust
