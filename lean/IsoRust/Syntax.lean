namespace IsoRust

inductive Tok where
  | id (s : String) | sym (s : String) | byte (b : UInt8) | lifetime (name : String)
  | group (delimiter : String) (items : List Tok)
  deriving Repr, Inhabited

def Tok.isSym : Tok → String → Bool
  | .sym a, b => a == b | _,_ => false
def Tok.isId : Tok → String → Bool
  | .id a, b => a == b | _,_ => false

abbrev Parse := Except String
private def bad {α} (msg : String) : Parse α := .error msg
private def letter (c : Char) := c.isAlpha && c.toNat < 128 || c == '_'
private def digit (c : Char) := c >= '0' && c <= '9'
private def hexDigit (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none

def readByte : List Char → Parse (UInt8 × List Char)
  | '\\' :: 'x' :: a :: b :: '\'' :: rest => do
    let some x := hexDigit a | bad "bad hex byte"
    let some y := hexDigit b | bad "bad hex byte"
    pure ((16*x+y).toUInt8,rest)
  | '\\' :: c :: '\'' :: rest => do
    let val ← match c with
      | '0' => pure 0 | 'n' => pure 10 | 'r' => pure 13 | 't' => pure 9
      | '\\' => pure 92 | '\'' => pure 39 | '"' => pure 34 | _ => bad "unsupported byte escape"
    pure (val,rest)
  | c :: '\'' :: rest =>
    if 32 ≤ c.toNat ∧ c.toNat < 127 ∧ c != '\'' ∧ c != '\\' then .ok (c.toNat.toUInt8, rest)
    else bad "non-ASCII or unescaped byte"
  | _ => bad "malformed byte literal"

private def lexGo : Nat → List Char → List Tok → Parse (List Tok)
  | 0, _, _ => bad "lexer budget"
  | _+1, [], acc => .ok acc.reverse
  | n+1, c :: cs, acc => do
    if c == ' ' || c == '\n' || c == '\r' || c == '\t' then lexGo n cs acc
    else if c == '/' && cs.head? == some '/' then lexGo n (cs.dropWhile (· != '\n')) acc
    else if c == 'b' && cs.head? == some '\'' then
      let (b,rest) ← readByte cs.tail
      lexGo n rest (.byte b :: acc)
    else if c == '\'' then
      let first::tail := cs | bad "expected a lifetime name after apostrophe"
      if !letter first then bad "expected a lifetime name after apostrophe" else
        let (word,rest) := tail.span (fun k => letter k || digit k)
        lexGo n rest (.lifetime (String.ofList (first::word)) :: acc)
    else if letter c || digit c then
      let (word,rest) := cs.span (fun k => letter k || digit k)
      lexGo n rest (.id (String.ofList (c::word)) :: acc)
    else if c == ':' && cs.head? == some ':' then lexGo n cs.tail (.sym "::" :: acc)
    else if c == '-' && cs.head? == some '>' then lexGo n cs.tail (.sym "->" :: acc)
    else if c == '=' && cs.head? == some '>' then lexGo n cs.tail (.sym "=>" :: acc)
    else if ['=','!','<','>'].contains c && cs.head? == some '=' then
      lexGo n cs.tail (.sym (String.ofList [c,'=']) :: acc)
    else if ['&','|'].contains c && cs.head? == some c then
      lexGo n cs.tail (.sym (String.ofList [c,c]) :: acc)
    else if "()[]{},;:&*#.<>=^|!- ".toList.contains c then lexGo n cs (.sym (String.singleton c) :: acc)
    else bad ("unsupported source character: " ++ String.singleton c)

def lexLine (raw : List UInt8) : Parse (List Tok) :=
  lexGo (raw.length+1) (raw.map (fun b => Char.ofNat b.toNat)) []

def groupTokens (flat : List Tok) : Parse (List Tok) := do
  let mut stack : List (String × List Tok) := []
  let mut rev : List Tok := []
  for tok in flat do
    match tok with
    | .sym s =>
      if ["(","[","{"].contains s then
        stack := (s,rev)::stack; rev := []
      else if [")","]","}"].contains s then
        let (o,old)::rest := stack | bad "unexpected close delimiter"
        if !([("(",")"),("[","]"),("{","}")].contains (o,s)) then bad "mismatched delimiters"
        rev := .group o rev.reverse :: old; stack := rest
      else rev := tok :: rev
    | _ => rev := tok :: rev
  if !stack.isEmpty then bad "unclosed delimiter"
  return rev.reverse

def tokenize (source : String) : Parse (List Tok) := do
  groupTokens (← lexGo (source.toList.length+1) source.toList [])

inductive ST where
  | atom (n : String) | app (n : String) (args : List ST) | borrow (a : ST)
  | outBytes | writeStatus
  | array (n : Nat) (a : ST) | slice (a : ST) | tuple (args : List ST)
  deriving Repr, Inhabited
inductive Raw where
  | ident (n : String) | byte (b : UInt8) | tuple (args : List Raw)
  | array (xs : List Raw) | call (n : String) (args : List Raw) | record (n : String) (fields : List (String × Raw))
  | field (x : Raw) (key : String) | borrow (x : Raw) | deref (x : Raw)
  | wordBinary (op : String) (lhs rhs : Raw) | complement (x : Raw) | cast (x : Raw) (target : String)
  | local (n : String) (t : ST) (v body : Raw) | cond (c yes no : Raw)
  | cases (v : Raw) (arms : List (Raw × Raw))
  deriving Repr, Inhabited

/-- Preserve the Rust constructor form and field names through schema checking. -/
inductive VariantFields (α : Type) where
  | unit
  | tuple (args : List α)
  | record (fields : List (String × α))
  deriving Repr, Inhabited

def VariantFields.values : VariantFields α → List α
  | .unit => [] | .tuple xs => xs | .record fs => fs.map Prod.snd

inductive Item where
  | constD (n : String) (type : ST) (value : Raw)
  | enumD (n : String) (ctors : List (String × VariantFields ST))
  | structD (n : String) (isTuple : Bool) (fields : List (String × ST))
  | fnD (n : String) (args : List (String × ST)) (ret : ST) (body : Raw)
  deriving Repr, Inhabited

def splitAtSym (mark : String) (ts : List Tok) : Parse (List Tok × List Tok) := do
  let (xs,rest) := ts.span (fun t => !(t.isSym mark))
  if rest.isEmpty then bad ("expected '" ++ mark ++ "'")
  return (xs,rest.tail)

-- Angle brackets are not token groups in Rust. At type-list boundaries nested
-- generic commas must remain attached to their inner arguments.
private def chunks (ts : List Tok) (angles := false) : Parse (List (List Tok)) := do
  let mut parts := []
  let mut rev := []
  let mut depth := 0
  for t in ts do
    if t.isSym "," && depth == 0 then
      if rev.isEmpty then bad "empty comma item"
      parts := rev.reverse :: parts; rev := []
    else
      if angles && t.isSym "<" then depth := depth+1
      if angles && t.isSym ">" then
        if depth == 0 then bad "unbalanced type"
        depth := depth-1
      rev := t::rev
  if depth != 0 then bad "unbalanced generics"
  return (if rev.isEmpty then parts else rev.reverse::parts).reverse

private def groupOrTuple (tokens : List Tok) (items : List α) (tuple : List α → α) : α :=
  match items with
  | [x] => if tokens.getLast?.any (·.isSym ",") then tuple items else x
  | _ => tuple items

private def decimal (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (fun n c =>
    if digit c then some (10*n + (c.toNat-48)) else none) 0

private def scopedTy (scope : Option String) : Nat → List Tok → Parse ST
  | 0, _ => bad "type depth"
  | n+1, ts => do
    match ts with
    | [.id s] => return .atom s
    | [.sym "&", .id "mut", .group "[" [.id "u8"]] => return .outBytes
    | [.sym "::", .id "iso_primitives", .sym "::", .id "WriteStatus"] => return .writeStatus
    | .sym op :: .lifetime name :: rest => do
      if name == "static" || name == "_" then bad "static and placeholder lifetimes are unsupported"
      if op != "&" && op != "&&" then bad "lifetime annotations require a shared reference"
      if scope != some name then bad "shared reference lifetime must be bound by this function"
      let inner := ST.borrow (← scopedTy scope n rest)
      return if op == "&&" then .borrow inner else inner
    | .lifetime _ :: _ => bad "lifetimes are supported only on shared references"
    | .sym "&" :: rest => return .borrow (← scopedTy scope n rest)
    | .sym "&&" :: rest => return .borrow (.borrow (← scopedTy scope n rest))
    | [.group "[" xs] =>
      if xs.any (·.isSym ";") then
        let (t,ns) ← splitAtSym ";" xs
        let [.id amount] := ns | bad "constant array size required"
        let some count := decimal amount | bad "decimal array size required"
        return .array count (← scopedTy scope n t)
      return .slice (← scopedTy scope n xs)
    | [.group "(" xs] =>
      let items ← (← chunks xs true).mapM (scopedTy scope n)
      return groupOrTuple xs items ST.tuple
    | .id s :: .sym "<" :: rest =>
      if !(rest.getLast?.any (·.isSym ">")) then bad "invalid generic type"
      return .app s (← (← chunks rest.dropLast true).mapM (scopedTy scope n))
    | _ => bad "unknown Rust type"

def parseTy := scopedTy none

private def fieldName (x : List Tok) : Parse String :=
  match x with | [.id s] => .ok s | _ => bad "expected a simple name"

private def pathTail (name : String) : List Tok → Parse (String × List Tok)
  | .sym "::" :: .id part :: rest => pathTail (name ++ "::" ++ part) rest
  | .sym "::" :: _ => bad "expected a path component"
  | rest => .ok (name, rest)

private structure ParsedExpr where
  value : Raw
  rest : List Tok
  withBlock : Bool := false

private abbrev Reader := List Tok → Parse ParsedExpr

private def complete (read : Reader) (tokens : List Tok) : Parse Raw := do
  let result ← read tokens
  if !result.rest.isEmpty then bad "unexpected tokens after expression"
  return result.value

private def blockExpr (scope : Option String) (read : Reader) :
    Nat → List Tok → Parse Raw
  | 0, _ => bad "expression depth"
  | fuel+1, .id "let" :: .id key :: .sym ":" :: rest => do
    -- The last '>' of a generic type can be adjacent to the assignment.
    let (ty, tail) := rest.span (fun t => !(t.isSym "=" || t.isSym ">="))
    let mark :: init := tail | bad "expected '='"
    let ty := if mark.isSym ">=" then ty ++ [.sym ">"] else ty
    let (val, body) ← splitAtSym ";" init
    return .local key (← scopedTy scope (fuel+1) ty) (← complete read val)
      (← blockExpr scope read fuel body)
  | _+1, tokens => complete read tokens

private def ifExpr (condition : Reader) (block : List Tok → Parse Raw) :
    Nat → List Tok → Parse ParsedExpr
  | 0, _ => bad "if expression depth"
  | fuel+1, ts => do
    let test ← condition ts
    let .group "{" yes :: .id "else" :: other := test.rest | bad "if/else blocks required"
    let branch ← block yes
    match other with
    | .group "{" no :: rest => return ⟨.cond test.value branch (← block no), rest, true⟩
    | .id "if" :: more =>
      let no ← ifExpr condition block fuel more
      return ⟨.cond test.value branch no.value, no.rest, true⟩
    | _ => bad "expected an else block or else if"

private def matchArms (read : Reader) : Nat → List Tok → Parse (List (Raw × Raw))
  | _, [] => pure []
  | 0, _ => bad "match arm depth"
  | fuel+1, ts => do
    let (pat, rhs) ← splitAtSym "=>" ts
    let pattern ← complete read pat
    let body ← read rhs
    let tail ← match body.rest with
      | [] => pure []
      | .sym "," :: rest => pure rest
      | rest => if body.withBlock then pure rest else bad "expected comma after match arm"
    return (pattern, body.value) :: (← matchArms read fuel tail)

-- Binding powers in ascending Rust precedence. A borrow or dereference consumes
-- postfix operations (9) but leaves casts (7) and binary operators for its caller.
private def bindingPower : Tok → Nat
  | .sym "||" => 1 | .sym "&&" => 2
  | .sym "==" | .sym "!=" | .sym "<" | .sym "<=" | .sym ">" | .sym ">=" => 3
  | .sym "|" => 4 | .sym "^" => 5 | .sym "&" => 6
  | .id "as" => 7 | .sym "." => 9
  | _ => 0

private def extendExpr (sub : List Tok → Parse Raw) (right : Nat → Reader) (minPower : Nat) :
    Nat → ParsedExpr → Bool → Parse ParsedExpr
  | 0, _, _ => bad "expression depth"
  | fuel+1, left, compared => do
    let tok :: after := left.rest | return left
    let power := bindingPower tok
    if power < minPower then return left
    let next ← match tok, after with
      | .sym ".", .id field :: .group "(" args :: rest => do
        let [arg] ← chunks args | bad "word method requires one argument"
        pure ⟨.wordBinary field left.value (← sub arg), rest, false⟩
      | .sym ".", .id field :: rest => pure ⟨.field left.value field, rest, false⟩
      | .sym ".", _ => bad "expected field or method"
      | .id "as", .id target :: rest => do
        if rest.head?.any (·.isSym ".") then bad "parenthesize a cast before a postfix"
        pure ⟨.cast left.value target, rest, false⟩
      | .id "as", _ => bad "expected a cast type"
      | .sym op, _ => do
        if power == 3 && compared then bad "parenthesize chained comparisons"
        let rhs ← right (power+1) after
        let expr := match op with
          | "&&" => Raw.cond left.value rhs.value (.ident "false")
          | "||" => Raw.cond left.value (.ident "true") rhs.value
          | _ => Raw.wordBinary op left.value rhs.value
        pure ⟨expr, rhs.rest, false⟩
      | _, _ => bad "unexpected expression operator"
    extendExpr sub right minPower fuel next (power == 3)

private def namedExpr (name : String) (records : Bool) (sub : List Tok → Parse Raw)
    (ts : List Tok) : Parse ParsedExpr := do
  let (name, rest) ← pathTail name ts
  match rest with
  | .group "(" args :: tail => return ⟨.call name (← (← chunks args).mapM sub), tail, false⟩
  | .group "{" fields :: tail =>
    if !records then return ⟨.ident name, rest, false⟩
    let fields ← (← chunks fields).mapM fun f => do
      if let [.id key] := f then return (key, .ident key)
      let (ns, value) ← splitAtSym ":" f
      return (← fieldName ns, ← sub value)
    return ⟨.record name fields, tail, false⟩
  | _ => return ⟨.ident name, rest, false⟩

private def readExpr (scope : Option String) : Nat → Nat → Bool → Reader
  | 0, _, _, _ => bad "expression depth"
  | fuel+1, minPower, records, ts => do
    let read := readExpr scope fuel
    let full := complete (read 1 true)
    let block := blockExpr scope (read 1 true) fuel
    -- A condition/scrutinee can start with a block. After a complete operand
    -- its next bare brace belongs to the control expression, not a struct literal.
    let atom ← match ts with
      | .id "if" :: rest => ifExpr (read 1 false) block fuel rest
      | .id "match" :: rest => do
        let test ← read 1 false rest
        let .group "{" arms :: tail := test.rest | bad "expected match arms"
        pure ⟨.cases test.value (← matchArms (read 1 true) fuel arms), tail, true⟩
      | .sym op :: rest => do
        if op == "::" then
          let .id first :: tail := rest | bad "expected a path component"
          namedExpr ("::" ++ first) records full tail
        else if op == "-" then
          let .id digits :: tail := rest | bad "only negative decimal literals are supported"
          if !(digits.toList.head?.any digit) then bad "only negative decimal literals are supported"
          if tail.head?.any (·.isSym ".") then bad "parenthesize a negative literal before a postfix"
          pure ⟨.ident ("-" ++ digits), tail, false⟩
        else
          if !(["&","&&","*","!"].contains op) then bad "expected a supported expression"
          let arg ← read 8 records rest
          let expr := match op with
            | "&" => Raw.borrow arg.value | "&&" => .borrow (.borrow arg.value)
            | "*" => .deref arg.value | _ => .complement arg.value
          pure ⟨expr, arg.rest, false⟩
      | .id name :: rest => namedExpr name records full rest
      | .byte b :: rest => pure ⟨.byte b, rest, false⟩
      | .group "[" elems :: rest => do pure ⟨.array (← (← chunks elems).mapM full), rest, false⟩
      | .group "{" body :: rest => do pure ⟨← block body, rest, true⟩
      | .group "(" args :: rest => do
        let items ← (← chunks args).mapM full
        pure ⟨groupOrTuple args items Raw.tuple, rest, false⟩
      | _ => bad "expected a supported expression"
    extendExpr full (fun power => read power records) minPower (fuel+1) atom false

private def scopedExpr (scope : Option String) (depth : Nat) :=
  blockExpr scope (readExpr scope depth 1 true) depth

def parseExpr := scopedExpr none

private def stripPub : List Tok → List Tok
  | .id "pub" :: rest => rest
  | tokens => tokens

private def parseFields (depth : Nat) (xs : List Tok) (allowPub := true) (scope : Option String := none) : Parse (List (String × ST)) := do
  (← chunks xs true).mapM fun f => do
    let f := if allowPub then stripPub f else f
    let (ns,t) ← splitAtSym ":" f
    return (← fieldName ns, ← scopedTy scope depth t)

def parseItems (depth : Nat) : Nat → List Tok → Parse (List Item)
  | 0, _ => bad "item depth"
  | _+1, [] => .ok []
  | n+1, .id "pub" :: rest => parseItems depth n rest
  | n+1, .sym "#" :: .group "[" [.id "derive",.group "(" traits] :: rest => do
    let names ← (← chunks traits).mapM fun entry => match entry with
      | [.id name] => pure name
      | _ => bad "expected a built-in derive name"
    if names.isEmpty || !(names.all (["Clone","Copy","Debug","PartialEq","Eq"].contains ·)) then
      bad "supported derives: Clone, Copy, Debug, PartialEq, Eq"
    if names.eraseDups.length != names.length then bad "duplicate derive"
    parseItems depth n rest
  | n+1, .id "const" :: .id id :: .sym ":" :: .id ty :: .sym "=" :: values => do
    let (init,rest) ← splitAtSym ";" values
    return .constD id (.atom ty) (← parseExpr depth init) :: (← parseItems depth n rest)
  | n+1, .id "enum" :: .id id :: .group "{" xs :: rest => do
    let cs ← (← chunks xs true).mapM fun c => do
      match c with
      | [.id name] => return (name, .unit)
      | [.id name,.group "(" args] => return (name, .tuple (← (← chunks args true).mapM (parseTy depth)))
      | [.id name,.group "{" fs] => return (name, .record (← parseFields depth fs false))
      | _ => bad "invalid variant"
    return .enumD id cs :: (← parseItems depth n rest)
  | n+1, .id "struct" :: .id id :: .group "{" xs :: rest => do
    return .structD id false (← parseFields depth xs) :: (← parseItems depth n rest)
  | n+1, .id "struct" :: .id id :: .group "(" xs :: .sym ";" :: rest => do
    let args ← (← chunks xs true).mapM (fun t => parseTy depth (stripPub t))
    return .structD id true (args.zipIdx.map (fun (t,i) => (toString i,t))) :: (← parseItems depth n rest)
  | n+1, .id "fn" :: .id id :: signature => do
    let (scope, signature) ← match signature with
      | .sym "<" :: .lifetime name :: .sym ">" :: rest => do
        if name == "static" || name == "_" then bad "expected a named function lifetime"
        pure (some name, rest)
      | .sym "<" :: _ => bad "only one named lifetime without bounds or type parameters is supported"
      | rest => pure (none,rest)
    let .group "(" args :: .sym "->" :: rest := signature | bad "expected function arguments and return type"
    let (ret,b) := rest.span (fun t => match t with | .group "{" _ => false | _ => true)
    if ret.any (·.isId "where") then bad "lifetime bounds and where clauses are unsupported"
    let .group "{" body :: tail := b | bad "expected function body"
    return .fnD id (← parseFields depth args true scope) (← scopedTy scope depth ret) (← scopedExpr scope depth body) :: (← parseItems depth n tail)
  | _+1, .id kind :: .id _ :: .sym "<" :: _ =>
    bad (kind ++ " declarations cannot have lifetime or type parameters")
  | _, _ => bad "unsupported top-level Rust item"

def parse (s : String) : Parse (List Item) := do
  let ts ← tokenize s
  parseItems (s.toList.length+1) (ts.length+1) ts
end IsoRust
