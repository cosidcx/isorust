import Exports
open IsoRust Shallow

namespace Wire
abbrev Segments := Vector UInt8 4 × List UInt8
def flatten (s : Segments) := s.1.toList ++ s.2

def kindOf (t : UInt8) : Option Kind :=
  if t = 1 then some Kind.Data else if t = 2 then some Kind.Ack else none

private theorem kind_tag (k : Kind) : kindOf (tag k) = some k := by
  rcases k with ⟨⟩ | ⟨⟩ <;> rfl

private theorem tag_kind (t : UInt8) (k : Kind) (h : kindOf t = some k) : tag k = t := by
  by_cases one : t = 1
  · subst t; have hk : Kind.Data = k := Option.some.inj h; exact hk ▸ rfl
  by_cases two : t = 2
  · subst t; have hk : Kind.Ack = k := Option.some.inj h; exact hk ▸ rfl
  simp [kindOf,one,two] at h

theorem encoding (k : Kind) (body : List UInt8) (fits : body.length < 256) :
    serialize k body = some (#v[73,tag k,body.length.toUInt8,checksum body],body) := by
  simp [serialize,lenByte,fits]

theorem too_long (k : Kind) (body : List UInt8) (h : ¬ body.length < 256) :
    serialize k body = none := by simp [serialize,lenByte,h]

private theorem split_packet (m t n c : UInt8) (tail : List UInt8) :
    Shallow.parse (m::t::n::c::tail) =
      (if m = 73 ∧ tail.length < 256 ∧ tail.length.toUInt8 = n ∧ checksum tail = c
       then (kindOf t).map (fun k => (k,tail)) else none) := by
  by_cases hm : m=73
  · by_cases h1 : t=1 <;> by_cases h2 : t=2 <;>
      by_cases fits : tail.length < 256 <;> by_cases hn : tail.length.toUInt8=n <;>
      by_cases hc : checksum tail=c <;>
      simp_all [Shallow.parse,kind_field,length_field,check_payload,firstByte,lenByte,kindOf]
  · simp [Shallow.parse,firstByte,hm]

theorem roundtrip (k : Kind) (body : List UInt8) (s : Segments) (h : serialize k body = some s) :
    Shallow.parse (flatten s) = some (k,body) := by
  by_cases fits : body.length < 256
  · rw [encoding k body fits] at h
    cases h
    change Shallow.parse (73 :: tag k :: body.length.toUInt8 :: checksum body :: body) = _
    simp [split_packet,fits,kind_tag]
  · rw [too_long k body fits] at h; cases h

theorem sound (bytes : List UInt8) (k : Kind) (body : List UInt8)
    (h : Shallow.parse bytes = some (k,body)) :
    ∃ s, serialize k body = some s ∧ flatten s = bytes := by
  rcases bytes with _ | ⟨m, _ | ⟨t, _ | ⟨n, _ | ⟨c,tail⟩⟩⟩⟩
  · simp [Shallow.parse,firstByte] at h
  · by_cases hm : m=73 <;> simp [Shallow.parse,firstByte,hm,kind_field] at h
  · by_cases hm : m=73 <;> by_cases h1 : t=1 <;> by_cases h2 : t=2 <;>
      simp [Shallow.parse,firstByte,hm,kind_field,length_field,h1,h2] at h
  · by_cases hm : m=73 <;> by_cases h1 : t=1 <;> by_cases h2 : t=2 <;>
      simp [Shallow.parse,firstByte,hm,kind_field,length_field,check_payload,h1,h2] at h
  · rw [split_packet] at h
    split at h
    · rename_i ok
      obtain ⟨rfl,fits,rfl,rfl⟩ := ok
      cases hk : kindOf t with
      | none => simp [hk] at h
      | some q =>
        obtain ⟨rfl,rfl⟩ : q = k ∧ tail = body := by simpa [hk] using h
        refine ⟨_,encoding q tail fits,?_⟩
        change 73 :: tag q :: tail.length.toUInt8 :: checksum tail :: tail = _
        rw [tag_kind t q hk]
    · cases h

theorem source_parse (bytes : List UInt8) :
    sourceCall Tape.bytes "parse" (.ref (.list .byte)) (.opt (.pair Layouts.Kind (.ref (.list .byte)))) bytes =
      some (Shallow.parse bytes) := SourceAPI.parse bytes

theorem source_serialize (k : Kind) (body : List UInt8) :
    sourceCall Tape.bytes "serialize" (.pair Layouts.Kind (.ref (.list .byte)))
      (.opt (.pair (.array 4 .byte) (.ref (.list .byte)))) (k,body) = some (serialize k body) :=
  SourceAPI.serialize k body

abbrev writeCall (out : List UInt8) (k : Kind) (body : List UInt8) :=
  sourceCall Tape.bytes "serialize_into" (.pair .outBytes (.pair Layouts.Kind (.ref (.list .byte))))
    .writeResult (out, k, body)

theorem source_serialize_into (out : List UInt8) (k : Kind) (body : List UInt8) :
    writeCall out k body = some (writeSegments out (serialize k body)) :=
  SourceAPI.serialize_into out k body

theorem write_invalid (out : List UInt8) (k : Kind) (body : List UInt8)
    (invalid : serialize k body = none) : writeCall out k body = some ⟨.invalid, out⟩ := by
  rw [source_serialize_into, invalid]; rfl

/-- A valid frame either fits completely or leaves every destination byte intact. -/
theorem write_valid (out : List UInt8) (k : Kind) (body : List UInt8) (s : Segments)
    (encoded : serialize k body = some s) :
    writeCall out k body = some (if (flatten s).length ≤ out.length then
      ⟨.written (flatten s).length, flatten s ++ out.drop (flatten s).length⟩
      else ⟨.tooSmall (flatten s).length, out⟩) := by
  obtain ⟨header, payload⟩ := s
  rw [source_serialize_into, encoded]
  simp [writeSegments, flatten, List.append_assoc]

theorem written_prefix (out bytes : List UInt8) (k : Kind) (body : List UInt8) (n : Nat)
    (returned : writeCall out k body = some ⟨.written n, bytes⟩) :
    n ≤ out.length ∧ bytes.length = out.length ∧
      ∃ s, serialize k body = some s ∧ n = (flatten s).length ∧
        bytes.take n = flatten s ∧ bytes.drop n = out.drop n := by
  cases enc : serialize k body with
  | none => rw [write_invalid out k body enc] at returned; cases returned
  | some s =>
    rw [write_valid out k body s enc] at returned
    split at returned
    · rename_i fits
      cases returned
      refine ⟨fits, ?_, s, rfl, rfl, List.take_append_length, List.drop_append_length⟩
      simp only [List.length_append, List.length_drop]
      omega
    · cases returned

def writtenLength (r : WriteResult) : Nat :=
  match r.status with
  | .written n => n
  | .invalid | .tooSmall _ => 0

theorem write_length (out : List UInt8) (k : Kind) (body : List UInt8) :
    (writeCall out k body).map writtenLength = some (match serialize k body with
      | none => 0
      | some s => if (flatten s).length ≤ out.length then (flatten s).length else 0) := by
  cases enc : serialize k body with
  | none => rw [write_invalid out k body enc]; rfl
  | some s =>
    rw [write_valid out k body s enc]
    by_cases fits : (flatten s).length ≤ out.length <;> simp [fits, writtenLength]

-- Exercise the source checker with valid Rust outside the output entry's contract.
section
set_option maxRecDepth 8192

private def rejects (src : String) := (checkedFile src.toUTF8.data.toList).toOption.isNone

example : rejects "pub fn other(x: &mut u8) -> u8 { *x }" := by decide

private def writerSource (body : String) :=
  "fn parts(p: &[u8]) -> Option<([u8; 1], &[u8])> { Option::Some(([1u8], p)) }\n" ++
  "pub fn put(out: &mut [u8], p: &[u8]) -> ::iso_primitives::WriteStatus { " ++ body ++ " }"

example : rejects (writerSource "out[0] = 0u8; ::iso_primitives::write_segments(out, parts(p))") := by decide
example : rejects (writerSource
  "let first: ::iso_primitives::WriteStatus = ::iso_primitives::write_segments(out, parts(p)); ::iso_primitives::write_segments(out, parts(p))") := by decide
end

theorem malformed (bytes : List UInt8) :
    Shallow.parse bytes = none ↔ ∀ k p s, serialize k p = some s → flatten s ≠ bytes := by
  constructor
  · intro denied k p s valid eq
    have h := roundtrip k p s valid
    rw [eq,denied] at h; cases h
  · intro no
    cases h : Shallow.parse bytes with
    | none => rfl
    | some value =>
      rcases value with ⟨k,p⟩
      obtain ⟨s,yes,eq⟩ := sound bytes k p h
      exact (no k p s yes eq).elim

#print axioms roundtrip
#print axioms sound
#print axioms malformed
end Wire
