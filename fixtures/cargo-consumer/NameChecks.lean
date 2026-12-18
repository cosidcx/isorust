import IsoRust.Certificate
open IsoRust

-- These checks use the same byte decoder and type checker as the whole-file seal.
private def rejects (src : String) (reason : String) : Bool :=
  match checkedFile src.toUTF8.data.toList with
  | .error msg => msg.contains reason
  | .ok _ => false

#guard rejects "const TAG = 7u8;" "unsupported top-level"
#guard rejects "const TAG: u8 = 256;" "in-range"
#guard rejects "const TAG: u16 = 1u8;" "constant type mismatch"
#guard rejects "const TAG: bool = 1u8;" "constant type mismatch"
#guard rejects "const TAG: u8 = 1; const TAG: u8 = 2;" "shadowed name TAG"
#guard rejects "const TAG: u8 = 1; fn TAG() -> u8 { 2u8 }" "shadowed name TAG"
#guard rejects "const TAG: u8 = 1; fn f(TAG: u8) -> u8 { TAG }" "shadowed name TAG"
#guard rejects "const TAG: u8 = 1; fn f() -> u8 { let TAG: u8 = 0u8; TAG }" "shadowed name TAG"
#guard rejects "const TAG: u8 = 1; fn f() -> u8 { TAG() }" "constant is not callable"
#guard rejects "fn f() -> u8 { MISSING }" "unknown type MISSING"
#guard rejects "fn f(x: u8) -> u8 { match x { TAG => 1u8, _ => 2u8 } } const TAG: u8 = 7;"
  "constants must precede"
#guard rejects "const TAG: u8 = 1; fn f(x: u8) -> u8 { match x { TAG => x } }" "non-exhaustive"
#guard rejects "const T: bool = true; fn f(x: bool) -> u8 { match x { T => 1u8, true => 2u8 } }" "non-exhaustive"
#guard rejects "use super::TAG; fn f() -> u8 { TAG }" "unsupported top-level"

-- Wide constants use the declared width in the source interface and match exactly one value.
#guard sourceConst "const TOP: u64 = 18446744073709551615;".toUTF8.data.toList "TOP" .u64 == some 18446744073709551615
#guard sourceConst "const TOP: u32 = 4294967295u32;".toUTF8.data.toList "TOP" .u32 == some 4294967295
#guard (sourceConst "const TOP: u64 = 1;".toUTF8.data.toList "TOP" .u32).isNone
#guard rejects "const TAG: u32 = 4294967296;" "in-range"
#guard rejects "const TAG: u64 = 18446744073709551616u64;" "in-range"
#guard rejects "const TAG: u32 = 1u64;" "constant type mismatch"
#guard rejects "const TAG: u64 = 7; fn f(x:u64)->bool { match x { TAG => true, } }" "non-exhaustive"

private def nested (tail : String) :=
  "const TAG: u32 = 4294967295; enum E { Word { hi:u32, lo:u32 } } " ++
  "fn f(x:E)->bool { match x { E::Word { lo:_, hi:TAG } => true, " ++ tail ++ " } }"
#guard rejects (nested "") "non-exhaustive"
#guard match checkedFile (nested "_ => false,").toUTF8.data.toList with
  | .ok p => runAs p "f" (.named "E" (.pair .u32 .u32)) .flag (4294967295, 0) == some true &&
             runAs p "f" (.named "E" (.pair .u32 .u32)) .flag (0, 4294967295) == some false
  | .error _ => false
