import Exports
import IsoRust.Bytes
open IsoRust
namespace ChecksumSource
theorem sum_spec (xs : List UInt8) :
    sourceCall (include_iso_bytes "input.rs") "checksum" (.ref (.list .byte)) .byte xs =
      some (xs.foldl (· + ·) 0) := by
  have original : Tape.bytes = include_iso_bytes "input.rs" := rfl
  rw [← original, SourceAPI.checksum]
  rfl
end ChecksumSource
