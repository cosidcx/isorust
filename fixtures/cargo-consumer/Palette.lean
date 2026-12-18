import Exports

namespace Palette
theorem mark : IsoRust.sourceConst Tape.bytes "MARK" .byte = some 33 := SourceAPI.MARK

theorem width (x : UInt8) (enabled : Bool) :
    IsoRust.sourceCall Tape.bytes "marked_width" (.pair .byte .flag) .word (x, enabled) =
      some (if enabled then (if x == 33 then 513 else 0) else 0) := by
  cases enabled <;> exact SourceAPI.marked_width x _

theorem colour (x : UInt8) :
    IsoRust.sourceCall Tape.bytes "swatch" .byte .byte x = some 1 := by
  simpa [Shallow.swatch] using SourceAPI.swatch x

theorem next (x : UInt8) :
    IsoRust.sourceCall Tape.bytes "increment" .byte .byte x = some (x + 1) :=
  SourceAPI.increment x
end Palette
