import Exports
open IsoRust Shallow

namespace Capture

theorem default_color :
    sourceCall Tape.bytes "capture_color" Layouts.Color Layouts.PenColor Color.Default =
      some PenColor.Default := SourceAPI.capture_color _

theorem palette_index (i : UInt8) :
    sourceCall Tape.bytes "capture_color" Layouts.Color Layouts.PenColor (Color.Idx i) =
      some (PenColor.Palette i) := SourceAPI.capture_color _

theorem read_rgb (r g b : UInt8) :
    sourceCall Tape.bytes "rgb_channels" (.opt Layouts.PenColor) (.opt (.array 3 .byte))
      (some (PenColor.Rgb r g b)) = some (some #v[r, g, b]) := SourceAPI.rgb_channels _

theorem palette_has_no_rgb (i : UInt8) :
    sourceCall Tape.bytes "captured_rgb" Layouts.Color (.opt (.array 3 .byte)) (Color.Idx i) =
      some none := SourceAPI.captured_rgb _

theorem capture_injective (x y : Color)
    (same : sourceCall Tape.bytes "capture_color" Layouts.Color Layouts.PenColor x =
            sourceCall Tape.bytes "capture_color" Layouts.Color Layouts.PenColor y) : x = y := by
  have equal : capture_color x = capture_color y :=
    Option.some.inj (((SourceAPI.capture_color x).symm.trans same).trans (SourceAPI.capture_color y))
  clear same
  rcases x with ⟨⟩ | i | ⟨r, g, b⟩ <;> rcases y with ⟨⟩ | j | ⟨r', g', b'⟩ <;>
    simp_all [capture_color, Color.is_Default, Color.is_Idx, Color.payload_Idx, Color.payload_Rgb,
      PenColor.Default, PenColor.Palette, PenColor.Rgb, takeLeft, takeRight]

theorem truecolor (r g b : UInt8) :
    sourceCall Tape.bytes "capture_color" Layouts.Color Layouts.PenColor (Color.Rgb r g b) =
      some (PenColor.Rgb r g b) ∧
    sourceCall Tape.bytes "captured_rgb" Layouts.Color (.opt (.array 3 .byte)) (Color.Rgb r g b) =
      some (some #v[r, g, b]) := ⟨SourceAPI.capture_color _, SourceAPI.captured_rgb _⟩

end Capture
