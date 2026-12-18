import Exports
open IsoRust

namespace Pcg

/-- XSH RR takes its rotation and output bits from the *old* state. -/
def output (state : BitVec 64) : UInt32 :=
  let rotation := ((state >>> 59).setWidth 32).toNat
  let xsh := ((((state >>> 18) ^^^ state) >>> 27).setWidth 32)
  UInt32.ofBitVec (xsh.rotateRight rotation)

theorem source_step (state increment : UInt64) :
    sourceCall Tape.bytes "step" (.pair .u64 .u64) (.pair .u64 .u32) (state, increment) =
      some (state * 6364136223846793005 + increment, output state.toBitVec) := by
  rw [SourceAPI.step]
  rfl

end Pcg
