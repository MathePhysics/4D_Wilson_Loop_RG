module

public import CoreLean.WilsonLoop.Core.Scales

/-!
# The block size of a cube system

## Main statements

* `CubeSystem.M_pos` gives positivity of the block size in Core `def:parameters`.
-/

public section

namespace CoreLean.WilsonLoop

/-- The block size of Core `def:parameters` is a power of the positive block factor. -/
theorem CubeSystem.M_pos (C : CubeSystem) : 0 < C.M :=
  pow_pos C.L_pos _

end CoreLean.WilsonLoop
