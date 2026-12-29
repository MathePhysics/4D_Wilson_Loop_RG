module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.MinimiserSetting

/-!
# The setting of the minimiser theorem for the constants of a density

* `DensityConstants.minimiserSetting`: the tests of constants of densities are in the setting of `thm:minimiser` (`HistoryTests.MinimiserSetting`).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The setting of `thm:minimiser` for constants of densities**: if the theorem holds at the numbers of the constants, only `M_c ≤ M₂` (Core `def:parameters`) is to
be asked, since `M_c ≥ L R₂ M₁` is a condition of the constants. -/
theorem DensityConstants.minimiserSetting (c : DensityConstants C G) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (h : c.eMc ≤ C.eM₂) :
    c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc where
  isMinimalOrbit := hK
  L_eq := rfl
  eMc_le_mT := c.heMc
  cubeTest_eq := c.cubeTest_eq_cubeTestParams
  R₂_mul_M₁_le := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans c.L_mul_R₂_mul_M₁_le
  eMc_le_eM₂ := h

end CoreLean.WilsonLoop
