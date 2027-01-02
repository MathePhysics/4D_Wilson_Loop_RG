module

import CoreLean.WilsonLoop.Proof.ConstructionLateChoices
import CoreLean.WilsonLoop.Proof.ConstructionRateInterval
import CoreLean.WilsonLoop.Proof.ConstructionRadius
import CoreLean.WilsonLoop.Proof.ConstructionRecursion
import CoreLean.WilsonLoop.Proof.RecoveryRunConstants
import CoreLean.WilsonLoop.Proof.RecoverySmallness

/-!
# Inputs of the recovery of the step factor: the logarithms at small coupling

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.

## References

* [WL] `lem:coefficients`, `prop:r-flat-part`, `eq:operation-root`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:recover-step`, and the paragraphs before it: the two numbers which bound the exponents
of the square ratios and of the winding circuits are below `π` and `π / (L + 1)` at the steps of
every history whose reference coupling is below a threshold depending on the constants, and below
one bound `γ_♯(c_𝒞)` when the constants are nondecreasing in `c_𝒞`.  For constants independent of
the representation they are so at all the steps for small `γ`.  For a monotone family of run
constants, only the monotonicity of the constant of `eq:operation-root` remains to be supplied
for these two inequalities. The gas and remainder bounds are assumed in the application to the
grid (`lem:root-bound`, `eq:operation-root`, `eq:flat-remainder`, `eq:r-flat-remainder`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_smallness : True := by
  -- [WL] `app:conditions`, stage 3. Before choosing the window bound in `def:construction`,
  -- ensure both rate bounds and the block exponent threshold throughout the rate interval.
  have _ := @WLThresholds.exists_rate_interval
  -- `d = L⁴ M R_j ≤ L⁵ M R_{j+1}`.
  have _ := @squareUnit_succ_le
  -- [WL] `app:constants`, stages 3 and 4. For `def:construction` it remains to bound
  -- both regular-term radii below by the reciprocal of `L^(L^(m / 2))`.
  have _ := @WLThresholds.eventually_radius_le
  have _ := @PreCouplingConstants.eventually_ref_recovery_log_bounds
  -- [WL] `app:conditions`, stage 3. For `def:construction` the smaller regular radius
  -- must satisfy `exp (-2κ) S' ≤ 1/2` of Supplement `lem:two-run-recursion` once
  -- `κ ≥ m log L` and both radii are at least `L^(-L^⌊m/2⌋)` for large `m`.
  have _ := @eventually_exp_mul_twoRunSum_le
  have _ := @PreCouplingConstants.exists_stoppingCouplingBound_recovery_log_bounds
  -- [WL] `app:constants` supplies `P`, `c` and `U = C_{S'}` through the monotone run constants.
  have _ := @PreCouplingConstants.exists_stoppingCouplingBound_recovery_log_bounds_of_runConstants
  have _ := @PreCouplingConstants.eventually_recovery_log_bounds
  -- [WL] `def:construction`, `app:constants`: meet the stage 6 thresholds and the plaquette
  -- bound on `a_⋆` with the same constants that supply the history runs and step samples.
  have _ := @ZeroCouplingSetting.HasLateChoices.exists_admits
  -- The stage 0 inequalities and the positive error allowance which the construction also asks.
  have _ := @ZeroCouplingSetting.IsLateChoice.isStageZero
  have _ := @ZeroCouplingSetting.IsLateChoice.δ_pos
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
