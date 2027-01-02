module

import CoreLean.WilsonLoop.Proof.RecoveryLogBounds
import CoreLean.WilsonLoop.Proof.RecoveryOfGases
import CoreLean.WilsonLoop.Proof.RecoveryRunConstants
import CoreLean.WilsonLoop.Proof.RecoverySamples

/-!
# Inputs of the recovery of the step factor: the principal logarithms and the flat form

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_recovery_logs` groups the two conditions under which
  the logarithms of the recovery are principal, and the two hypotheses of the recovery on the grid
  and along dilations.

## References

* [WL] `eq:recover-step`, `eq:flat-remainder`, `eq:r-flat-remainder`, `lem:coefficients`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs of [WL] `eq:recover-step`: the conditions `norm_circuitValue_lt` and `abs_im_lt` of
`LoopFunctional.IsFlatFactorisation`, from bounds of the form of `eq:flat-remainder`,
`eq:r-flat-remainder` and `lem:coefficients`(i), and the corner isolation and the chord–arc constant
of the winding circuits.  With them, `LoopFunctional.IsFlatOnGrid` and
`LoopFunctional.IsFlatOnDilations` from exponential identities, the two flat remainders, the limit
on each fixed square and the control of the line gases, which are assumed there.  At the run
constants the grid result derives both smallness conditions for sufficiently small reference
coupling, assuming the constant of `eq:operation-root` is nonnegative and nondecreasing in
`c_𝒞` as in `app:constants`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_logs : True := by
  -- "Its isolation is one eighth of its length."
  have _ := @Loop.cornerIsolation_axis
  -- The chord–arc constant of the circuits, for their admissibility (`lem:chord-arc`).
  have _ := @Loop.chordArcLE_axis
  -- `|E_m| < π / (L + 1)` on the winding circuits, uniformly in `m`.
  have _ := @LoopFunctional.norm_circuitValue_lt_of_bound.{0}
  have _ := @LoopFunctional.norm_circuitValue_lt_of_flatRemainder
  -- The exponent `d (S_μ + S_ν)` of the square ratios.
  have _ := @LoopFunctional.abs_im_axisSum_lt_of_bound
  have _ := @LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled.{0, 0, 0, 0, 0, 0}
  -- The factorisation on the sampled squares and the circuits, and along dilations.
  have _ := @LoopFunctional.isFlatOnGrid_of_gases.{0, 0, 0, 0, 0, 0}
  -- Both smallness conditions at the steps with `ĝ_{j+1} ≤ γ_♯(c_𝒞)`.
  have _ := @PreCouplingConstants.exists_stoppingCouplingBound_isFlatOnGrid.{0, 0, 0, 0, 0, 0}
  have _ := @LoopFunctional.isFlatOnDilations_of_flatRemainder
  -- [WL] `eq:recover-step` for `def:construction` requires `HasFlatSamples` for each word ratio,
  -- including the Cauchy condition along the covers of each fixed sampled square.
  have _ := @LoopFunctional.HasFlatSamples.exists_isFlatOnGrid_and_isFlatOnDilations
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
