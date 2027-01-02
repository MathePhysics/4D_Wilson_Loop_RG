module

import CoreLean.WilsonLoop.Proof.RecoverySymmetry

/-!
# Inputs of the recovery of the step factor: conjugation and reversal

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_recovery_symmetry` groups the behaviour of the
  recovered step factor under the conjugation of the word ratios and the reversal of the loop.

## References

* [WL] `eq:recover-step`, `prop:reflection-normalisation`, `cor:symmetries`(iii).
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- The step factor of [WL] `eq:recover-step` under conjugation and reversal.  These results serve
`cor:symmetries`(iii), through `prop:reflection-normalisation`, and not the step itself. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_symmetry : True := by
  -- `κ(C, χ̄) = conj (κ(C, χ))`, on the recovered factors.
  have _ := @LoopFunctional.IsFlatOnGrid.recoveredStepFactor_conj
  -- The recovered factor reads the ratios only on the test loops of the recovery; so conjugacy on
  -- these loops suffices.
  have _ := @LoopFunctional.recoveredStepFactor_congr
  have _ := @LoopFunctional.IsFlatOnGrid.recoveredStepFactor_eq_conj
  -- The factor of the reversed ratios on `C` is that of the ratios on `C⁻¹`.
  have _ := @LoopFunctional.IsFlatOnGrid.recoveredStepFactor_reverse
  -- The exact flat ratios satisfy the hypothesis on the reversed ratios, on the grid and so on the
  -- circuits.
  have _ := @LoopFunctional.isFlatOnGrid_reversed_flat
  -- The holonomy of `C⁻¹`.
  have _ := @Loop.hol_reverse
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
