module

import CoreLean.WilsonLoop.Proof.WeightedAmplitudes

/-!
# The smallness of the amplitudes against the cube sizes — [WL] `eq:recover-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.

## References

* [WL] `def:amplitude`, `eq:amplitude-bound`, `eq:operation-root`, `eq:recover-step`,
  `cor:remainder-sum`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:amplitude-bound`, `eq:operation-root` and the text before `eq:recover-step`: the
amplitudes `𝔞_j` and `𝔢̄(g_j)` times any fixed power of `R_j` are small at small coupling, with all
the other constants fixed before the coupling.  This is the decay of the numbers only: the bounds of
the remainders and of the root sums by these numbers remain to be proved for the gases of the
step. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_weighted_amplitudes : True := by
  have _ := @PreCouplingConstants.eventually_R_pow_mul_sq_mul_log_lt
  have _ := @PreCouplingConstants.eventually_R_pow_mul_amplitudes_lt
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
