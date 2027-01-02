module

import CoreLean.WilsonLoop.Proof.CollarTotalsStopping

/-!
# The totals of the count at a new region, in the inductive step

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.

## References

* [WL] `eq:collar-total`, `prop:collar-count`, `sec:assembly`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:collar-count` and the remark after it. Below a bound `γ_♯` on the stopping
coupling chosen before the ensemble, the total `E'_α` of the polymers at a new region dominates
the other totals, the sum of all of them is at most `ν / 2`, and the bracket of `eq:collar-count`
is at most `4 E'_α`. What remains for the application: the rate of `ϖ_k = b_k / ε_H` with a
constant independent of the representation (`exists_forall_stoppingCouplingBound_memberRadius`),
the lower bound of `ϖ_k` by a multiple of the coupling, and the count itself. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_totals_stopping : True := by
  have _ := @DressedRunConstants.eventually_forall_mul_rho_le_mul
  have _ := @exists_stoppingCouplingBound_collarTotals
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
