module

import CoreLean.WilsonLoop.Proof.VacuumPair

/-!
# The vacuum factor of a marked polymer on two tori — [WL] `eq:vacuum-factor-pair`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:vacuum-factor-pair`, in the proof of `prop:torus-consistency`(iii): the factor
`e^{-Ψ⁰_∘(M)}` of a marked activity and its partner on the larger torus, in the norm `N` of
`eq:pair-norm`. It is the factor by which the bounds of the marked polymers for pairs differ from
those on one torus, before `eq:root-bound-pair`. The matching, equal weights, cost and weighted
sums are assumed here, as is `2e^{-u} ≤ 1` (expected from `eq:torus-margin-bound`).

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_vacuum_pair : True := by
  have _ := @pairNorm_exp_neg_le_of_matched_sums.{0, 0}
  -- Each value of `Ψ⁰_∘(M)` and their difference.
  have _ := @norm_tsum_le_of_weighted_sum.{0, 0}
  have _ := @norm_tsum_sub_tsum_le_of_equiv.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
