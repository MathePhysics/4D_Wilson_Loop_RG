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
those on one torus, before `eq:root-bound-pair`. The matched clusters, the cost of the others and
the weighted sums over the clusters incompatible with `M` are hypotheses of these results.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_vacuum_pair : True := by
  have _ := @pairNorm_exp_neg_le_of_matched_sums.{0, 0}
  -- The difference of the two values of `Ψ⁰_∘(M)` alone.
  have _ := @norm_tsum_sub_tsum_le_of_matched.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
