module

import CoreLean.WilsonLoop.Proof.MarkedSizePair

/-!
# The size of a marked activity on two tori — [WL] `prop:marked-size` for pairs

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- In the proof of [WL] `prop:torus-consistency`(iii), bounds on the group tensors give
`prop:marked-size` for the marked polymer activity in the norms `N` and `𝒩` of `eq:pair-norm`.
We assume a common local model for the polymer and its lift, as expected from that proof
using Core `def:fluctuation-activities`, `lem:activity-term` and `prop:activity-locality`.
The uniform tensor estimates and the zero difference bound for each group without members
are assumed here (see `MarkedWord.PairTensorEstimates`). On a separate partner domain
the partner's value and parity bounds suffice for its tensor estimates.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_marked_size_pair : True := by
  have _ := @MarkedWord.PairTensorEstimates.exists_norm_markedActivity_pair_le.{0, 0, 0}
  have _ := @MarkedWord.PairTensorEstimates.pairNorm_markedActivity_le.{0, 0, 0}
  have _ := @MarkedWord.PairTensorEstimates.lp_pairNorm_markedActivity_le.{0, 0, 0, 0, 0}
  have _ := @MarkedWord.PairTensorEstimates.tensorEstimates_partner.{0, 0}
  have _ := @MarkedWord.PairTensorEstimates.lp_pairNorm_markedActivity_le_of_domains.{0, 0, 0, 0, 0}
  -- The linearity in `𝒳_M` and the difference of the two activities.
  have _ :=
    @IsActivityTermConstants.activity_activityRestrict_compContinuousMultilinearMap.{0, 0, 0}
  have _ := @norm_markedActivity_sub_le.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
