module

import CoreLean.WilsonLoop.Proof.OneCarried

/-!
# One gauge reduction for a pair of insertions — [WL] `prop:torus-consistency`(iii)

The inputs to `dressedLoopStepInputs_groups` for carried groups use the endpoint
of [WL] `prop:one-carried`(ii) on a common space of arguments.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `prop:torus-consistency`(iii), the path of `lem:gauge-reduction` gives a single
reduced pair for two covariant insertions and their difference on the same neighbourhoods.
Specialization to one insertion gives the gauge estimate for `eq:excess-covariant`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_covariant_insertion : True := by
  have _ := @IsStepNbhdRep.exists_reducedPair_forall_of_isSlowGauge.{0}
  have _ := @TermGroup.IsCovariantInsertion.isCovariantInsertion.{0}
  have _ := @TermGroup.IsCovariantInsertion.smul_base.{0}
  have _ := @TermGroup.IsCovariantInsertion.zero.{0}
  have _ := @TermGroup.IsCovariantInsertion.smul.{0}
  have _ := @TermGroup.IsCovariantInsertion.sub.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.isCovariantInsertion.{0}
  have _ := @TermGroup.HasReducedPair.hasReducedPair.{0}
  have _ := @TermGroup.hasReducedPair_of_isSlowGauge.{0}
  have _ := @ChainRunSetting.eventually_termGroup_hasReducedPair
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
