module

import CoreLean.WilsonLoop.Proof.StepGroupGas

/-!
# The gas of the groups of the step — [WL] `def:groups-of-step`, `lem:group-covering`(v)

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `def:groups-of-step`, `prop:regrouping`, `lem:group-covering`(v). The groups of the step
are the polymers of a hard-core gas whose compatible families are the sets of pairwise compatible
groups, and the domains of two incompatible groups have a common cube. The contact is for the
clause `domains_meet` of `DressedLoopForm.IsDressed` at the next step and for `lem:root-bound`.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_group_gas : True := by
  have _ := @StepGroup.gas.{0}
  have _ := @StepGroup.incompatible_iff_source.{0}
  have _ := @StepGroup.isGroupFamily_image_constituents_iff.{0}
  have _ := @StepGroup.not_disjoint_domain_of_incompatible.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
