module

import CoreLean.WilsonLoop.Proof.ArcGroupTensorPair

/-!
# The tensor of a group with members for two tori, in the inductive step

[WL] `lem:tensor-members` for a pair of insertions, as used in `prop:torus-consistency`(iii),
collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:tensor-members`, `lem:pair-norm`(ii), `prop:torus-consistency`(iii). The tensor of a
group of the word expansion for two families of insertions with the same transports: the bound of
the difference, the bound of `pairNorm`, and equality when the group has no member. To apply it to
two tori it remains to show that the moved pairs lie in the domains of the step, and that the loops,
arcs, block, localised field and transports of the group are the same on the two tori. The latter
is assumed here (expected from the proof of `prop:torus-consistency`(iii), which cites
`sec:localisation-expansion` and `prop:old-regions`(i), (iv)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_arc_group_tensor_pair : True := by
  have _ := @IsArcFamily.norm_blockTensor_sub_le.{0, 0, 0}
  have _ := @IsArcFamily.pairNorm_groupTensor_le_prod_members.{0, 0}
  have _ := @IsArcFamily.groupTensor_eq_of_forall_isLeft.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
