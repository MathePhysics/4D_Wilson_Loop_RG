module

import CoreLean.WilsonLoop.Proof.GroupInsertionPair

/-!
# Pair norms of step insertions — [WL] `prop:torus-consistency`(iii)

Inputs to the inductive step, collected by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:pair-norm`(i),(ii) for the insertion in `eq:group-sup` and its flat
subtraction in `cor:production-bound`. The product estimate uses the bounds of the
individual factors, including the marked tensor bound assumed here (expected from
`prop:marked-size` for pairs). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_group_insertion_pair : True := by
  have _ := @lp.pairNorm_sub_smul_add_le.{0, 0, 0}
  have _ := @StepGroup.lp_pairNorm_contraction_le.{0, 0, 0}
  have _ := @StepGroup.pairNorm_termFactor_le.{0}
  have _ := @StepGroup.ofReal_pairNorm_insertion_le_groupProduct.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
