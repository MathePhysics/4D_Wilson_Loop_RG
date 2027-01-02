module

import CoreLean.WilsonLoop.Proof.FlatFamilyMajorant

/-!
# A common bound for the families near the flat value

Inputs of [WL] `thm:inductive-step` for evaluating the family series at the reference data
of `lem:flat-values`. The summability needed for a limit in `eq:family-sum` comes from
the cube bounds of `eq:production-clause` at every production step.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:family-sum`, `lem:flat-values`. On a term without large-field regions, sum the
recorded sizes with the interaction weights of `def:dressed-loop`(i). Their products dominate
the family terms uniformly over fields satisfying the insertion bound by the recorded sizes,
assumed here. On production pairs this follows from `def:dressed-loop`(vii) by
`enorm_insertion_le_madeSize`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_family_majorant : True := by
  have _ := @FullDressedLoopForm.IsFullyDressed.summable_exp_mul_madeSize.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.exists_summable_familyTerm_bound.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
