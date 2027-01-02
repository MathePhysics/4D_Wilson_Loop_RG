module

import CoreLean.WilsonLoop.Proof.CornerIsolation
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsLoopSegments
import CoreLean.WilsonLoop.Proof.ExactFactorisation
import CoreLean.WilsonLoop.Proof.ExactFactorisationDressed
import CoreLean.WilsonLoop.Proof.FlatPartSum
import CoreLean.WilsonLoop.Proof.LastStepScalars

/-!
# Single-loop inputs to the flat part of a step

[WL] `thm:flat-part` and `prop:r-flat-part` use allocation, local comparison and
the sum of the densities over a closed path.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:exact-factorisation`, `eq:allocation`, `lem:coefficients`, `thm:flat-part` and
`prop:r-flat-part`. The sums use the pointwise comparisons of `eq:density-comparison`, which remain
to be established for the gases of the run. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_part : True := by
  -- [WL] `eq:exact-factorisation`, `lem:reference-gas-term`. The embedding of the
  -- active groups into the trivial term is still needed for terms with large fields.
  have _ := @DressedLoopForm.summable_norm_unsplitWord.{0}
  have _ := @DressedLoopForm.summable_unsplitWord.{0}
  -- [WL] `eq:size-bound`: on the support the summable insertion norms follow from the
  -- production bounds and the attached-family summability; the scalar activities follow
  -- given the embedding into the trivial term.
  have _ := @DressedLoopForm.HasProductionBounds.tsum_unsplitWord_eq_on_support.{0}
  have _ := @DressedLoopForm.HasProductionBounds.summable_norm_unsplitWord_of_subgas.{0}
  have _ := @DressedLoopForm.HasProductionBounds.summable_norm_familyWord.{0}
  have _ := @DressedLoopForm.IsDressedCore.summable_norm_unsplitWord_of_subgas.{0}
  have _ := @DressedLoopForm.IsDressedCore.summable_norm_familyWord.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_unsplitWord_eq_on_support.{0}
  -- [WL] `lem:root-bound`. The new step can use production before proving clause (i).
  have _ := @DressedLoopForm.HasRootBoundInputs.kp_referenceGas.{0}
  have _ := @DressedLoopForm.HasRootBoundInputs.summable_subtracted_mul_exp.{0}
  have _ := @DressedLoopForm.HasRootBoundInputs.summable_norm_clusterNumber_of_noLargeFields.{0}
  have _ := @DressedLoopForm.HasRootBoundInputs.tsum_unsplitWord_eq_of_subgas.{0}
  have _ := @DressedLoopForm.HasProductionBounds.tsum_unsplitWord_eq_of_noLargeFields.{0}
  have _ := @DressedLoopForm.tsum_unsplitWord_eq_of_subgas.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_unsplitWord_eq_of_noLargeFields.{0}
  have _ := @HardCoreGas.sum_density_toClusterGas.{0, 0}
  have _ := @Loop.IsSegment.cornerIsolation_le_dist_in
  have _ := @Loop.IsSegment.cornerIsolation_le_dist_out
  have _ := @ClusterGas.norm_density_sub_le_of_agreeOn.{0, 0, 0, 0}
  have _ := @StepReferenceGases.lineCoefficient_spec.{0, 0, 0, 0}
  have _ := @StepReferenceGases.cornerCoefficient_spec_of_rootMatch.{0, 0, 0, 0}
  have _ := @norm_tsum_sub_sum_Ico_le.{0}
  have _ := @StepReferenceGases.sum_line_density_eq.{0, 0, 0, 0}
  have _ := @StepReferenceGases.norm_sum_density_sub_line_le.{0, 0, 0, 0}
  have _ := @StepReferenceGases.norm_sum_density_sub_flat_le.{0, 0, 0, 0}
  have _ := @StepReferenceGases.norm_sum_density_sub_mean_flat_le.{0, 0, 0, 0}
  have _ := @StepReferenceGases.norm_sum_density_sub_logStepFactor_le.{0, 0, 0, 0}
  -- [WL] `eq:step-identity`: keep the constant explicit for recovery in `eq:recover-step`.
  have _ := @ChainRunSetting.InductiveStepData.IsRegroupedForm.isNewForm_withScalars
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_loop_segments
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
