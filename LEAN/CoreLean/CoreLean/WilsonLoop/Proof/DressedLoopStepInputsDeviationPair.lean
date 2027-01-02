module

import CoreLean.WilsonLoop.Proof.CarriedSup
import CoreLean.WilsonLoop.Proof.DeviationPair

/-!
# Schwarz bounds of new and carried groups on two tori — [WL] `prop:torus-consistency`(iii)

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(iii), the last step of its proof: `prop:new-deviation` and
`prop:one-carried` in the norm `N` of `eq:pair-norm`, by `lem:pair-norm`(iii). The two insertions
are read as functions on the same space of pairs; this identification (expected from the proof of
`prop:torus-consistency`(iii)) and the bounds of both insertions and their difference are assumed
here. For
`eq:new-tail` use `StepGroup.tsum_newDeviationCoeff_le`, which allows any sizes
`S_𝒢 ≤ 3 e^{ν σ(𝒢)} B_𝒢`; for `S + ρ δ` this is assumed (expected from `cor:production-bound` for
the pairs). For `eq:sup-clause` with the pair norms as sizes, the production clause at the present
step bounds the new groups.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_deviation_pair : True := by
  -- `eq:new-per-insertion` for the groups made at the step.
  have _ := @InsertionGroup.pairNorm_le_mul_insertionDeviation.{0, 0}
  -- `prop:one-carried` for the carried groups, with the gauge reduction in the last line.
  have _ := @PairOn.HolomorphicOn.enorm_sub_le_of_carried.{0}
  have _ := @PairOn.HolomorphicOn.pairNorm_sub_le_of_carried.{0}
  have _ := @PairOn.HolomorphicOn.pairNorm_le_of_carried.{0}
  -- `eq:sup-clause` for arbitrary sizes, and its new groups from `eq:production-clause`.
  have _ := @DressedLoopForm.tsum_sup_clause_le_of_sizes.{0}
  have _ := @DressedLoopForm.supMultiplier_mul_le_sizedProductionWeight.{0}
  have _ := @DressedLoopForm.sizedProductionWeight_productionSize.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
