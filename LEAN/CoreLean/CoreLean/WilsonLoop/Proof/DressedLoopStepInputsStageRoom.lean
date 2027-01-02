module

import CoreLean.WilsonLoop.Proof.StageChainRoomHistory

/-!
# Inputs of the summed loop — Core `thm:r-operation`(i), `prop:preparatory-tests`, `prop:last-tests`

Inputs of `TubeSetting.exists_isStageChainRoom_historyDensity` (have-attachments), on which the
masses of the terms after the operation rest: the stages of the operation have room along a history,
for the numbers `IsStageRoomNumbers` of the run. The group is cited in
`exists_isFullyDressedLoop_newLoop_inputs_retained_operation_law`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Core `prop:preparatory-tests`(i), (vi), `prop:last-tests`, `lem:stage-coordinates`(i), (ii).
The last stage has room with the constant `3/2 a_⋆` at some data which are `V` off the box, for old
data near `1` and couplings which are small after `a_⋆` is chosen. Room with the constant `3/2 a_⋆`
at the stage `m + 1` and `χ'_j ≠ 0` give room with the same constant at the stage `m`; so every
stage has room along the chain of the stages at a point with small coordinates (in particular the
coordinates zero), if the last stage has. The fields near `1` at which the chain will be read are
not a null set (`lem:r-term`, `def:density`(iv)). So the stages have room along a history, for
numbers of the run which exist for all small `γ` (`sec:constants`, `eq:a-star`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_stage_room : True := by
  -- The data and the regularity of a sequence, from those of the sequence grown from it.
  have _ := @DomainSeq.IsGrowthAt.dataPlaqField_apply_eq
  have _ := @DomainSeq.IsGrowthAt.isRegularData_of_grown
  -- The room of one stage.
  have _ := @Label.IsSmallOld.HasStageRoomAt.mono
  have _ := @Label.IsSmallOld.hasStageRoomAt_congr
  have _ := @Label.IsSmallOld.HasStageRoomAt.stageFactor_ne_zero
  have _ := @Label.IsSmallOld.isRegularData_stageLocalData_of_stageNext
  -- The step from the stage `m + 1` to the stage `m`.
  have _ := @MinimiserConstants.IsStageRoomStepConstants.mono
  have _ := @MinimiserConstants.IsPreparatoryConstants.exists_isStageRoomStepConstants
  -- The chain of the stages at small coordinates, and at the coordinates zero.
  have _ := @Label.IsSmallOld.isStageChainRoom_of_norm_coord_le
  have _ := @Label.IsSmallOld.isStageChainRoom_of_coord_eq_zero
  -- The old data near `1`, and the bonds of the box which no stage writes.
  have _ := @Label.isOldDataNear_one
  have _ := @Label.IsOldDataNear.mono
  have _ := @Label.IsSmallOld.disjoint_bondCells_Z_of_notMem_stageChainIndex
  have _ := @Label.IsSmallOld.stageLocalData_eq_of_forall_boxBonds
  -- The data `D_h` and the test `χ_{h,1/2}` at old data near `1`.
  have _ := @Label.IsSmallOld.exists_isRegularData_boxHalfData
  have _ := @Label.IsSmallOld.LastStageNear.softChi_boxHalfTest_ne_zero
  -- The data at which the last stage has room, and their reference field.
  have _ := @Label.IsSmallOld.lastStageRoomData_apply_of_mem
  have _ := @Label.IsSmallOld.lastStageRoomData_apply_self
  have _ := @HasSupportMovedMinimiser.exists_lastStageFields_lastStageRoomData
  -- The room of the last stage.
  have _ := @MinimiserConstants.TwoMinimisersComparison.exists_hasStageRoomAt
  have _ := @MinimiserConstants.IsLastStageRoomConstants.mono
  have _ := @MinimiserConstants.eventually_exists_isLastStageRoomConstants
  -- The measures of the components of `ϱ^h_n` charge the fields near `1`, at which the stages have
  -- room, and the relic regions of a treated component lie in `Z_h`.
  have _ := @chargesNearOne_historyForm
  have _ := @relic_subset_Z_oldOrder
  have _ := @CoreTerm.NearOneOn.data_le_of_relics_subset
  -- The numbers of the run at which the stages have room, for all small `γ`.
  have _ := @Label.IsSmallOld.hasStageRoomAt_congr_of_eqOn
  have _ := @MinimiserConstants.eventually_hasStageRoomThresholds
  have _ := @PreCouplingConstants.exists_eventually_isStageRoomNumbers
  have _ := @IsStageRoomNumbers.passesStageRoom
  have _ := @IsStageRoomNumbers.exists_forall_hasStageRoomAt_depth
  -- The stages have room along a history.
  have _ := @MinimiserConstants.IsStageNumbers.exists_isStageChainRoom_of_hasStageRoomAt
  have _ := @DensityTerm.ComponentForm.HaarBlock.exists_measurableSet_restMeasure_ne_zero
  have _ := @exists_isStageChainRoom_historyDensity
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
