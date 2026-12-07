import CoreLean.WilsonLoop.Core.AverageCovariance
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.AveragePlaquettes
import CoreLean.WilsonLoop.Core.BlockAverageLocality
import CoreLean.WilsonLoop.Core.BlockAverageNearOne
import CoreLean.WilsonLoop.Core.BondLoops
import CoreLean.WilsonLoop.Core.FieldAverageDomain
import CoreLean.WilsonLoop.Core.FieldAverageLocality
import CoreLean.WilsonLoop.Core.LocalAverages
import CoreLean.WilsonLoop.Core.StraightAverages

/-!
# Axiom guards: the averages of the Core (`Core/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/Core/` on the
averages: the block averages and their iterates (`M^j`), their domains for fields with small
plaquettes and the domains read by the constraints of the layers, the plaquettes of the averages
of a regular field, the averages of a straight extension, the locality and gauge covariance of
the averages, the loops of a bond in a set (`Core/BondLoops.lean`), and the bounds of the
average of a field near the trivial field.  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.AverageCovariance` -/

/--
info: 'CoreLean.WilsonLoop.averagePow_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_gauge

/--
info: 'CoreLean.WilsonLoop.blockAverage_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockAverage_gauge

/--
info: 'CoreLean.WilsonLoop.gauge_mem_fineAvgDomainOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gauge_mem_fineAvgDomainOn_iff

/--
info: 'CoreLean.WilsonLoop.gauge_mem_layerAvgDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gauge_mem_layerAvgDomain_iff

/-! ### `Core.AverageDomain` -/

/--
info: 'CoreLean.RelativeAverage.loopsIn_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.loopsIn_of_plaqBoundHS

/--
info: 'CoreLean.RelativeAverage.loopsGood_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.loopsGood_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.Scales.avgLoopsAt_of_plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.avgLoopsAt_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.sqrt_mul_le_of_le_avgDomainConst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sqrt_mul_le_of_le_avgDomainConst

/--
info: 'CoreLean.WilsonLoop.avgDomainConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgDomainConst_pos

/--
info: 'CoreLean.WilsonLoop.sqrt_mul_eight_mul_le_of_le_avgDomainConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sqrt_mul_eight_mul_le_of_le_avgDomainConst

/--
info: 'CoreLean.WilsonLoop.Scales.centre_cells_zero_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_cells_zero_cast

/--
info: 'CoreLean.WilsonLoop.Scales.plaqBoundHS_cast_blockPair_of_plaqDev_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqBoundHS_cast_blockPair_of_plaqDev_le

/--
info: 'CoreLean.BlockHolonomies.PlaqBoundHS.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockHolonomies.PlaqBoundHS.mono

/--
info: 'CoreLean.WilsonLoop.blockIdx_of_mem_regB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_of_mem_regB

/--
info: 'CoreLean.BlockHolonomies.mem_regB_cast_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockHolonomies.mem_regB_cast_iff

/--
info: 'CoreLean.Config.avgLoopsAt_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsAt_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.GField.avgLoopsAt_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.avgLoopsAt_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.Scales.plaqBoundHS_of_forall_centre_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqBoundHS_of_forall_centre_mem

/--
info: 'CoreLean.WilsonLoop.plaqDev_le_of_restrict_mem_regularFields_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_le_of_restrict_mem_regularFields_univ

/-! ### `Core.AveragePlaquettes` -/

/--
info: 'CoreLean.WilsonLoop.plaqDev_blockAverage_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_blockAverage_le

/--
info: 'CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_succ_le

/--
info: 'CoreLean.WilsonLoop.regAvgSmallConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.regAvgSmallConst_pos

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_le_pow

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_cells

/--
info: 'CoreLean.WilsonLoop.extend_mem_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.extend_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.DomainSeq.plaqBoundHS_fieldAverage_blockPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.plaqBoundHS_fieldAverage_blockPair

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_le

/--
info: 'CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le_of_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le_of_cells

/--
info: 'CoreLean.WilsonLoop.regAvgSmallConstMin_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.regAvgSmallConstMin_pos

/--
info: 'CoreLean.WilsonLoop.le_regAvgSmallConst_of_two_mul_le_regAvgSmallConstMin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_regAvgSmallConst_of_two_mul_le_regAvgSmallConstMin

/--
info: 'CoreLean.WilsonLoop.le_of_le_regAvgSmallConstMin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_of_le_regAvgSmallConstMin

/--
info: 'CoreLean.WilsonLoop.two_mul_regAvgSmallConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.two_mul_regAvgSmallConst_pos

/-! ### `Core.BlockAverageLocality` -/

/--
info: 'CoreLean.WilsonLoop.isClosed_avgDomain_and_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_avgDomain_and_continuousOn

/--
info: 'CoreLean.WilsonLoop.continuousOn_blockAverage_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_blockAverage_apply

/--
info: 'CoreLean.WilsonLoop.isClosed_inter_avgLoopsAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_inter_avgLoopsAt

/--
info: 'CoreLean.Config.avgLoopsAt_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsAt_cast_iff

/--
info: 'CoreLean.WilsonLoop.blockPair_cast_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_cast_iff

/--
info: 'CoreLean.Config.AvgLoopsLtAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.AvgLoopsLtAt

/--
info: 'CoreLean.Config.AvgLoopsLtAt.avgLoopsAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.AvgLoopsLtAt.avgLoopsAt

/--
info: 'CoreLean.Config.AvgLoopsLtAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.AvgLoopsLtAt.mono

/--
info: 'CoreLean.Config.AvgLoopsAt.avgLoopsLtAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.AvgLoopsAt.avgLoopsLtAt

/--
info: 'CoreLean.Config.avgLoopsLtAt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsLtAt_one

/--
info: 'CoreLean.Config.eventually_avgLoopsLtAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.eventually_avgLoopsLtAt

/--
info: 'CoreLean.WilsonLoop.blockPair_of_mem_lpathZ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_of_mem_lpathZ

/--
info: 'CoreLean.WilsonLoop.length_lpathZ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.length_lpathZ_le

/--
info: 'CoreLean.WilsonLoop.blockPair_ofs_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_ofs_single

/--
info: 'CoreLean.WilsonLoop.blockPair_scaleSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_scaleSite

/--
info: 'CoreLean.Config.avgLoopsLtAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsLtAt_congr

/--
info: 'CoreLean.Config.hol_lpathZ_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.hol_lpathZ_congr

/--
info: 'CoreLean.Config.forall_hol_lpathZ_iff_loopsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.forall_hol_lpathZ_iff_loopsIn

/--
info: 'CoreLean.Config.avgLoopsAt_iff_loopsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsAt_iff_loopsIn

/--
info: 'CoreLean.Config.avgLoopsLtAt_iff_loopsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsLtAt_iff_loopsIn

/-! ### `Core.BlockAverageNearOne` -/

/--
info: 'CoreLean.Average.sum_norm_wt_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.sum_norm_wt_le_one

/--
info: 'CoreLean.Average.norm_beta_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.norm_beta_le

/--
info: 'CoreLean.Average.norm_avg_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.norm_avg_sub_one_le

/--
info: 'CoreLean.Config.norm_blockAverage_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.norm_blockAverage_sub_one_le

/--
info: 'CoreLean.Average.norm_wsum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.norm_wsum_le

/-! ### `Core.BondLoops` -/

/--
info: 'CoreLean.RelativeAverage.LoopsIn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.LoopsIn.mono

/--
info: 'CoreLean.RelativeAverage.loopsIn_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.loopsIn_true

/--
info: 'CoreLean.RelativeAverage.LoopsIn.avgG_eq_avgM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.LoopsIn.avgG_eq_avgM

/--
info: 'CoreLean.RelativeAverage.loopsIn_iff_loopsGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.loopsIn_iff_loopsGood

/--
info: 'CoreLean.RelativeAverage.LoopsIn.loopsGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.LoopsIn.loopsGood

/-! ### `Core.FieldAverageDomain` -/

/--
info: 'CoreLean.WilsonLoop.fieldAverage_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_succ

/--
info: 'CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn

/--
info: 'CoreLean.WilsonLoop.isClosed_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.continuousOn_fieldAverage_bondCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_fieldAverage_bondCells

/--
info: 'CoreLean.WilsonLoop.fineAvgDomainOn_subset_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fineAvgDomainOn_subset_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.layerAvgDomain_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerAvgDomain_anti

/--
info: 'CoreLean.WilsonLoop.fineAvgDomainOn_subset_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fineAvgDomainOn_subset_of_subset

/--
info: 'CoreLean.WilsonLoop.Scales.centre_natCast_val_mem_of_blockIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_natCast_val_mem_of_blockIdx

/-! ### `Core.FieldAverageLocality` -/

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_congr

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_congr_of_bondCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_congr_of_bondCells

/-! ### `Core.LocalAverages` -/

/--
info: 'CoreLean.WilsonLoop.avgG_scaleSite_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgG_scaleSite_congr

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_apply_congr

/--
info: 'CoreLean.WilsonLoop.Scales.centre_cast_mem_of_blockPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_cast_mem_of_blockPair

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.mem_fieldsWithData_iff_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fieldsWithData_iff_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.mem_constraintSet_iff_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_constraintSet_iff_Mpow_LogM

/--
info: 'CoreLean.AverageHolo.avgG_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.avgG_congr

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.mem_constraintSet_iff_Mpow_LogM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.mem_constraintSet_iff_Mpow_LogM

/--
info: 'CoreLean.Config.blockAverage_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.blockAverage_congr

/--
info: 'CoreLean.WilsonLoop.stepAverage_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.stepAverage_apply_congr

/--
info: 'CoreLean.MultiscaleAverages.IsBlockCone.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.IsBlockCone.mono

/--
info: 'CoreLean.MultiscaleAverages.Mpow_LogM_apply_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_LogM_apply_of_cone

/--
info: 'CoreLean.MultiscaleAverages.Mpow_apply_congr_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_apply_congr_of_cone

/--
info: 'CoreLean.Config.blockAverage_mem_of_mem_blockPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.blockAverage_mem_of_mem_blockPair

/-! ### `Core.StraightAverages` -/

/--
info: 'CoreLean.WilsonLoop.averagePow_gridExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_gridExt

/--
info: 'CoreLean.WilsonLoop.cubeData_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeData_self

/--
info: 'CoreLean.WilsonLoop.cubeData_eq_gridExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeData_eq_gridExt

/--
info: 'CoreLean.WilsonLoop.straightExt_mem_fineAvgDomainOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.straightExt_mem_fineAvgDomainOn

/--
info: 'CoreLean.WilsonLoop.straightExt_mem_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.straightExt_mem_layerAvgDomain
