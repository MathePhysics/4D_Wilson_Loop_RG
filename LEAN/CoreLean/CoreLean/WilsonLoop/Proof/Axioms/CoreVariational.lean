import CoreLean.WilsonLoop.Core.AverageCovariance
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.AveragePlaquettes
import CoreLean.WilsonLoop.Core.BlockAverageLocality
import CoreLean.WilsonLoop.Core.CriticalFields
import CoreLean.WilsonLoop.Core.CubeCollar
import CoreLean.WilsonLoop.Core.CubeProblem
import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.WilsonLoop.Core.FieldAverageDomain
import CoreLean.WilsonLoop.Core.FieldAverageLocality
import CoreLean.WilsonLoop.Core.LocalAverages
import CoreLean.WilsonLoop.Core.MinimalOrbit
import CoreLean.WilsonLoop.Core.MinimiserExistence
import CoreLean.WilsonLoop.Core.RegularFields
import CoreLean.WilsonLoop.Core.StraightAverages
import CoreLean.WilsonLoop.Core.Variational
import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# Axiom guards: averages and variational problems of the Core (`Core/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/Core/` on the
averages (block averages, their domains, locality and covariance), regular and critical fields,
the problem of a cube and its collar, the existence of minimisers and the minimal orbit.  The
guards are grouped by the module which declares the result; each fails the build if the list of
axioms of the declaration changes.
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

/-! ### `Core.CriticalFields` -/

/--
info: 'CoreLean.WilsonLoop.isCritical_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_iff

/--
info: 'CoreLean.WilsonLoop.IsCritical.mem_constraintSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.mem_constraintSet

/--
info: 'CoreLean.WilsonLoop.IsCritical.supportedCriticalField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.supportedCriticalField

/--
info: 'CoreLean.WilsonLoop.isCritical_iff_supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_iff_supported

/--
info: 'CoreLean.WilsonLoop.criticalMarginConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalMarginConst_pos

/--
info: 'CoreLean.WilsonLoop.IsMinimal.isCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsMinimal.isCritical

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.isCritical_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.isCritical_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.IsCritical.of_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.IsCritical.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.mono

/-! ### `Core.CubeCollar` -/

/--
info: 'CoreLean.WilsonLoop.minimalSeq_supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSeq_supportCollar

/--
info: 'CoreLean.WilsonLoop.cubeSeq_supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeSeq_supportCollar

/--
info: 'CoreLean.WilsonLoop.isCritical_cubeSeq_iff_supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_cubeSeq_iff_supported

/--
info: 'CoreLean.WilsonLoop.IsMinimal.isCritical_cubeSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsMinimal.isCritical_cubeSeq

/--
info: 'CoreLean.WilsonLoop.le_of_mul_pow_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_of_mul_pow_le_pow

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit_cubeSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.supported_iff_mem_orbit_cubeSeq

/-! ### `Core.CubeProblem` -/

/--
info: 'CoreLean.WilsonLoop.cubePlaqValue_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubePlaqValue_gauge

/-! ### `Core.CubeTest` -/

/--
info: 'CoreLean.WilsonLoop.cubeTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest

/--
info: 'CoreLean.WilsonLoop.isClosed_cubeGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_cubeGraph

/--
info: 'CoreLean.WilsonLoop.measurable_cubeTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_cubeTest

/--
info: 'CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge

/--
info: 'CoreLean.WilsonLoop.sum_cubeSoftPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_cubeSoftPiece

/--
info: 'CoreLean.WilsonLoop.ae_cubeSoftPiece_passed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ae_cubeSoftPiece_passed

/--
info: 'CoreLean.WilsonLoop.cubeSoftPiece_renorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeSoftPiece_renorm

/--
info: 'CoreLean.WilsonLoop.cubeTestProduct_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTestProduct_mem_Icc

/--
info: 'CoreLean.WilsonLoop.measurable_cubeTestProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_cubeTestProduct

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.testProduct_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.testProduct_mem_Icc

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.measurable_testProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.measurable_testProduct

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
info: 'CoreLean.RelativeAverage.avgM_eq_avgG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.avgM_eq_avgG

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

/-! ### `Core.MinimalOrbit` -/

/--
info: 'CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.exists_cubeTest_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_cubeTest_eq

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.minimiserExists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.minimiserExists

/--
info: 'CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.isCritical_of_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.isCritical_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.CriticalOrbit.minimiserExists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalOrbit.minimiserExists

/--
info: 'CoreLean.WilsonLoop.CriticalOrbit.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalOrbit.mono

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.mono

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_orbit_detGauges_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_orbit_detGauges_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_detGauges

/--
info: 'CoreLean.WilsonLoop.CriticalOrbit.isCritical_iff_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalOrbit.isCritical_iff_mem_orbit

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.isCritical_iff_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.isCritical_iff_mem_orbit

/--
info: 'CoreLean.WilsonLoop.DomainSeq.apply_centre_eq_one_of_mem_detGauges_of_mem_layerBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.apply_centre_eq_one_of_mem_detGauges_of_mem_layerBonds

/-! ### `Core.MinimiserExistence` -/

/--
info: 'CoreLean.WilsonLoop.isClosed_constraintSet_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_constraintSet_inter

/--
info: 'CoreLean.WilsonLoop.exists_isMinimal_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isMinimal_of_nonempty

/--
info: 'CoreLean.WilsonLoop.isCompact_setOf_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCompact_setOf_isMinimal

/--
info: 'CoreLean.WilsonLoop.isClosed_avgDomainOn_inter_fieldsWithData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_avgDomainOn_inter_fieldsWithData

/-! ### `Core.RegularFields` -/

/--
info: 'CoreLean.WilsonLoop.isClosed_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_regularFields

/--
info: 'CoreLean.WilsonLoop.gauge_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gauge_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.SupportField.action_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.action_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_univ

/--
info: 'CoreLean.WilsonLoop.SupportField.current_extend_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.current_extend_congr

/--
info: 'CoreLean.WilsonLoop.SupportField.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.gauge_eq_smul

/--
info: 'CoreLean.WilsonLoop.SupportField.restrict_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.restrict_smul

/--
info: 'CoreLean.WilsonLoop.SupportField.extend_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.extend_smul

/--
info: 'CoreLean.WilsonLoop.regularFields_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.regularFields_mono

/--
info: 'CoreLean.WilsonLoop.monotone_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.monotone_regularFields

/--
info: 'CoreLean.WilsonLoop.curv_mem_lie_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curv_mem_lie_of_isGField

/--
info: 'CoreLean.WilsonLoop.current_mem_lie_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.current_mem_lie_of_isGField

/--
info: 'CoreLean.WilsonLoop.curv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curv_one

/--
info: 'CoreLean.WilsonLoop.current_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.current_one

/--
info: 'CoreLean.WilsonLoop.mem_bondsIn_vadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_bondsIn_vadd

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

/-! ### `Core.Variational` -/

/--
info: 'CoreLean.WilsonLoop.plaqDev_dataPlaqField_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_dataPlaqField_of_subset

/--
info: 'CoreLean.WilsonLoop.IsRegularData.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRegularData.mono

/--
info: 'CoreLean.WilsonLoop.Data.ofZero_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.ofZero_zero

/--
info: 'CoreLean.WilsonLoop.Data.ofZero_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.ofZero_of_ne_zero

/--
info: 'CoreLean.WilsonLoop.Data.background_ofZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.background_ofZero

/--
info: 'CoreLean.WilsonLoop.Data.instBorelSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.instBorelSpace

/--
info: 'CoreLean.WilsonLoop.Data.continuous_background' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.continuous_background

/--
info: 'CoreLean.WilsonLoop.Data.background_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.background_apply

/-! ### `Core.VariationalCovariance` -/

/--
info: 'CoreLean.WilsonLoop.cubeTest_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_gauge

/--
info: 'CoreLean.WilsonLoop.isMinimal_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_gauge_iff

/--
info: 'CoreLean.WilsonLoop.Data.gauge_apply_of_not_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_apply_of_not_le

/--
info: 'CoreLean.WilsonLoop.Data.gauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_one

/--
info: 'CoreLean.WilsonLoop.Data.gauge_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_gauge

/--
info: 'CoreLean.WilsonLoop.Data.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.Data.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_eq_smul
