import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.WilsonLoop.Core.DeviationTest
import CoreLean.WilsonLoop.Core.FieldAverageDomain
import CoreLean.WilsonLoop.Core.History
import CoreLean.WilsonLoop.Core.Label
import CoreLean.WilsonLoop.Core.SiteGraph
import CoreLean.WilsonLoop.Core.RLabel
import CoreLean.WilsonLoop.Core.Scales

/-!
# Axiom guards: CoreLabels

The labels of the Core and their formation (`Core/`): the neighbour graph of the sites and the
sets which a gap cannot split (`Core/SiteGraph.lean`), the new label of
the operation `𝐑` (`Core/RLabel.lean`), the deviation tests of a step
(`Core/DeviationTest.lean`), the formation of labels by steps and operations and the data with
a history (`Core/History.lean`, `def:history`), with the lemmas on labels and scales
which these use.  The guards are grouped by the module which declares the result; each fails the
build if the list of axioms of the declaration changes.
-/

/-! ### `Core.CubeTest` -/

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.measurable_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.measurable_test

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.testProduct_eq_softProduct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.testProduct_eq_softProduct

/-! ### `Core.DeviationTest` -/

/--
info: 'CoreLean.WilsonLoop.bondDeviation_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondDeviation_self

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.deviationTest_of_test_eq_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.deviationTest_of_test_eq_top

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.deviationTest_of_test_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.deviationTest_of_test_ne_top

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.le_of_deviationTest_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.le_of_deviationTest_le

/--
info: 'CoreLean.WilsonLoop.image_fineBond_deviationBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_fineBond_deviationBonds

/--
info: 'CoreLean.WilsonLoop.mem_deviationBonds_iff_fineBond_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_deviationBonds_iff_fineBond_mem

/--
info: 'CoreLean.WilsonLoop.CubeTestParams.cubeReferenceField_eq_fieldAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeTestParams.cubeReferenceField_eq_fieldAverage

/-! ### `Core.FieldAverageDomain` -/

/--
info: 'CoreLean.WilsonLoop.fieldAverage_succ_eq_stepAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_succ_eq_stepAverage

/--
info: 'CoreLean.WilsonLoop.measurable_stepAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_stepAverage

/--
info: 'CoreLean.WilsonLoop.toConfig_stepAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_stepAverage

/-! ### `Core.History` -/

/--
info: 'CoreLean.WilsonLoop.Label.unionSites_newΩ_subset_stepTestRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.unionSites_newΩ_subset_stepTestRegion

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.shrunkRegion_subset_region' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.shrunkRegion_subset_region

/--
info: 'CoreLean.WilsonLoop.Label.layerBonds_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.layerBonds_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.layerBonds_step_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.layerBonds_step_of_lt

/--
info: 'CoreLean.WilsonLoop.HistoryTests.labelTest_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.labelTest_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.HistoryTests.labelTest_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.labelTest_of_ne_zero

/--
info: 'CoreLean.WilsonLoop.HistoryTests.labelTest_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.labelTest_mem_Icc

/--
info: 'CoreLean.WilsonLoop.HistoryTests.measurable_labelTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.measurable_labelTest

/--
info: 'CoreLean.WilsonLoop.HistoryTests.plaquetteTestProduct_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.plaquetteTestProduct_ne_zero_iff

/--
info: 'CoreLean.WilsonLoop.HistoryTests.deviationTestProduct_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HistoryTests.deviationTestProduct_ne_zero_iff

/--
info: 'CoreLean.WilsonLoop.Label.Formation.hasHistory_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.hasHistory_zero

/--
info: 'CoreLean.WilsonLoop.Label.Formation.hasHistory_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.hasHistory_step

/--
info: 'CoreLean.WilsonLoop.Label.Formation.hasHistory_operation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.hasHistory_operation

/--
info: 'CoreLean.WilsonLoop.Label.Formation.hasHistory_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.hasHistory_congr

/-! ### `Core.Label` -/

/--
info: 'CoreLean.WilsonLoop.Label.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.ext

/--
info: 'CoreLean.WilsonLoop.CubeSystem.IsRelicBox.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.IsRelicBox.nonempty

/-! ### `Core.RLabel` -/

/--
info: 'CoreLean.WilsonLoop.CubeSystem.IsRelicBox.isDinfPreconnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.IsRelicBox.isDinfPreconnected

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.mem_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.mem_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.mem_firstRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.mem_firstRegion

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.unionSites_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.unionSites_subset_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.firstRegion_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.firstRegion_subset_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.isUnion_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.isUnion_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.isUnion_firstRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.isUnion_firstRegion

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.unionSites_subset_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.unionSites_subset_Z

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.region_subset_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.region_subset_Z

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.one_le_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.one_le_of_mem

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.disjoint_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.disjoint_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.distGE_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.distGE_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.distGE_one_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.distGE_one_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.distGE_one_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.distGE_one_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.subset_or_disjoint_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.subset_or_disjoint_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.subset_or_disjoint_unionSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.subset_or_disjoint_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.relic_subset_or_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.relic_subset_or_disjoint

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.disjoint_region_of_relic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.disjoint_region_of_relic

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.disjoint_firstRegion_of_mem_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.disjoint_firstRegion_of_mem_sdiff

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.biUnion_image_unionSites_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.biUnion_image_unionSites_first

/--
info: 'CoreLean.WilsonLoop.Label.keptCubes_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.keptCubes_subset

/--
info: 'CoreLean.WilsonLoop.Label.sites_subset_Z_of_mem_inner_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.sites_subset_Z_of_mem_inner_S

/--
info: 'CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff

/--
info: 'CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff_region

/--
info: 'CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff_firstRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.keptCubes_eq_sdiff_firstRegion

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.distGE_region_compl_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.distGE_region_compl_Ω

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_Ω_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_Ω_of_le

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_Λ_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_Λ_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_Λ_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_Λ_self

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_S_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_S_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_S_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_S_self

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_relics' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_relics

/--
info: 'CoreLean.WilsonLoop.Label.mem_rLabel_relics' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_rLabel_relics

/--
info: 'CoreLean.WilsonLoop.Label.Ω_subset_rLabel_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Ω_subset_rLabel_Ω

/--
info: 'CoreLean.WilsonLoop.Label.Λ_subset_rLabel_Λ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Λ_subset_rLabel_Λ

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_Z_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_Z_subset

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_Z_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_Z_self

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_agreeIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_agreeIn

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.isUnion_r_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.isUnion_r_unionSites

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.isUnion_r_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.isUnion_r_region

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.isUnion_r_firstRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.isUnion_r_firstRegion

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_confinedRelics' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_confinedRelics

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.region_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.region_empty

/--
info: 'CoreLean.WilsonLoop.Label.RChoice.firstRegion_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.RChoice.firstRegion_empty

/--
info: 'CoreLean.WilsonLoop.Label.rLabel_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.rLabel_empty

/-! ### `Core.Scales` -/

/--
info: 'CoreLean.WilsonLoop.CubeSystem.eR_add_le_of_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.eR_add_le_of_le

/--
info: 'CoreLean.WilsonLoop.CubeSystem.r_side_dvd_r_of_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.r_side_dvd_r_of_le

/--
info: 'CoreLean.WilsonLoop.CubeSystem.M_mul_R_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.M_mul_R_mul_pow_le

/--
info: 'CoreLean.WilsonLoop.CubeSystem.one_le_M_mul_R_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.one_le_M_mul_R_mul_pow

/--
info: 'CoreLean.WilsonLoop.CubeSystem.lt_L_mul_R_of_le_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.lt_L_mul_R_of_le_L

/--
info: 'CoreLean.WilsonLoop.CubeSystem.mul_M_mul_pow_lt_M_mul_R_mul_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.mul_M_mul_pow_lt_M_mul_R_mul_pow

/-! ### `Core.SiteGraph` -/

/--
info: 'CoreLean.WilsonLoop.siteGraph_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.siteGraph_adj

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_iff

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_empty

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_singleton

/--
info: 'CoreLean.WilsonLoop.IsDinfPreconnected.subset_or_disjoint_of_distGE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsDinfPreconnected.subset_or_disjoint_of_distGE

/--
info: 'CoreLean.WilsonLoop.IsDinfPreconnected.union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsDinfPreconnected.union

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_biUnion

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_biUnion_of_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_biUnion_of_descent

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_of_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_of_descent

/--
info: 'CoreLean.WilsonLoop.isDinfPreconnected_siteBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isDinfPreconnected_siteBox

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_sites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_of_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_of_descent

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_of_isConn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_of_isConn

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isDinfPreconnected_unionSites_box
