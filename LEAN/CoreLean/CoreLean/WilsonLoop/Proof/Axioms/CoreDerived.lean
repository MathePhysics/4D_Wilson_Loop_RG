import CoreLean.PrincipalMatrixLogarithm
import CoreLean.RetainedMinimalSequence
import CoreLean.RetainedPairSpace
import CoreLean.RetainedSupportRestriction
import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
import CoreLean.WilsonLoop.Core.DerivedCondition
import CoreLean.WilsonLoop.Core.RetainedDerivedCharts
import CoreLean.WilsonLoop.Core.RetainedSupportTrivial

/-!
# Axiom guards: CoreDerived

The guards of the condition (iv) of `def:pair-space` on the derived minimisers
(`def:derived-minimiser`):

* the torus of a cube system as upstream's sequence of domains (`Core/CubeSystemSeqDom.lean`);
* the trivial configuration on a support: its data, regularity, minimality and axial gauge, and
  the nonnegativity of the action on a support (`Core/RetainedSupportTrivial.lean`), and the
  principal logarithm of the identity (`CoreLean/PrincipalMatrixLogarithm.lean`);
* upstream's restriction to a support (`CoreLean/RetainedSupportRestriction.lean`), its
  conditions on `M_c` (`CoreLean/RetainedMinimalSequence.lean`) and its bounds on the derived
  configurations (`CoreLean/RetainedPairSpace.lean`); their charts, the conditions of the setting
  and the trivial configuration (`Core/RetainedDerivedCharts.lean`);
* the fixed data of the spaces of pairs and the condition (iv) on the torus of a cube system
  (`Core/DerivedCondition.lean`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.CubeSystemSeqDom` -/

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_L

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_k

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_mT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_mT

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_mM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_mM

/--
info: 'CoreLean.WilsonLoop.CubeSystem.size_eq_N0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.size_eq_N0

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fineSet_toTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fineSet_toTorus

/--
info: 'CoreLean.WilsonLoop.CubeSystem.eqOn_bondsOf_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.eqOn_bondsOf_cast

/--
info: 'CoreLean.WilsonLoop.DomainSeq.minimalDomain_toSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.minimalDomain_toSeqDom

/--
info: 'CoreLean.WilsonLoop.DomainSeq.minimalSeq_toSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.minimalSeq_toSeqDom

/-! ### `Core.DerivedCondition` -/

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.Derived.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.Derived.mono

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.Derived.anti_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.Derived.anti_congr

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.Derived.anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.Derived.anti

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.derived_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.derived_one

/-! ### `Core.RetainedDerivedCharts` -/

/--
info: 'CoreLean.RetainedSmallField.DerivedCharts.anti_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.DerivedCharts.anti_congr

/--
info: 'CoreLean.RetainedSmallField.derivedCharts_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedCharts_one

/--
info: 'CoreLean.RetainedSmallField.derivedBounds_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedBounds_one

/--
info: 'CoreLean.RetainedSmallField.PairSetting.L_mul_R₂_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.PairSetting.L_mul_R₂_mul_le

/--
info: 'CoreLean.RetainedSmallField.PairSetting.ϱb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.PairSetting.ϱb_le

/--
info: 'CoreLean.RetainedSmallField.PairSetting.mc_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.PairSetting.mc_add_two_le

/--
info: 'CoreLean.RetainedSmallField.PairSetting.ten_mul_lt_of_five_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.PairSetting.ten_mul_lt_of_five_le

/--
info: 'CoreLean.RetainedSmallField.isCubeUnion_gridSide_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.isCubeUnion_gridSide_succ

/--
info: 'CoreLean.RetainedSmallField.HasDerivedChart.derivedHypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.HasDerivedChart.derivedHypotheses

/--
info: 'CoreLean.RetainedSmallField.HasDerivedChart.exists_derivedMinimiser_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.HasDerivedChart.exists_derivedMinimiser_eq

/--
info: 'CoreLean.RetainedSmallField.HasDerivedChart.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.HasDerivedChart.congr

/--
info: 'CoreLean.RetainedSmallField.deviationMatrix_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.deviationMatrix_self

/--
info: 'CoreLean.RetainedSmallField.derivedDeviation_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedDeviation_self

/--
info: 'CoreLean.RetainedSmallField.deviationDefined_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.deviationDefined_self

/--
info: 'CoreLean.RetainedSmallField.DerivedChart.config_eq_of_derivedDeviation_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.DerivedChart.config_eq_of_derivedDeviation_eq_zero

/--
info: 'CoreLean.RetainedSmallField.derivedData_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedData_one

/--
info: 'CoreLean.RetainedSmallField.derivedData_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedData_one_mem

/--
info: 'CoreLean.RetainedSmallField.supportedRegularData_derivedData_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.supportedRegularData_derivedData_one

/--
info: 'CoreLean.RetainedSmallField.supportedMinimalField_derivedData_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.supportedMinimalField_derivedData_one

/--
info: 'CoreLean.RetainedSmallField.derivedHypotheses_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedHypotheses_one

/--
info: 'CoreLean.RetainedSmallField.plaq_derivedMinimiser_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.plaq_derivedMinimiser_one

/--
info: 'CoreLean.RetainedSmallField.hasDerivedChart_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.hasDerivedChart_one

/-! ### `Core.RetainedSupportTrivial` -/

/--
info: 'CoreLean.RetainedGauge.averaged_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedGauge.averaged_one

/--
info: 'CoreLean.RetainedGauge.layerData_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedGauge.layerData_one

/--
info: 'CoreLean.RetainedVariational.dataAtLevel_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.dataAtLevel_one

/--
info: 'CoreLean.RetainedVariational.supportedRegularData_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedRegularData_one

/--
info: 'CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_one

/--
info: 'CoreLean.RetainedVariational.restrictSupport_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_one_mem

/--
info: 'CoreLean.RetainedVariational.plaq_supportedConfigValue_mem_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.plaq_supportedConfigValue_mem_unitary

/--
info: 'CoreLean.RetainedVariational.supportedRegularField_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedRegularField_one

/--
info: 'CoreLean.RetainedVariational.supportAction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportAction_nonneg

/--
info: 'CoreLean.RetainedVariational.supportAction_restrictSupport_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportAction_restrictSupport_one

/--
info: 'CoreLean.RetainedVariational.plaq_eq_one_of_supportAction_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.plaq_eq_one_of_supportAction_nonpos

/--
info: 'CoreLean.RetainedVariational.supportedMinimalField_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedMinimalField_one

/--
info: 'CoreLean.RetainedVariational.SupportedMinimalField.plaq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.SupportedMinimalField.plaq_eq_one

/--
info: 'CoreLean.RetainedGauge.layerConfig_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedGauge.layerConfig_one

/--
info: 'CoreLean.RetainedVariational.supportAction_summand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportAction_summand_nonneg

/--
info: 'CoreLean.RetainedSmallField.isAxialGauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.isAxialGauge_one

/-! ### `CoreLean.PrincipalMatrixLogarithm` -/

/--
info: 'CoreLean.Logarithm.principalLog_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Logarithm.principalLog_one

/-! ### `CoreLean.RetainedMinimalSequence` -/

/--
info: 'CoreLean.RetainedSmallField.LayerConditionData.Condition.L_mul_R₂_mul_M₁_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.LayerConditionData.Condition.L_mul_R₂_mul_M₁_le

/--
info: 'CoreLean.RetainedSmallField.LayerConditionData.Condition.ϱb_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.LayerConditionData.Condition.ϱb_le

/-! ### `CoreLean.RetainedPairSpace` -/

/--
info: 'CoreLean.RetainedSmallField.DerivedBounds.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.DerivedBounds.mono

/--
info: 'CoreLean.RetainedSmallField.DerivedBounds.anti_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.DerivedBounds.anti_congr

/-! ### `CoreLean.RetainedSupportRestriction` -/

/--
info: 'CoreLean.RetainedVariational.restrictSupport_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_congr

/--
info: 'CoreLean.RetainedVariational.restrictSupport_congr_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_congr_of_subset
