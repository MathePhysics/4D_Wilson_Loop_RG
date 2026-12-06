import CoreLean.RetainedMinimalSequence
import CoreLean.RetainedPairSpace
import CoreLean.RetainedSupportRestriction
import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
import CoreLean.WilsonLoop.Core.DerivedCondition
import CoreLean.WilsonLoop.Core.RetainedDerivedCharts

/-!
# Axiom guards: CoreDerived

The guards of the condition (iv) of `def:pair-space` on the derived minimisers
(`def:derived-minimiser`):

* the torus of a cube system as upstream's sequence of domains (`Core/CubeSystemSeqDom.lean`);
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
info: 'CoreLean.WilsonLoop.CorePairSetting.derived_one' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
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
info: 'CoreLean.RetainedSmallField.derivedCharts_one' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedSmallField.derivedCharts_one

/--
info: 'CoreLean.RetainedSmallField.derivedBounds_one' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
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
