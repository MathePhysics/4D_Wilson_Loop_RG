import CoreLean.RetainedPairSpace
import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
import CoreLean.WilsonLoop.Core.DerivedCondition
import CoreLean.WilsonLoop.Core.RetainedDerivedBounds

/-!
# Axiom guards: CoreDerived

The guards of the condition (iv) of `def:pair-space` on the derived minimisers
(`def:derived-minimiser`):

* the torus of a cube system as upstream's sequence of domains (`Core/CubeSystemSeqDom.lean`);
* upstream's bounds on the derived configurations (`CoreLean/RetainedPairSpace.lean`), their charts
  and the trivial configuration (`Core/RetainedDerivedBounds.lean`);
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

/-! ### `Core.DerivedCondition` -/

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.L_mul_R₂_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.L_mul_R₂_mul_le

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.ϱ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.ϱ_le

/--
info: 'CoreLean.WilsonLoop.CorePairSetting.eMc_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CorePairSetting.eMc_add_two_le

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

/-! ### `Core.RetainedDerivedBounds` -/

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
