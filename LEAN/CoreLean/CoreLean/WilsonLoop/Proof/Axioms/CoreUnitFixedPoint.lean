import CoreLean.WilsonLoop.Core.UnitAverageFixedPoint

/-!
# Axiom guards: the fixed point `D̃` of the average on the unit lattice

The guards of the fixed point `D̃` of the average on the unit lattice at one bond of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`(iii), (iv)), in
`Core/UnitAverageFixedPoint.lean`: its existence and bound, its holomorphy, its part of the
second order, and its values in `𝔤` and `𝔤^c`.  All but the existence and the bound are stated
with a `sorry`, and their guards record `sorryAx`.  The
guards are grouped by the module which declares the result; each fails the build if the list of
axioms of the declaration changes.
-/

/-! ### `Core.UnitAverageFixedPoint` -/

/--
info: 'CoreLean.WilsonLoop.unitD_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_spec

/--
info: 'CoreLean.WilsonLoop.unitD_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_eq

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le_of_norm_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_sub_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_sub_le_of_norm_le

/--
info: 'CoreLean.WilsonLoop.unitFixedMap_eq_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedMap_eq_restrictOn

/--
info: 'CoreLean.WilsonLoop.existsUnique_unitFixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.existsUnique_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.norm_le_of_unitFixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_le_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_spec_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_spec_of_le

/--
info: 'CoreLean.WilsonLoop.unitD_apply_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_eq_of_le

/--
info: 'CoreLean.WilsonLoop.norm_unitD_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitD_apply_le

/--
info: 'CoreLean.WilsonLoop.mem_lie_of_unitFixedPoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lie_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem_lie' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.mem_lieC_of_unitFixedPoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lieC_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem_lieC' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitD_apply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitD_apply

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitD_apply_gauge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitD_apply_gauge

/--
info: 'CoreLean.WilsonLoop.iteratedFDeriv_two_unitD_apply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.iteratedFDeriv_two_unitD_apply
