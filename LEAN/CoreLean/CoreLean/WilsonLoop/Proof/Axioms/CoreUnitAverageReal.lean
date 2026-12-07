import CoreLean.WilsonLoop.Core.UnitAverageLieC

/-!
# Axiom guards: the reality of the average on the unit lattice and its statements on `𝔤^c`

The guards of the closed real subspaces preserved by the average on the unit lattice at one bond
of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`): the derivation
of the statements on `Q̃`, `C̃` and `q_c` from that on `F` for a closed real subspace
(`Core/UnitAverageSubspace.lean`), the case of `𝔤`, `lem:unit-average-bond`(iv)
(`Core/UnitAverageReal.lean`), and the case of `𝔤^c`, by holomorphic continuation from `𝔤`
(`Core/UnitAverageLieC.lean`).  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.UnitAverageSubspace` -/

/--
info: 'CoreLean.WilsonLoop.fderiv_unitAvgLog_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fderiv_unitAvgLog_apply_mem

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_mem

/--
info: 'CoreLean.WilsonLoop.unitC_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_mem

/--
info: 'CoreLean.WilsonLoop.unitQc_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_mapsTo

/-! ### `Core.UnitAverageReal` -/

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.apply_mem_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.apply_mem_carrier

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.moveC_apply_mem_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.moveC_apply_mem_carrier

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.blockAverage_moveC_mul_inv_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.blockAverage_moveC_mul_inv_mem

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.valuedIn_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.valuedIn_lie

/-! ### `Core.UnitAverageLieC` -/

/--
info: 'CoreLean.Form1.ValuedIn.realPart_add_smul_imaginaryPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.realPart_add_smul_imaginaryPart

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lieC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lieC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lieC
