import CoreLean.WilsonLoop.Core.UnitAverageBondBridge

/-!
# Axiom guards: upstream's `lem:unit-average-bond` setting and ours

The guards of the bridge between upstream's objects of `lem:unit-average-bond` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`; `CoreLean/RetainedUnit*.lean`: `BondHyp`, `normC`,
`Ct`, `Ct2`, `qc`, `iotaC`, `Dt`, `lieSub`) and ours on the unit lattice (`IsNearTrivialWith`,
`blockNorm`, `unitC`, `unitC2`, `unitQc`, `unitH`, `unitD`), in
`Core/UnitAverageBondBridge.lean`.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.UnitAverageBondBridge` -/

/--
info: 'CoreLean.RetainedUnit.lieSub_eq_lieSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.lieSub_eq_lieSubmodule

/--
info: 'CoreLean.RetainedUnit.mem_bondsIn_inBc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.mem_bondsIn_inBc

/--
info: 'CoreLean.RetainedUnit.restrictC_eq_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.restrictC_eq_restrictOn

/--
info: 'CoreLean.RetainedUnit.restrictCL_eq_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.restrictCL_eq_restrictOn

/--
info: 'CoreLean.RetainedUnit.normC_eq_supNormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.normC_eq_supNormOn

/--
info: 'CoreLean.RetainedUnit.deltaB_eq_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.deltaB_eq_single

/--
info: 'CoreLean.RetainedUnit.valuedIn_inBc_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.valuedIn_inBc_iff

/--
info: 'CoreLean.WilsonLoop.blockPair_eq_inBc' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_eq_inBc

/--
info: 'CoreLean.WilsonLoop.blockNorm_eq_normC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_eq_normC

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_eq_bZero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_eq_bZero

/--
info: 'CoreLean.WilsonLoop.Lr_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Lr_div_two

/--
info: 'CoreLean.WilsonLoop.r0_avgHoloRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.r0_avgHoloRadius

/--
info: 'CoreLean.WilsonLoop.a7_avgHoloRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.a7_avgHoloRadius

/--
info: 'CoreLean.WilsonLoop.Cul_avgHoloRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cul_avgHoloRadius

/--
info: 'CoreLean.WilsonLoop.bondHyp_iff_isNearTrivialWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondHyp_iff_isNearTrivialWith

/--
info: 'CoreLean.WilsonLoop.bondHyp_avgHoloRadius_iff_isNearTrivialWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondHyp_avgHoloRadius_iff_isNearTrivialWith

/--
info: 'CoreLean.RetainedUnit.BondHyp.two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.BondHyp.two_le

/--
info: 'CoreLean.RetainedUnit.BondHyp.isNearTrivialWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.BondHyp.isNearTrivialWith

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.bondHyp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.bondHyp

/--
info: 'CoreLean.WilsonLoop.unitC_apply_eq_Ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_eq_Ct

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_eq_Ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_eq_Ct

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitC2_apply_eq_Ct2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitC2_apply_eq_Ct2

/--
info: 'CoreLean.WilsonLoop.unitQc_eq_qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_eq_qc

/--
info: 'CoreLean.WilsonLoop.single_comp_inverse_unitQc_eq_iotaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.single_comp_inverse_unitQc_eq_iotaC

/--
info: 'CoreLean.WilsonLoop.unitH_apply_eq_sum_iotaC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_eq_sum_iotaC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitFixedMap_eq_Ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitFixedMap_eq_Ct

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitD_apply_eq_Dt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitD_apply_eq_Dt

/--
info: 'CoreLean.WalkLocal.retainedDivergenceSelectedFixed_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedDivergenceSelectedFixed_spec

/--
info: 'CoreLean.WalkLocal.retainedDivergenceSelectedFixed_eq_of_existsUnique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedDivergenceSelectedFixed_eq_of_existsUnique

/--
info: 'CoreLean.SequenceAverages.hS_eq_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceAverages.hS_eq_div_two

/--
info: 'CoreLean.WilsonLoop.inBc_scaleSite_div_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.inBc_scaleSite_div_two

/--
info: 'CoreLean.WilsonLoop.bZero_scaleSite_div_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bZero_scaleSite_div_two

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_eq_r0_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_eq_r0_sq_div

/--
info: 'Nat.four_mul_div_two_add_two_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.four_mul_div_two_add_two_of_odd

/--
info: 'CoreLean.WilsonLoop.four_mul_div_two_add_two_le_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.four_mul_div_two_add_two_le_mul_iff

/--
info: 'CoreLean.RetainedUnit.BondHyp.isNearTrivialWith_r0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.BondHyp.isNearTrivialWith_r0

/--
info: 'CoreLean.WilsonLoop.natCast_smul_unitQc_eq_smul_qc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.natCast_smul_unitQc_eq_smul_qc

/--
info: 'CoreLean.WilsonLoop.twoBlocks_scaleSite_eq_blockPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.twoBlocks_scaleSite_eq_blockPair

/--
info: 'CoreLean.WilsonLoop.unitC_apply_eventuallyEq_Ct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_eventuallyEq_Ct

/--
info: 'CoreLean.WilsonLoop.unitC2_apply_eq_Ct2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2_apply_eq_Ct2
