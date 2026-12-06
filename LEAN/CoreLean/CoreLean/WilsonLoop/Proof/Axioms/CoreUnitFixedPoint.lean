import CoreLean.AverageHoloLogRel
import CoreLean.WilsonLoop.Core.UnitAverageContinuity
import CoreLean.WilsonLoop.Core.UnitAverageFixedPoint

/-!
# Axiom guards: the fixed point `D̃` of the average on the unit lattice

The guards of the fixed point `D̃` of the average on the unit lattice at one bond of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`(iii), (iv)), in
`Core/UnitAverageFixedPoint.lean`: its existence and bound, its analyticity in the configuration
and the form, its agreement with `C̃` to second order, and its values in `𝔤` and `𝔤^c`; and, in
`Core/UnitAverageContinuity.lean`, the continuity in the configuration of `q_c`, `h`, `C`, `Φ_c`,
`D̃` and the linearising transformation, with the continuity in the configuration along
`p ↦ e^{ip} V₀` of `AverageHoloLogRel.lean`.  The
statements on `𝔤` and `𝔤^c` are stated with a `sorry`, and their guards record `sorryAx`.  The
guards are grouped by the module which declares the result; each fails the build if the list of
axioms of the declaration changes.
-/

/-! ### `Core.UnitAverageContinuity` -/

/--
info: 'CoreLean.WilsonLoop.continuousAt_fderiv_unitAvgLog_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_fderiv_unitAvgLog_apply

/--
info: 'CoreLean.WilsonLoop.continuousAt_eval_comp_smul_unitQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_eval_comp_smul_unitQ

/--
info: 'CoreLean.WilsonLoop.continuousAt_smul_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_smul_unitQc

/--
info: 'CoreLean.WilsonLoop.continuousAt_inverse_smul_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_inverse_smul_unitQc

/--
info: 'CoreLean.WilsonLoop.continuousWithinAt_unitH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousWithinAt_unitH_apply

/--
info: 'CoreLean.WilsonLoop.continuousWithinAt_unitProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousWithinAt_unitProj_apply

/--
info: 'CoreLean.WilsonLoop.continuousAt_unitFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_unitFixedMap

/--
info: 'CoreLean.WilsonLoop.continuousOn_unitD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_unitD_apply

/--
info: 'CoreLean.WilsonLoop.continuousOn_unitLinearising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_unitLinearising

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
info: 'CoreLean.WilsonLoop.blockNorm_sub_single_inverse_unitQc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_sub_single_inverse_unitQc_le

/--
info: 'CoreLean.WilsonLoop.lipschitzOnWith_unitFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lipschitzOnWith_unitFixedMap

/--
info: 'CoreLean.WilsonLoop.norm_unitD_apply_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitD_apply_lt

/--
info: 'CoreLean.WilsonLoop.analyticAt_unitFixedMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_unitFixedMap_comp

/--
info: 'CoreLean.WilsonLoop.analyticOnNhd_unitD_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticOnNhd_unitD_apply_comp

/--
info: 'CoreLean.WilsonLoop.analyticOnNhd_unitD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticOnNhd_unitD_apply

/--
info: 'CoreLean.WilsonLoop.analyticOnNhd_unitD_apply_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticOnNhd_unitD_apply_gauge

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitD_apply

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitD_apply_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitD_apply_gauge

/--
info: 'CoreLean.WilsonLoop.norm_unitD_apply_sub_unitC_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitD_apply_sub_unitC_apply_le

/--
info: 'CoreLean.WilsonLoop.iteratedFDeriv_two_unitD_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.iteratedFDeriv_two_unitD_apply

/--
info: 'CoreLean.WilsonLoop.mem_lie_of_unitFixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lie_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.mapsTo_unitFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mapsTo_unitFixedMap

/--
info: 'CoreLean.WilsonLoop.inverse_unitQc_mapsTo_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.inverse_unitQc_mapsTo_lie

/--
info: 'CoreLean.WilsonLoop.unitFixedMap_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedMap_mem_lie

/--
info: 'CoreLean.WilsonLoop.inverse_unitQc_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.inverse_unitQc_mapsTo

/--
info: 'CoreLean.WilsonLoop.unitFixedMap_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedMap_mem

/--
info: 'CoreLean.WilsonLoop.mem_of_unitFixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem

/--
info: 'CoreLean.WilsonLoop.mem_lieC_of_unitFixedPoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lieC_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.inverse_unitQc_mapsTo_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.inverse_unitQc_mapsTo_lieC

/--
info: 'CoreLean.WilsonLoop.unitFixedMap_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedMap_mem_lieC

/-! ### `CoreLean.AverageHoloLogRel` -/

/--
info: 'CoreLean.AverageHolo.moveC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.moveC_zero

/--
info: 'CoreLean.AverageHolo.continuousAt_comp_moveC_prod_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.continuousAt_comp_moveC_prod_iff

/--
info: 'CoreLean.AverageHolo.continuousAt_comp_moveC_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.continuousAt_comp_moveC_iff
