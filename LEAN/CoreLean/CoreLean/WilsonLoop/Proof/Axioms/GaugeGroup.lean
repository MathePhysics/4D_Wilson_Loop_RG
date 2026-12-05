import CoreLean.WilsonLoop.GaugeGroup
import CoreLean.WilsonLoop.GaugeGroup.Adjoint
import CoreLean.WilsonLoop.GaugeGroup.Logarithm
import CoreLean.WilsonLoop.GaugeGroup.Representation

/-!
# Axiom guards: the gauge group and its representations (`GaugeGroup/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/GaugeGroup/`: the
logarithm of the group near the identity, the differential of a representation and the constant
`c_π`.  The guards are grouped by the module which declares the result; each fails the build if
the list of axioms of the declaration changes.

The guards which record `sorryAx` are those of the two statements of Lie theory behind
`c_π` ([WL] `eq:representation-constant`), `CoreLean.WilsonLoop.Irrep.exists_isDifferential` and
`CoreLean.WilsonLoop.Irrep.bddAbove_repConstSet`, and of the bounds in terms of `c_π` which rest
on them.
-/

/-! ### `GaugeGroup` -/

/--
info: 'CoreLean.GaugeGroup.Ad_mem_lieC_of_mem_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.Ad_mem_lieC_of_mem_carrier

/-! ### `GaugeGroup.Adjoint` -/

/--
info: 'CoreLean.RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup

/--
info: 'CoreLean.RelativeAverage.norm_AdL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_AdL_apply

/--
info: 'CoreLean.RelativeAverage.norm_AdL_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_AdL_le_one

/--
info: 'CoreLean.RelativeAverage.norm_AdL_le_one_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_AdL_le_one_of_mem

/-! ### `GaugeGroup.Logarithm` -/

/--
info: 'CoreLean.GaugeGroup.isClosed_mats' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isClosed_mats

/--
info: 'CoreLean.GaugeGroup.exists_isLogRadius_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.exists_isLogRadius_of_isClosed

/--
info: 'CoreLean.GaugeGroup.exists_isLogRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.exists_isLogRadius

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.argSelfAdjoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.argSelfAdjoint_eq

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.logM_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.logM_eq

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.argSelfAdjoint_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.argSelfAdjoint_mem_lie

/-! ### `GaugeGroup.Representation` -/

/--
info: 'CoreLean.WilsonLoop.eq_of_exp_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eq_of_exp_smul_eq

/--
info: 'CoreLean.WilsonLoop.Irrep.isDifferential_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.isDifferential_zero

/--
info: 'CoreLean.WilsonLoop.Irrep.exists_isDifferential' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.exists_isDifferential

/--
info: 'CoreLean.WilsonLoop.Irrep.IsDifferential.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.IsDifferential.smul

/--
info: 'CoreLean.WilsonLoop.Irrep.IsDifferential.exp_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.IsDifferential.exp_mem_unitary

/--
info: 'CoreLean.WilsonLoop.Irrep.repConst_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.repConst_nonneg

/--
info: 'CoreLean.WilsonLoop.Irrep.bddAbove_repConstSet' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.bddAbove_repConstSet

/--
info: 'CoreLean.WilsonLoop.Irrep.norm_le_repConst_mul' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.norm_le_repConst_mul

/--
info: 'CoreLean.WilsonLoop.Irrep.norm_toHom_expU_sub_one_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.norm_toHom_expU_sub_one_le

/--
info: 'CoreLean.WilsonLoop.Irrep.norm_toHom_conj_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.norm_toHom_conj_sub_one

/--
info: 'CoreLean.WilsonLoop.Irrep.norm_character_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.norm_character_sub_one_le
