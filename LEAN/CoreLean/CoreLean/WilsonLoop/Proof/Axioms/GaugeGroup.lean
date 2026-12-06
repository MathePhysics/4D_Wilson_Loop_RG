import CoreLean.WilsonLoop.GaugeGroup
import CoreLean.WilsonLoop.GaugeGroup.Adjoint
import CoreLean.WilsonLoop.GaugeGroup.LieSpace
import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
import CoreLean.WilsonLoop.GaugeGroup.Logarithm
import CoreLean.WilsonLoop.GaugeGroup.Representation

/-!
# Axiom guards: the gauge group and its representations (`GaugeGroup/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/GaugeGroup/`: the
logarithm of the group near the identity, the Lie algebra as a Euclidean space (the scalar
product of `def:group`(ii), the exponential chart, the projection onto `𝔤`), the differential of
a representation and the constant `c_π`.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.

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

/-! ### `GaugeGroup.LieSpace` -/

/--
info: 'CoreLean.traceForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceForm_apply

/--
info: 'CoreLean.traceForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceForm_comm

/--
info: 'CoreLean.traceForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceForm_self

/--
info: 'CoreLean.traceForm_self_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceForm_self_nonneg

/--
info: 'CoreLean.traceForm_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceForm_self_eq_zero

/--
info: 'CoreLean.TraceSpace.inner_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TraceSpace.inner_def

/--
info: 'CoreLean.TraceSpace.norm_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TraceSpace.norm_def

/--
info: 'CoreLean.GaugeGroup.mem_lieTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lieTrace

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_mk

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_mem

/--
info: 'CoreLean.GaugeGroup.LieSpace.mk_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.mk_val

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_injective

/--
info: 'CoreLean.GaugeGroup.LieSpace.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.ext

/--
info: 'CoreLean.GaugeGroup.LieSpace.inner_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.inner_def

/--
info: 'CoreLean.GaugeGroup.LieSpace.norm_eq_hs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.norm_eq_hs

/--
info: 'CoreLean.GaugeGroup.LieSpace.norm_val_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.norm_val_le

/--
info: 'CoreLean.GaugeGroup.LieSpace.continuous_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.continuous_val

/--
info: 'CoreLean.GaugeGroup.LieSpace.expU_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.expU_mem

/--
info: 'CoreLean.GaugeGroup.LieSpace.coe_expChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.coe_expChart

/--
info: 'CoreLean.GaugeGroup.LieSpace.expChart_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.expChart_zero

/--
info: 'CoreLean.GaugeGroup.LieSpace.continuous_expChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.continuous_expChart

/--
info: 'CoreLean.GaugeGroup.LieSpace.measurable_expChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.measurable_expChart

/--
info: 'CoreLean.GaugeGroup.LieSpace.logChart_expChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.logChart_expChart

/--
info: 'CoreLean.GaugeGroup.LieSpace.injOn_expChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.injOn_expChart

/--
info: 'CoreLean.GaugeGroup.LieSpace.proj_val' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.proj_val

/--
info: 'CoreLean.GaugeGroup.LieSpace.proj_eq_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.proj_eq_mk

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_compress_of_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_compress_of_mapsTo

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_eq_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_eq_restrict

/--
info: 'CoreLean.traceMulForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceMulForm_apply

/--
info: 'CoreLean.traceMulForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceMulForm_comm

/--
info: 'CoreLean.isSymm_traceMulForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.isSymm_traceMulForm

/--
info: 'CoreLean.traceForm_eq_re_traceMulForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.traceForm_eq_re_traceMulForm

/-! ### `GaugeGroup.LieSubspace` -/

/--
info: 'CoreLean.GaugeGroup.LieInput.isClosed_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieInput.isClosed_lie

/--
info: 'CoreLean.GaugeGroup.LieInput.isClosed_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieInput.isClosed_lieC

/--
info: 'CoreLean.GaugeGroup.expU_I_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.expU_I_smul_mem

/--
info: 'CoreLean.GaugeGroup.realPart_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.realPart_mem_lie

/--
info: 'CoreLean.GaugeGroup.imaginaryPart_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.imaginaryPart_mem_lie

/--
info: 'CoreLean.GaugeGroup.mem_lieC_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lieC_iff

/--
info: 'CoreLean.GaugeGroup.realPart_add_smul_imaginaryPart_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.realPart_add_smul_imaginaryPart_mem_lie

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

/--
info: 'CoreLean.continuous_expU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.continuous_expU

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie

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
