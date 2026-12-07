import CoreLean.WilsonLoop.GaugeGroup
import CoreLean.WilsonLoop.GaugeGroup.Adjoint
import CoreLean.WilsonLoop.GaugeGroup.GroupMean
import CoreLean.WilsonLoop.GaugeGroup.Killing
import CoreLean.WilsonLoop.GaugeGroup.LieSpace
import CoreLean.WilsonLoop.GaugeGroup.LieSubspace
import CoreLean.WilsonLoop.GaugeGroup.Logarithm
import CoreLean.WilsonLoop.GaugeGroup.Polish
import CoreLean.WilsonLoop.GaugeGroup.Representation
import CoreLean.WilsonLoop.GaugeGroup.SpecialUnitary

/-!
# Axiom guards: the gauge group and its representations (`GaugeGroup/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/GaugeGroup/`: the
logarithm of the group near the identity, the mean of elements of the group and its radius
(`lem:group-mean`), the Lie algebra as a Euclidean space (the scalar
product of `def:group`(ii), the exponential chart, the projection onto `𝔤`), `𝔤` as a real Lie
algebra with its Killing form, the number `κ` and the one-loop coefficient `c`, the group
`SU(N)` with `κ = 2N²`, the differential of a representation and the constant `c_π`.  The guards
are grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.  No guard of this file records `sorryAx`.
-/

/-! ### `GaugeGroup` -/

/--
info: 'CoreLean.continuous_expU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.continuous_expU

/--
info: 'CoreLean.expU_add_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.expU_add_of_commute

/--
info: 'CoreLean.GaugeGroup.coe_oneParam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.coe_oneParam

/--
info: 'CoreLean.GaugeGroup.oneParam_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.oneParam_zero

/--
info: 'CoreLean.GaugeGroup.oneParam_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.oneParam_add

/--
info: 'CoreLean.GaugeGroup.continuous_oneParam' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.continuous_oneParam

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

/-! ### `GaugeGroup.GroupMean` -/

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.psi_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.psi_mem_lie

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.meanV_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.meanV_mem_lie

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.mean_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.mean_mem

/--
info: 'CoreLean.GaugeGroup.meanRadiusOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadiusOf

/--
info: 'CoreLean.GaugeGroup.meanRadiusOf_le_inv_1024' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadiusOf_le_inv_1024

/--
info: 'CoreLean.GaugeGroup.meanRadiusOf_le_div_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadiusOf_le_div_eight

/--
info: 'CoreLean.GaugeGroup.meanRadiusOf_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadiusOf_mono

/--
info: 'CoreLean.GaugeGroup.meanRadiusOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadiusOf_pos

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.mean_mem_of_norm_logM_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.mean_mem_of_norm_logM_le

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.mean_mem_of_norm_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.mean_mem_of_norm_sub_one_le

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.exps_mem_lie_of_norm_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.exps_mem_lie_of_norm_sub_one_le

/-! ### `GaugeGroup.Killing` -/

/--
info: 'CoreLean.ntr_smul_commutator_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.ntr_smul_commutator_mul

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_lie

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_real_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_real_smul

/--
info: 'CoreLean.GaugeGroup.LieSpace.inner_eq_re_ntr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.inner_eq_re_ntr

/--
info: 'CoreLean.GaugeGroup.LieSpace.inner_lie_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.inner_lie_left

/--
info: 'CoreLean.GaugeGroup.LieSpace.inner_lie_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.inner_lie_right

/--
info: 'CoreLean.GaugeGroup.LieSpace.lieInvariant_innerₗ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.lieInvariant_innerₗ

/--
info: 'CoreLean.GaugeGroup.LieSpace.isInvariantInner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.isInvariantInner

/--
info: 'CoreLean.GaugeGroup.LieSpace.killingForm_self_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.killingForm_self_nonpos

/--
info: 'CoreLean.GaugeGroup.IsSimple.lieAlgebra_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsSimple.lieAlgebra_isSimple

/--
info: 'CoreLean.GaugeGroup.killingConstant_eq_of_killingForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.killingConstant_eq_of_killingForm_eq

/--
info: 'CoreLean.GaugeGroup.killingConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.killingConstant_nonneg

/--
info: 'CoreLean.GaugeGroup.killingConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.killingConstant_pos

/--
info: 'CoreLean.GaugeGroup.IsSimple.killingForm_eq_neg_killingConstant_mul_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsSimple.killingForm_eq_neg_killingConstant_mul_inner

/--
info: 'CoreLean.GaugeGroup.IsSimple.killingConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsSimple.killingConstant_pos

/--
info: 'CoreLean.GaugeGroup.oneLoopCoefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.oneLoopCoefficient_eq

/--
info: 'CoreLean.GaugeGroup.oneLoopCoefficient_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.oneLoopCoefficient_nonneg

/--
info: 'CoreLean.GaugeGroup.IsSimple.oneLoopCoefficient_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsSimple.oneLoopCoefficient_pos

/--
info: 'CoreLean.GaugeGroup.commutator_mem_span_of_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.commutator_mem_span_of_mem_lieC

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

/--
info: 'CoreLean.GaugeGroup.LieSpace.coe_equivLieSubmodule_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.coe_equivLieSubmodule_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_equivLieSubmodule_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_equivLieSubmodule_symm_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.logChartAt_expChartAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.logChartAt_expChartAt

/--
info: 'CoreLean.GaugeGroup.LieSpace.injOn_expChartAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.injOn_expChartAt

/--
info: 'CoreLean.GaugeGroup.LieSpace.continuous_expChartAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.continuous_expChartAt

/--
info: 'CoreLean.GaugeGroup.LieSpace.expChartAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.expChartAt_zero

/--
info: 'CoreLean.GaugeGroup.LieSpace.logChart_eq_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.logChart_eq_proj

/--
info: 'CoreLean.GaugeGroup.LieSpace.logChart_eq_proj_smul_logM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.logChart_eq_proj_smul_logM

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_logChart_eq_smul_logM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_logChart_eq_smul_logM

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_id

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_one

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_add

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_sub

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_smul

/--
info: 'CoreLean.GaugeGroup.LieSpace.compress_comp_of_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.compress_comp_of_mapsTo

/--
info: 'CoreLean.GaugeGroup.LieSpace.hasFDerivAt_proj_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.hasFDerivAt_proj_comp

/--
info: 'CoreLean.GaugeGroup.LieSpace.adIsometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.adIsometry

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_adIsometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_adIsometry

/--
info: 'CoreLean.GaugeGroup.LieSpace.adIsometry_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.adIsometry_symm

/--
info: 'CoreLean.GaugeGroup.LieSpace.adIsometry_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.adIsometry_one

/--
info: 'CoreLean.GaugeGroup.LieSpace.adIsometry_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.adIsometry_mul

/--
info: 'CoreLean.GaugeGroup.LieSpace.adHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.adHom

/--
info: 'CoreLean.GaugeGroup.LieSpace.adHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.adHom_apply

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
info: 'CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie

/--
info: 'CoreLean.GaugeGroup.lieInput_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.lieInput_of_compactSpace

/--
info: 'CoreLean.GaugeGroup.compactSpace_iff_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.compactSpace_iff_isClosed

/--
info: 'CoreLean.norm_logM_le_neg_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.norm_logM_le_neg_log

/--
info: 'CoreLean.norm_logM_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.norm_logM_le_div

/--
info: 'CoreLean.norm_smul_logM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.norm_smul_logM

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.mono

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.norm_smul_logM_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.norm_smul_logM_le

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.smul_logM_mem_lie_of_norm_le

/--
info: 'CoreLean.GaugeGroup.logRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.logRadius

/--
info: 'CoreLean.GaugeGroup.isLogRadius_logRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isLogRadius_logRadius

/-! ### `GaugeGroup.Polish` -/

/--
info: 'CoreLean.GaugeGroup.instPolishSpaceCarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.instPolishSpaceCarrier

/-! ### `GaugeGroup.Representation` -/

/--
info: 'CoreLean.WilsonLoop.Irrep.IsDifferential.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.IsDifferential.unique

/--
info: 'CoreLean.WilsonLoop.Irrep.isDifferential_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.isDifferential_zero

/--
info: 'CoreLean.WilsonLoop.Irrep.continuous_toHom_expU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.continuous_toHom_expU

/--
info: 'CoreLean.WilsonLoop.Irrep.isDifferential_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.isDifferential_iff

/--
info: 'CoreLean.WilsonLoop.Irrep.exists_isDifferential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.exists_isDifferential

/--
info: 'CoreLean.WilsonLoop.Irrep.isDifferential_differential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.isDifferential_differential

/--
info: 'CoreLean.WilsonLoop.Irrep.IsDifferential.eq_differential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.IsDifferential.eq_differential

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
info: 'CoreLean.WilsonLoop.Irrep.exists_pos_forall_norm_toHom_expU_sub_one_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.exists_pos_forall_norm_toHom_expU_sub_one_lt

/--
info: 'CoreLean.WilsonLoop.Irrep.bddAbove_repConstSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.bddAbove_repConstSet

/--
info: 'CoreLean.WilsonLoop.Irrep.norm_le_repConst_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.norm_le_repConst_mul

/--
info: 'CoreLean.WilsonLoop.Irrep.norm_toHom_expU_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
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

/-! ### `GaugeGroup.SpecialUnitary` -/

/--
info: 'CoreLean.GaugeGroup.mem_specialUnitary_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_specialUnitary_carrier

/--
info: 'CoreLean.GaugeGroup.mem_lie_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lie_specialUnitary

/--
info: 'CoreLean.GaugeGroup.lieInput_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.lieInput_specialUnitary

/--
info: 'CoreLean.GaugeGroup.killingForm_eq_of_specialUnitary_lie_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.killingForm_eq_of_specialUnitary_lie_subset

/--
info: 'CoreLean.GaugeGroup.nontrivial_lieSpace_of_specialUnitary_lie_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.nontrivial_lieSpace_of_specialUnitary_lie_subset

/--
info: 'CoreLean.GaugeGroup.killingConstant_eq_of_lie_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.killingConstant_eq_of_lie_eq

/--
info: 'CoreLean.GaugeGroup.killingConstant_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.killingConstant_specialUnitary

/--
info: 'CoreLean.GaugeGroup.oneLoopCoefficient_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.oneLoopCoefficient_specialUnitary

/--
info: 'CoreLean.GaugeGroup.compactSpace_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.compactSpace_specialUnitary

/--
info: 'CoreLean.GaugeGroup.isPathConnected_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isPathConnected_specialUnitary

/--
info: 'CoreLean.GaugeGroup.isConnected_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isConnected_specialUnitary

/--
info: 'CoreLean.GaugeGroup.isSimple_of_lie_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isSimple_of_lie_eq

/--
info: 'CoreLean.GaugeGroup.isSimple_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isSimple_specialUnitary

/--
info: 'CoreLean.GaugeGroup.mem_lieC_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lieC_specialUnitary

/--
info: 'CoreLean.GaugeGroup.single_sub_single_mem_lie_specialUnitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.single_sub_single_mem_lie_specialUnitary

/--
info: 'CoreLean.GaugeGroup.trace_sub_ntr_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.trace_sub_ntr_smul_one

/--
info: 'CoreLean.GaugeGroup.isSimple_specialUnitary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isSimple_specialUnitary_iff
