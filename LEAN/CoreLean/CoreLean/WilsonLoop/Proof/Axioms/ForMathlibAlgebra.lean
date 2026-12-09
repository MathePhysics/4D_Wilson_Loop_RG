import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.Units.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.Classical
import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.InvariantInner
import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.SpecialLinear
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Algebra.Ring.Parity
import CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
import CoreLean.WilsonLoop.ForMathlib.Data.Int.Div
import CoreLean.WilsonLoop.ForMathlib.Data.Sym.Basic
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Properties
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Trace
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiberChart
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.NonsingularInverse
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.PosDef
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Trace
import CoreLean.WilsonLoop.ForMathlib.Logic.Relation

/-!
# Axiom guards: general lemmas, algebra, data and linear algebra

`#guard_msgs` checks of `#print axioms` for the results of the folders `Algebra/`, `Basic/`,
`Data/` and `LinearAlgebra/` of `CoreLean/WilsonLoop/ForMathlib/`, lemmas within Mathlib's scope
which Mathlib does not state. The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Algebra.BigOperators.PowersetWeight` -/

/--
info: 'Finset.sum_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.sum_powersetWeight

/--
info: 'Finset.powersetWeight_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_ne_zero_iff

/--
info: 'Finset.powersetWeight_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_mem_Icc

/--
info: 'Finset.abs_powersetWeight_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.abs_powersetWeight_sub_le

/--
info: 'Finset.powersetWeight_eq_prod_inter_mul_prod_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_eq_prod_inter_mul_prod_sdiff

/--
info: 'Finset.powersetWeight_eq_prod_mul_prod_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_eq_prod_mul_prod_sdiff

/--
info: 'Finset.sum_powersetWeight_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.sum_powersetWeight_univ

/--
info: 'Finset.powersetWeight_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_inter

/--
info: 'Finset.powersetWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_nonneg

/--
info: 'Finset.powersetWeight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_le_one

/-! ### `ForMathlib.Algebra.GroupWithZero.Units.Basic` -/

/--
info: 'Ring.inverse_units_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ring.inverse_units_mul

/--
info: 'Ring.inverse_mul_units' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ring.inverse_mul_units

/--
info: 'Ring.inverse_units_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Ring.inverse_units_conj

/-! ### `ForMathlib.Algebra.Lie.Classical` -/

/--
info: 'IsSelfAdjoint.star_lie_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsSelfAdjoint.star_lie_lie

/--
info: 'Matrix.ad_comp_ad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.ad_comp_ad

/--
info: 'Matrix.killingForm_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.killingForm_apply_apply

/--
info: 'LieAlgebra.SpecialLinear.killingForm_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.SpecialLinear.killingForm_apply_apply

/--
info: 'LieAlgebra.SpecialLinear.mem_sl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.SpecialLinear.mem_sl

/-! ### `ForMathlib.Algebra.Lie.InvariantInner` -/

/--
info: 'LieAlgebra.exists_lie_basis_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.exists_lie_basis_ne_zero

/--
info: 'LieAlgebra.IsInvariantInner.nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.nondegenerate

/--
info: 'LieAlgebra.IsInvariantInner.killingOperator_apply_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingOperator_apply_left

/--
info: 'LieAlgebra.IsInvariantInner.exists_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.exists_orthonormal

/--
info: 'LieAlgebra.IsInvariantInner.exists_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.exists_eigenvector

/--
info: 'LieAlgebra.IsInvariantInner.killingForm_self_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingForm_self_eq

/--
info: 'LieAlgebra.IsInvariantInner.killingConstant_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingConstant_eq_sum

/--
info: 'LieAlgebra.IsInvariantInner.killingConstant_mul_finrank' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingConstant_mul_finrank

/--
info: 'LieAlgebra.IsInvariantInner.killingForm_self_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingForm_self_nonpos

/--
info: 'LieAlgebra.IsInvariantInner.killingConstant_eq_of_killingForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingConstant_eq_of_killingForm_eq

/--
info: 'LieAlgebra.IsInvariantInner.killingConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingConstant_nonneg

/--
info: 'LieAlgebra.IsInvariantInner.killingConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingConstant_pos

/--
info: 'LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.exists_eq_mul_of_lieInvariant

/--
info: 'LieAlgebra.IsInvariantInner.killingForm_eq_neg_killingConstant_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingForm_eq_neg_killingConstant_mul

/--
info: 'LieAlgebra.IsInvariantInner.killingConstant_pos_of_isSimple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsInvariantInner.killingConstant_pos_of_isSimple

/--
info: 'LinearMap.BilinForm.lieInvariant_flip' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.lieInvariant_flip

/--
info: 'LieAlgebra.IsSimple.derivedSeries_one_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.IsSimple.derivedSeries_one_eq_top

/--
info: 'LinearMap.BilinForm.eq_zero_of_isAlt_of_lieInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.eq_zero_of_isAlt_of_lieInvariant

/--
info: 'LinearMap.BilinForm.isSymm_of_lieInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.isSymm_of_lieInvariant

/-! ### `ForMathlib.Algebra.Lie.SpecialLinear` -/

/--
info: 'Matrix.single_mem_lieIdeal_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.single_mem_lieIdeal_of_mem

/--
info: 'Matrix.single_mem_lieIdeal_of_single_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.single_mem_lieIdeal_of_single_mem

/--
info: 'Matrix.sl_le_of_single_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.sl_le_of_single_mem

/--
info: 'Matrix.exists_ne_of_notMem_range_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.exists_ne_of_notMem_range_scalar

/--
info: 'Matrix.sl_le_or_subset_range_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.sl_le_or_subset_range_scalar

/--
info: 'LieAlgebra.SpecialLinear.isSimple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.SpecialLinear.isSimple

/--
info: 'Matrix.single_mem_lieIdeal_of_mem_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.single_mem_lieIdeal_of_mem_of_ne

/--
info: 'LieAlgebra.SpecialLinear.toLieIdealGl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.SpecialLinear.toLieIdealGl

/--
info: 'LieAlgebra.SpecialLinear.mem_toLieIdealGl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.SpecialLinear.mem_toLieIdealGl

/--
info: 'LieAlgebra.SpecialLinear.isSimple_of_card_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LieAlgebra.SpecialLinear.isSimple_of_card_ne_zero

/-! ### `ForMathlib.Algebra.Order.BigOperators.Ring.Finset` -/

/--
info: 'Finset.abs_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.abs_prod_sub_prod_le

/-! ### `ForMathlib.Algebra.Order.GroupWithZero.Basic` -/

/--
info: 'zpow_le_zpow_left_of_nonpos₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zpow_le_zpow_left_of_nonpos₀

/-! ### `ForMathlib.Algebra.Order.Sub.AbsDiff` -/

/--
info: 'absDiff_eq_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_eq_zero

/--
info: 'absDiff_triangle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms absDiff_triangle

/--
info: 'absDiff_eq_max' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_eq_max

/--
info: 'absDiff_of_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_of_le

/--
info: 'absDiff_of_ge' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_of_ge

/-! ### `ForMathlib.Algebra.Ring.Parity` -/

/--
info: 'Nat.two_mul_cast_div_two_add_one_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.two_mul_cast_div_two_add_one_of_odd

/--
info: 'Nat.four_mul_div_two_add_two_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.four_mul_div_two_add_two_of_odd

/--
info: 'Nat.four_mul_div_two_add_two_le_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.four_mul_div_two_add_two_le_mul_iff

/-! ### `ForMathlib.Basic.ENNReal.AbsDiff` -/

/--
info: 'ENNReal.absDiff_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_div

/--
info: 'NNReal.absDiff_eq_nndist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NNReal.absDiff_eq_nndist

/--
info: 'ENNReal.coe_absDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.coe_absDiff

/--
info: 'ENNReal.absDiff_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_coe

/--
info: 'ENNReal.absDiff_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_of_ne_top

/--
info: 'ENNReal.absDiff_top_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_top_left

/--
info: 'ENNReal.absDiff_top_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_top_right

/-! ### `ForMathlib.Basic.Rel` -/

/--
info: 'SetRel.preimage_eq_image_fst' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.preimage_eq_image_fst

/-! ### `ForMathlib.Data.Int.Div` -/

/--
info: 'Int.add_one_ediv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Int.add_one_ediv

/--
info: 'Int.ediv_sub_sub_one_ediv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Int.ediv_sub_sub_one_ediv

/-! ### `ForMathlib.Data.Sym.Basic` -/

/--
info: 'Multiset.sigmaSymEquiv_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.sigmaSymEquiv_apply

/-! ### `ForMathlib.Data.ZMod.Basic` -/

/--
info: 'ZMod.val_sub_one_of_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZMod.val_sub_one_of_ne_zero

/--
info: 'ZMod.val_sub_one_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZMod.val_sub_one_lt

/-! ### `ForMathlib.LinearAlgebra.BilinearForm.Properties` -/

/--
info: 'LinearMap.BilinForm.symmCompOfNondegenerate_comp_symmCompOfNondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.symmCompOfNondegenerate_comp_symmCompOfNondegenerate

/--
info: 'LinearMap.BilinForm.isUnit_symmCompOfNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.isUnit_symmCompOfNondegenerate

/--
info: 'LinearMap.BilinForm.ringInverse_symmCompOfNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.ringInverse_symmCompOfNondegenerate

/--
info: 'LinearMap.BilinForm.symmCompOfNondegenerate_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.BilinForm.symmCompOfNondegenerate_map

/-! ### `ForMathlib.LinearAlgebra.Complex.Module` -/

/--
info: 'IsSelfAdjoint.coe_realPart_add_I_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsSelfAdjoint.coe_realPart_add_I_smul

/--
info: 'IsSelfAdjoint.coe_imaginaryPart_add_I_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsSelfAdjoint.coe_imaginaryPart_add_I_smul

/--
info: 'Pi.realPart_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pi.realPart_apply

/--
info: 'Pi.imaginaryPart_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Pi.imaginaryPart_apply

/--
info: 'Submodule.mem_span_complex_iff_of_le_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Submodule.mem_span_complex_iff_of_le_selfAdjoint

/-! ### `ForMathlib.LinearAlgebra.Complex.Trace` -/

/--
info: 'ComplexStarModule.decomposeProdSelfAdjoint_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ComplexStarModule.decomposeProdSelfAdjoint_symm_apply

/--
info: 'ComplexStarModule.coe_decomposeProdSelfAdjoint_apply_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ComplexStarModule.coe_decomposeProdSelfAdjoint_apply_fst

/--
info: 'ComplexStarModule.coe_decomposeProdSelfAdjoint_apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ComplexStarModule.coe_decomposeProdSelfAdjoint_apply_snd

/--
info: 'LinearMap.map_realPart_of_map_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.map_realPart_of_map_star

/--
info: 'LinearMap.map_imaginaryPart_of_map_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.map_imaginaryPart_of_map_star

/--
info: 'LinearMap.isSelfAdjoint_apply_of_map_star' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.isSelfAdjoint_apply_of_map_star

/--
info: 'LinearMap.trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.trace_restrictScalars_eq_two_mul_trace_restrict_selfAdjoint

/--
info: 'LinearMap.re_trace_eq_trace_restrict_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.re_trace_eq_trace_restrict_selfAdjoint

/--
info: 'LinearMap.re_trace_eq_trace_restrict_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.re_trace_eq_trace_restrict_of_le

/--
info: 'Matrix.IsHermitian.im_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.im_trace

/-! ### `ForMathlib.LinearAlgebra.Determinant` -/

/--
info: 'LinearMap.toMatrix_prod_eq_fromBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.toMatrix_prod_eq_fromBlocks

/--
info: 'LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_mul_of_fst_comp_comp_inr_eq_zero

/--
info: 'LinearMap.det_eq_mul_of_snd_comp_comp_inl_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_mul_of_snd_comp_comp_inl_eq_zero

/--
info: 'LinearMap.det_eq_of_fst_comp_eq_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_of_fst_comp_eq_fst

/--
info: 'LinearMap.det_eq_of_snd_comp_eq_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_of_snd_comp_eq_snd

/--
info: 'LinearMap.det_eq_det_mul_det_of_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_det_mul_det_of_surjective

/-! ### `ForMathlib.LinearAlgebra.FiberChart` -/

/--
info: 'LinearMap.apply_fiberChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.apply_fiberChart

/--
info: 'LinearMap.coe_fst_fiberChart_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.coe_fst_fiberChart_symm_apply

/--
info: 'LinearMap.exists_rightInverse_iff_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.exists_rightInverse_iff_surjective

/--
info: 'LinearMap.fiberChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberChart

/--
info: 'LinearMap.fiberChart_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberChart_apply

/--
info: 'LinearMap.fiberChart_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberChart_symm_apply

/--
info: 'LinearMap.snd_fiberChart_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.snd_fiberChart_symm_apply

/--
info: 'LinearMap.sub_apply_mem_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.sub_apply_mem_ker

/-! ### `ForMathlib.LinearAlgebra.FiniteDimensional.Basic` -/

/--
info: 'LinearMap.mapsTo_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.mapsTo_of_leftInverse

/--
info: 'ContinuousLinearMap.ringInverse_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.ringInverse_apply_apply

/--
info: 'ContinuousLinearMap.mapsTo_ringInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.mapsTo_ringInverse

/-! ### `ForMathlib.LinearAlgebra.Matrix.NonsingularInverse` -/

/--
info: 'Matrix.map_nonsing_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.map_nonsing_inv

/--
info: 'Matrix.map_nonsing_inv₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.map_nonsing_inv₀

/-! ### `ForMathlib.LinearAlgebra.Matrix.PosDef` -/

/--
info: 'QuadraticMap.PosDef.posDef_toMatrix_associated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.posDef_toMatrix_associated

/-! ### `ForMathlib.LinearAlgebra.QuadraticForm.Basic` -/

/--
info: 'QuadraticMap.PosDef.comp_of_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.comp_of_injective

/--
info: 'QuadraticForm.nondegenerate_associated_of_anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.nondegenerate_associated_of_anisotropic

/--
info: 'QuadraticMap.PosDef.nondegenerate_associated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.nondegenerate_associated

/--
info: 'QuadraticForm.apply_eq_dotProduct_toMatrix'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.apply_eq_dotProduct_toMatrix'

/--
info: 'QuadraticForm.toMatrix'_comp_equivFun_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.toMatrix'_comp_equivFun_symm

/--
info: 'QuadraticForm.apply_eq_dotProduct_toMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.apply_eq_dotProduct_toMatrix

/--
info: 'QuadraticForm.exists_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.exists_posDef

/-! ### `ForMathlib.LinearAlgebra.Trace` -/

/--
info: 'LinearMap.trace_restrictScalars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.trace_restrictScalars

/--
info: 'LinearMap.trace_restrict_eq_trace_restrict_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.trace_restrict_eq_trace_restrict_of_le

/--
info: 'Matrix.stdBasis_repr_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.stdBasis_repr_apply

/--
info: 'Matrix.IsHermitian.isSelfAdjoint_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.IsHermitian.isSelfAdjoint_trace

/--
info: 'Matrix.trace_mulLeft_comp_mulRight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.trace_mulLeft_comp_mulRight

/-! ### `ForMathlib.Logic.Relation` -/

/--
info: 'Relation.ReflTransGen.exists_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Relation.ReflTransGen.exists_boundary
