import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.InvariantInner
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
import CoreLean.WilsonLoop.ForMathlib.Data.Int.Div
import CoreLean.WilsonLoop.ForMathlib.Data.Sym.Basic
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Properties
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiberChart
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic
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

/-! ### `ForMathlib.Logic.Relation` -/

/--
info: 'Relation.ReflTransGen.exists_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Relation.ReflTransGen.exists_boundary
