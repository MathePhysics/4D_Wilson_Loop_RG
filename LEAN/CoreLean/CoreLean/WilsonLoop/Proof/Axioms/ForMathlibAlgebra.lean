import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
import CoreLean.WilsonLoop.ForMathlib.Data.Int.Div
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Properties
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Module
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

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
