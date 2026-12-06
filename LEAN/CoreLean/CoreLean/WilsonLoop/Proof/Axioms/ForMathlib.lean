import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Constructions
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.ImplicitFunction
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.IsolatedZeros
import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Uniqueness
import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Analytic
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Prod
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LocallyUniformLimit
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.List
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.QuadraticForm
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Invertible
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
import CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Basic.Rel
import CoreLean.WilsonLoop.ForMathlib.Data.Int.Div
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Properties
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.FiberArgmin
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Tilted
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import CoreLean.WilsonLoop.ForMathlib.Topology.FiberArgmin
import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.Contracting
import CoreLean.WilsonLoop.ForMathlib.Topology.Polish
import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable

/-!
# Axiom guards: general lemmas (`ForMathlib/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/ForMathlib/`,
lemmas within Mathlib's scope which Mathlib does not state.  The guards are grouped by the module
which declares the result; each fails the build if the list of axioms of the declaration changes.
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

/-! ### `ForMathlib.Analysis.Analytic.Constructions` -/

/--
info: 'AnalyticAt.clm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.clm_apply

/--
info: 'AnalyticAt.clm_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.clm_comp

/-! ### `ForMathlib.Analysis.Analytic.ImplicitFunction` -/

/--
info: 'AnalyticAt.analyticAt_of_eventually_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.analyticAt_of_eventually_apply_eq

/--
info: 'analyticAt_of_isFixedPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_of_isFixedPt

/--
info: 'analyticAt_of_isFixedPt_of_norm_fderiv_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticAt_of_isFixedPt_of_norm_fderiv_lt_one

/--
info: 'analyticOnNhd_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms analyticOnNhd_of_isFixedPt_of_lipschitzOnWith

/-! ### `ForMathlib.Analysis.Analytic.IsolatedZeros` -/

/--
info: 'AnalyticOnNhd.mapsTo_of_frequently_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.mapsTo_of_frequently_mem

/-! ### `ForMathlib.Analysis.Analytic.Uniqueness` -/

/--
info: 'AnalyticOnNhd.mapsTo_of_eventually_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.mapsTo_of_eventually_mem

/-! ### `ForMathlib.Analysis.CStarAlgebra.Exponential` -/

/--
info: 'norm_exp_sub_one_le_of_forall_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_sub_one_le_of_forall_mem_unitary

/--
info: 'NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NormedSpace.norm_exp_sub_one_le_of_mem_skewAdjoint

/--
info: 'IsSelfAdjoint.norm_exp_I_smul_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsSelfAdjoint.norm_exp_I_smul_sub_one

/-! ### `ForMathlib.Analysis.Calculus.Deriv.Slope` -/

/--
info: 'HasDerivAt.mem_of_eventually_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms HasDerivAt.mem_of_eventually_mem

/--
info: 'fderiv_apply_mem_of_eventually_ofReal_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_mem_of_eventually_ofReal_smul_mem

/-! ### `ForMathlib.Analysis.Calculus.FDeriv.Analytic` -/

/--
info: 'AnalyticAt.fderiv_curry_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.fderiv_curry_right

/--
info: 'AnalyticAt.fderiv_curry_right_curry_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticAt.fderiv_curry_right_curry_left

/-! ### `ForMathlib.Analysis.Calculus.FDeriv.Prod` -/

/--
info: 'DifferentiableAt.fderiv_comp_prodMk_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms DifferentiableAt.fderiv_comp_prodMk_right

/-! ### `ForMathlib.Analysis.Complex.CauchyEstimates` -/

/--
info: 'ContDiffAt.iteratedDeriv_comp_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffAt.iteratedDeriv_comp_line

/--
info: 'ContDiffOn.iteratedDeriv_comp_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContDiffOn.iteratedDeriv_comp_line

/--
info: 'AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line

/--
info: 'AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball

/--
info: 'AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line

/-! ### `ForMathlib.Analysis.Complex.LocallyUniformLimit` -/

/--
info: 'norm_fderiv_le_of_forall_mem_ball_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_le_of_forall_mem_ball_norm_le

/--
info: 'Complex.differentiableOn_tsum_of_summable_norm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complex.differentiableOn_tsum_of_summable_norm'

/-! ### `ForMathlib.Analysis.Normed.Group.List` -/

/--
info: 'List.norm_sum_le_length_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_sum_le_length_mul

/-! ### `ForMathlib.Analysis.Normed.Module.QuadraticForm` -/

/--
info: 'QuadraticMap.continuous_of_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.continuous_of_finiteDimensional

/--
info: 'QuadraticMap.PosDef.exists_mul_norm_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticMap.PosDef.exists_mul_norm_sq_le

/-! ### `ForMathlib.Analysis.Normed.Operator.Invertible` -/

/--
info: 'ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one

/-! ### `ForMathlib.Analysis.Normed.Ring.Basic` -/

/--
info: 'Finset.norm_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.norm_prod_sub_prod_le

/--
info: 'List.norm_prod_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_prod_sub_one_le

/--
info: 'List.norm_prod_map_one_add_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_prod_map_one_add_sub_one_le

/--
info: 'List.norm_prod_sub_one_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_prod_sub_one_le_pow

/--
info: 'Units.norm_mul_inv_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.norm_mul_inv_sub_one_le

/--
info: 'Units.norm_inv_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.norm_inv_sub_one_le

/--
info: 'Units.norm_inv_mul_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.norm_inv_mul_sub_one_le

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

/-! ### `ForMathlib.MeasureTheory.BorelGraph` -/

/--
info: 'Measurable.measurableSet_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Measurable.measurableSet_graph

/--
info: 'measurable_of_measurableSet_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_of_measurableSet_graph

/--
info: 'measurable_iff_measurableSet_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_iff_measurableSet_graph

/--
info: 'measurable_of_unique_mem_measurableSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_of_unique_mem_measurableSet

/-! ### `ForMathlib.MeasureTheory.FiberArgmin` -/

/--
info: 'SetRel.measurableSet_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurableSet_preimage

/--
info: 'SetRel.measurable_fiberSublevelSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_fiberSublevelSup

/--
info: 'SetRel.measurable_fiberArgminSupOrTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_fiberArgminSupOrTop

/--
info: 'SetRel.measurable_fiberArgminSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_fiberArgminSup

/--
info: 'SetRel.measurable_of_mem_fiberArgmin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_of_mem_fiberArgmin

/-! ### `ForMathlib.MeasureTheory.Haar` -/

/--
info: 'MeasureTheory.Measure.isMulInvariant_eq_of_measure_univ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.isMulInvariant_eq_of_measure_univ_eq

/--
info: 'MeasureTheory.Measure.compactSpace_of_isMulLeftInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.compactSpace_of_isMulLeftInvariant

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_isFiniteMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_isFiniteMeasure

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_isFiniteMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_isFiniteMeasure

/-! ### `ForMathlib.MeasureTheory.Integral` -/

/--
info: 'MeasureTheory.MeasurePreserving.integral_comp_of_aestronglyMeasurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.MeasurePreserving.integral_comp_of_aestronglyMeasurable

/-! ### `ForMathlib.MeasureTheory.Measure.Tilted` -/

/--
info: 'MeasureTheory.Measure.tilted_smul_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.tilted_smul_measure

/--
info: 'MeasureTheory.Measure.map_tilted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.map_tilted

/--
info: 'MeasureTheory.Measure.tilted_eq_withDensity_div_lintegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.tilted_eq_withDensity_div_lintegral

/-! ### `ForMathlib.MeasureTheory.ProductPi` -/

/--
info: 'MeasureTheory.measurePreserving_curry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_curry

/--
info: 'MeasureTheory.measurePreserving_piCurry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_piCurry

/--
info: 'Measurable.set_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Measurable.set_piecewise

/--
info: 'MeasurableEquiv.coe_piCongrLeft_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasurableEquiv.coe_piCongrLeft_symm

/--
info: 'MeasureTheory.measurePreserving_prodMk_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_prodMk_piecewise

/--
info: 'MeasureTheory.measurePreserving_prodMk_piecewise_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_prodMk_piecewise_self

/--
info: 'measurable_set_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_set_piecewise

/-! ### `ForMathlib.MeasureTheory.SoftPartition` -/

/--
info: 'Finset.measurable_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.measurable_powersetWeight

/--
info: 'MeasureTheory.Measure.sum_withDensity_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.sum_withDensity_powersetWeight

/--
info: 'MeasureTheory.Measure.withDensity_powersetWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.withDensity_powersetWeight_le

/--
info: 'MeasureTheory.ae_withDensity_powersetWeight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.ae_withDensity_powersetWeight_ne_zero

/--
info: 'MeasureTheory.sum_integral_powersetWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.sum_integral_powersetWeight_smul

/--
info: 'MeasureTheory.sum_withDensityᵥ_powersetWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.sum_withDensityᵥ_powersetWeight_smul

/--
info: 'Finset.aemeasurable_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.aemeasurable_powersetWeight

/-! ### `ForMathlib.Probability.GaussianForm` -/

/--
info: 'ProbabilityTheory.gaussianOfForm_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gaussianOfForm_def

/--
info: 'ProbabilityTheory.integral_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_gaussianOfForm

/--
info: 'ProbabilityTheory.gaussianOfForm_of_not_integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gaussianOfForm_of_not_integrable

/--
info: 'ProbabilityTheory.integrable_exp_neg_half_of_posDef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integrable_exp_neg_half_of_posDef

/--
info: 'ProbabilityTheory.tilted_eq_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.tilted_eq_gaussianOfForm

/--
info: 'ProbabilityTheory.withDensity_eq_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.withDensity_eq_gaussianOfForm

/--
info: 'ProbabilityTheory.isProbabilityMeasure_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.isProbabilityMeasure_gaussianOfForm

/--
info: 'ProbabilityTheory.integral_exp_associated_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_exp_associated_gaussianOfForm

/--
info: 'ProbabilityTheory.map_gaussianOfForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.map_gaussianOfForm

/-! ### `ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible` -/

/--
info: 'ContinuousLinearMap.isInvertible_iff_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isInvertible_iff_isUnit

/--
info: 'ContinuousLinearMap.IsInvertible.isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInvertible.isUnit

/--
info: 'IsUnit.isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsUnit.isInvertible

/-! ### `ForMathlib.Topology.FiberArgmin` -/

/--
info: 'SetRel.isClosed_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isClosed_preimage

/--
info: 'SetRel.isClosed_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isClosed_dom

/--
info: 'SetRel.fiberArgmin_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.fiberArgmin_nonempty_iff

/--
info: 'SetRel.isCompact_fiberArgmin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isCompact_fiberArgmin

/--
info: 'SetRel.lowerSemicontinuous_fiberInf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.lowerSemicontinuous_fiberInf

/--
info: 'SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop

/--
info: 'SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup

/--
info: 'SetRel.fiberArgminSupOrTop_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.fiberArgminSupOrTop_eq_of_equiv

/--
info: 'SetRel.mem_fiberArgmin' does not depend on any axioms
-/
#guard_msgs in
#print axioms SetRel.mem_fiberArgmin

/--
info: 'SetRel.mem_fiberArgmin_iff_isMinOn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.mem_fiberArgmin_iff_isMinOn

/-! ### `ForMathlib.Topology.MetricSpace.Contracting` -/

/--
info: 'LipschitzOnWith.dist_le_of_isFixedPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LipschitzOnWith.dist_le_of_isFixedPt

/--
info: 'continuousAt_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_of_isFixedPt_of_lipschitzOnWith

/--
info: 'LipschitzOnWith.mem_of_isFixedPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LipschitzOnWith.mem_of_isFixedPt

/-! ### `ForMathlib.Topology.Polish` -/

/--
info: 'PolishSpace.of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PolishSpace.of_compactSpace

/--
info: 'Units.instMetrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.instMetrizableSpace

/-! ### `ForMathlib.Topology.SecondCountable` -/

/--
info: 'Units.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.instSecondCountableTopology

/--
info: 'MulOpposite.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MulOpposite.instSecondCountableTopology

/--
info: 'Matrix.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.instSecondCountableTopology

/--
info: 'Subtype.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Subtype.instSecondCountableTopology
