import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.FiberArgmin
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Prod
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.FiberIntegral
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.FiberIntegral.InnerProductSpace
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Tilted
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplit
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition
import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Axiom guards: general lemmas, measure theory and probability

`#guard_msgs` checks of `#print axioms` for the results of the folders `MeasureTheory/` and
`Probability/` of `CoreLean/WilsonLoop/ForMathlib/`, lemmas within Mathlib's scope which Mathlib
does not state. The guards are grouped by the module which declares the result; each fails the
build if the list of axioms of the declaration changes.
-/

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

/-! ### `ForMathlib.MeasureTheory.Group.Prod` -/

/--
info: 'MeasureTheory.measurePreserving_add_comp_snd_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_add_comp_snd_prod

/--
info: 'MeasureTheory.measurePreserving_mul_comp_snd_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_mul_comp_snd_prod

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

/-! ### `ForMathlib.MeasureTheory.Integral.FiberIntegral` -/

/--
info: 'LinearMap.ae_fiberMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.ae_fiberMeasure

/--
info: 'LinearMap.fiberIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral

/--
info: 'LinearMap.fiberIntegral_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_add

/--
info: 'LinearMap.fiberIntegral_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_congr

/--
info: 'LinearMap.fiberIntegral_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_def

/--
info: 'LinearMap.fiberIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_eq

/--
info: 'LinearMap.fiberIntegral_eq_fiberChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_eq_fiberChart

/--
info: 'LinearMap.fiberIntegral_eq_of_coprod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_eq_of_coprod

/--
info: 'LinearMap.fiberIntegral_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_mono

/--
info: 'LinearMap.fiberIntegral_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_neg

/--
info: 'LinearMap.fiberIntegral_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_nonneg

/--
info: 'LinearMap.fiberIntegral_of_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_of_not_surjective

/--
info: 'LinearMap.fiberIntegral_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_smul

/--
info: 'LinearMap.fiberMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberMeasure

/--
info: 'LinearMap.fiberMeasure_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberMeasure_eq

/--
info: 'LinearMap.fiberMeasure_eq_fiberChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberMeasure_eq_fiberChart

/--
info: 'LinearMap.fiberMeasure_of_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberMeasure_of_not_surjective

/--
info: 'LinearMap.integrable_fiberIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.integrable_fiberIntegral

/--
info: 'LinearMap.integral_fiberIntegral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.integral_fiberIntegral

/--
info: 'LinearMap.lintegral_lintegral_fiberMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.lintegral_lintegral_fiberMeasure

/--
info: 'LinearMap.fiberIntegral_eq_of_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_eq_of_triangular

/-! ### `ForMathlib.MeasureTheory.Integral.FiberIntegral.InnerProductSpace` -/

/--
info: 'LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral

/--
info: 'LinearMap.fiberMeasure_eq_inv_sqrt_det_smul_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.fiberMeasure_eq_inv_sqrt_det_smul_map

/-! ### `ForMathlib.MeasureTheory.Measure.Haar.InnerProductSpace` -/

/--
info: 'LinearIsometryEquiv.addHaarScalarFactor_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearIsometryEquiv.addHaarScalarFactor_eq_one

/-! ### `ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar` -/

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_eq_of_map_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_eq_of_map_symm

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_ne_zero

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_pos

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_prodCongr

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_refl

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_self_eq_addEquivAddHaarChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_self_eq_addEquivAddHaarChar

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_symm

/--
info: 'ContinuousAddEquiv.addHaarScalarFactor_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.addHaarScalarFactor_trans

/--
info: 'ContinuousAddEquiv.integrable_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.integrable_comp_iff

/--
info: 'ContinuousAddEquiv.integral_comp_eq_inv_addHaarScalarFactor_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.integral_comp_eq_inv_addHaarScalarFactor_smul

/--
info: 'ContinuousAddEquiv.map_eq_inv_addHaarScalarFactor_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.map_eq_inv_addHaarScalarFactor_smul

/--
info: 'ContinuousAddEquiv.map_symm_eq_addHaarScalarFactor_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.map_symm_eq_addHaarScalarFactor_smul

/--
info: 'ContinuousAddEquiv.measure_image_eq_addHaarScalarFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.measure_image_eq_addHaarScalarFactor_mul

/--
info: 'ContinuousMulEquiv.haarScalarFactor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor

/--
info: 'ContinuousMulEquiv.haarScalarFactor_eq_of_map_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_eq_of_map_symm

/--
info: 'ContinuousMulEquiv.haarScalarFactor_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_ne_zero

/--
info: 'ContinuousMulEquiv.haarScalarFactor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_pos

/--
info: 'ContinuousMulEquiv.haarScalarFactor_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_prodCongr

/--
info: 'ContinuousMulEquiv.haarScalarFactor_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_refl

/--
info: 'ContinuousMulEquiv.haarScalarFactor_self_eq_mulEquivHaarChar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_self_eq_mulEquivHaarChar

/--
info: 'ContinuousMulEquiv.haarScalarFactor_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_symm

/--
info: 'ContinuousMulEquiv.haarScalarFactor_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.haarScalarFactor_trans

/--
info: 'ContinuousMulEquiv.integrable_comp_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.integrable_comp_iff

/--
info: 'ContinuousMulEquiv.integral_comp_eq_inv_haarScalarFactor_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.integral_comp_eq_inv_haarScalarFactor_smul

/--
info: 'ContinuousMulEquiv.map_eq_inv_haarScalarFactor_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.map_eq_inv_haarScalarFactor_smul

/--
info: 'ContinuousMulEquiv.map_symm_eq_haarScalarFactor_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.map_symm_eq_haarScalarFactor_smul

/--
info: 'ContinuousMulEquiv.measure_image_eq_haarScalarFactor_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.measure_image_eq_haarScalarFactor_mul

/--
info: 'MeasureTheory.MeasurePreserving.addHaarScalarFactor_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.MeasurePreserving.addHaarScalarFactor_eq_one

/--
info: 'MeasureTheory.MeasurePreserving.haarScalarFactor_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.MeasurePreserving.haarScalarFactor_eq_one

/-! ### `ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar` -/

/--
info: 'ContinuousLinearEquiv.coe_addEquivAddHaarChar_eq_abs_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.coe_addEquivAddHaarChar_eq_abs_det

/--
info: 'ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det

/--
info: 'ContinuousLinearEquiv.addHaarScalarFactor_skewProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.addHaarScalarFactor_skewProd

/--
info: 'Module.Basis.measurePreserving_equivFunL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.measurePreserving_equivFunL

/--
info: 'Module.Basis.integral_addHaar_eq_integral_equivFun_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.integral_addHaar_eq_integral_equivFun_symm

/--
info: 'Module.Basis.measureReal_parallelepiped_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.measureReal_parallelepiped_pos

/--
info: 'Module.Basis.integral_eq_smul_integral_equivFun_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.integral_eq_smul_integral_equivFun_symm

/--
info: 'Module.Basis.integrable_iff_integrable_equivFun_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.integrable_iff_integrable_equivFun_symm

/--
info: 'Module.Basis.aestronglyMeasurable_iff_equivFun_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.aestronglyMeasurable_iff_equivFun_symm

/--
info: 'Module.Basis.measure_parallelepiped_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.measure_parallelepiped_pos

/--
info: 'Module.Basis.measure_parallelepiped_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.measure_parallelepiped_lt_top

/--
info: 'Module.Basis.eq_measure_parallelepiped_smul_addHaar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.eq_measure_parallelepiped_smul_addHaar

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

/-! ### `ForMathlib.MeasureTheory.PiSumSplit` -/

/--
info: 'Equiv.piSumSplit_symm_apply_inl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Equiv.piSumSplit_symm_apply_inl

/--
info: 'Equiv.piSumSplit_symm_apply_inr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Equiv.piSumSplit_symm_apply_inr

/--
info: 'Equiv.continuous_piSumSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Equiv.continuous_piSumSplit

/--
info: 'Equiv.continuous_piSumSplit_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Equiv.continuous_piSumSplit_symm

/--
info: 'MeasureTheory.measurePreserving_piSumSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_piSumSplit

/--
info: 'MeasureTheory.volume_measurePreserving_piSumSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.volume_measurePreserving_piSumSplit

/--
info: 'ContinuousLinearMap.piInr_apply_inl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.piInr_apply_inl

/--
info: 'ContinuousLinearMap.piInr_apply_inr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.piInr_apply_inr

/--
info: 'ContinuousLinearMap.coe_piInr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.coe_piInr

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
