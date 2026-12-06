import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.BorelGraph
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.FiberArgmin
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Tilted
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
