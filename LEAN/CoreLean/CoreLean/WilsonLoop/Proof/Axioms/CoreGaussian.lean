import CoreLean.WilsonLoop.Core.FluctuationGaussian
import CoreLean.WilsonLoop.Core.GaussianFormBridge

/-!
# Axiom guards: the Gaussian measure of a form and the fluctuation fields

The results connecting the Gaussian measure `exp(-Q/2) dx / Z` of a quadratic form
(`ProbabilityTheory.gaussianOfForm`) with upstream's density measure, with Mathlib's
`multivariateGaussian` and with upstream's normalised Gaussian (`Core/GaussianFormBridge.lean`), and
the fluctuation fields `T → F` of the Core with their pairing, the operator and the covariance of a
form, its kernels and its orthonormal coordinates (`def:unit-form`(iii)).  The guards are grouped by
the module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.FluctuationGaussian` -/

/--
info: 'CoreLean.WilsonLoop.fluctPairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_apply

/--
info: 'CoreLean.WilsonLoop.fluctPairing_apply_eq_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_apply_eq_inner

/--
info: 'CoreLean.WilsonLoop.fluctPairing_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_comm

/--
info: 'CoreLean.WilsonLoop.fluctPairing_self_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_self_pos

/--
info: 'CoreLean.WilsonLoop.fluctPairing_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_nondegenerate

/--
info: 'CoreLean.WilsonLoop.fluctPairing_formOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_formOperator

/--
info: 'CoreLean.WilsonLoop.fluctPairing_formOperator_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_formOperator_self

/--
info: 'CoreLean.WilsonLoop.isUnit_formOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isUnit_formOperator

/--
info: 'CoreLean.WilsonLoop.formCovariance_eq_symmCompOfNondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_eq_symmCompOfNondegenerate

/--
info: 'CoreLean.WilsonLoop.formCovariance_formOperator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_formOperator

/--
info: 'CoreLean.WilsonLoop.formOperator_formCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formOperator_formCovariance

/--
info: 'CoreLean.WilsonLoop.formCovariance_formOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formCovariance_formOperator_apply

/--
info: 'CoreLean.WilsonLoop.formOperator_formCovariance_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.formOperator_formCovariance_apply

/--
info: 'CoreLean.WilsonLoop.polar_formCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polar_formCovariance

/--
info: 'CoreLean.WilsonLoop.blockKernel_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockKernel_apply

/--
info: 'CoreLean.WilsonLoop.blockKernel_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockKernel_sum

/--
info: 'CoreLean.WilsonLoop.piOrthonormalCoords_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.piOrthonormalCoords_apply

/--
info: 'CoreLean.WilsonLoop.fluctPairing_eq_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_eq_dotProduct

/--
info: 'CoreLean.WilsonLoop.toMatrix'_comp_piOrthonormalCoords_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toMatrix'_comp_piOrthonormalCoords_symm

/--
info: 'CoreLean.WilsonLoop.map_gaussianOfForm_eq_multivariateGaussian_formCovariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.map_gaussianOfForm_eq_multivariateGaussian_formCovariance

/-! ### `Core.GaussianFormBridge` -/

/--
info: 'ProbabilityTheory.gdens_toMatrix'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gdens_toMatrix'

/--
info: 'ProbabilityTheory.integral_exp_neg_half_eq_inv_re_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.integral_exp_neg_half_eq_inv_re_root

/--
info: 'ProbabilityTheory.gaussianOfForm_eq_gaussM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.gaussianOfForm_eq_gaussM

/--
info: 'ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian

/--
info: 'ProbabilityTheory.retainedFluctuationMeasure_eq_gaussianOfForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ProbabilityTheory.retainedFluctuationMeasure_eq_gaussianOfForm
