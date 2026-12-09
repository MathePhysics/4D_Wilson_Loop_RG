import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.SphereMoments
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.SphereMomentsBilinear
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Axiom guards: polar coordinates, spherical shells and spherical moments

`#guard_msgs` checks of `#print axioms` for the results of
`ForMathlib/MeasureTheory/Constructions/HaarToSphere.lean` (polar coordinates for an additive Haar
measure, integrals over spherical shells, invariance of the sphere measure), the linear isometries
of `ForMathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean` which it uses, and
`ForMathlib/MeasureTheory/Integral/SphereMoments.lean` (the spherical moments of orders 2 and 4),
with their vector-valued forms for linear and bilinear maps
(`ForMathlib/MeasureTheory/Integral/SphereMomentsBilinear.lean`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `ForMathlib.MeasureTheory.Constructions.HaarToSphere` -/

/--
info: 'MeasureTheory.Measure.integral_volumeIoiPow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.integral_volumeIoiPow

/--
info: 'MeasureTheory.integrable_iff_integrable_prod_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integrable_iff_integrable_prod_toSphere

/--
info: 'MeasureTheory.integral_eq_integral_prod_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_eq_integral_prod_toSphere

/--
info: 'MeasureTheory.integral_eq_integral_toSphere_integral_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_eq_integral_toSphere_integral_Ioi

/--
info: 'MeasureTheory.quasiMeasurePreserving_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.quasiMeasurePreserving_norm

/--
info: 'MeasureTheory.preimage_norm_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.preimage_norm_ae_eq

/--
info: 'MeasureTheory.setIntegral_preimage_norm_of_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_of_smul

/--
info: 'MeasureTheory.setIntegral_preimage_norm_of_homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_of_homogeneous

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_of_homogeneous_neg_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioc_of_homogeneous_neg_finrank

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioo_of_homogeneous_neg_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioo_of_homogeneous_neg_finrank

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_inv_norm_pow_smul_of_homogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioc_inv_norm_pow_smul_of_homogeneous

/--
info: 'MeasureTheory.setIntegral_preimage_norm_fun_norm'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_fun_norm'

/--
info: 'MeasureTheory.setIntegral_preimage_norm_fun_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_fun_norm

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioc_rpow

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_rpow_neg_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioc_rpow_neg_finrank

/--
info: 'MeasureTheory.setIntegral_ball_norm_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_ball_norm_rpow

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioi_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioi_rpow

/--
info: 'MeasureTheory.integrableOn_ball_norm_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integrableOn_ball_norm_rpow

/--
info: 'LinearIsometryEquiv.measurePreserving_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearIsometryEquiv.measurePreserving_toSphere

/--
info: 'MeasureTheory.integral_toSphere_comp_linearIsometryEquiv'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_toSphere_comp_linearIsometryEquiv'

/--
info: 'MeasureTheory.integral_toSphere_comp_linearIsometryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_toSphere_comp_linearIsometryEquiv

/--
info: 'MeasureTheory.Measure.toSphere.instIsNegInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.toSphere.instIsNegInvariant

/--
info: 'MeasureTheory.integral_toSphere_comp_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_toSphere_comp_neg

/--
info: 'MeasureTheory.integral_toSphere_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_toSphere_eq_zero_of_odd

/--
info: 'MeasureTheory.integrableOn_preimage_norm_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integrableOn_preimage_norm_of_continuousOn

/--
info: 'Continuous.integrable_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Continuous.integrable_toSphere

/--
info: 'MeasureTheory.integrableOn_preimage_norm_of_continuousOn_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integrableOn_preimage_norm_of_continuousOn_Icc

/-! ### `ForMathlib.MeasureTheory.Integral.SphereMoments` -/

/--
info: 'MeasureTheory.integral_inner_pow_toSphere_of_norm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_pow_toSphere_of_norm_eq

/--
info: 'MeasureTheory.integral_inner_pow_toSphere_eq_norm_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_pow_toSphere_eq_norm_pow_mul

/--
info: 'MeasureTheory.integral_inner_pow_toSphere_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_pow_toSphere_of_odd

/--
info: 'MeasureTheory.integral_inner_sq_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_sq_toSphere

/--
info: 'MeasureTheory.integral_inner_mul_inner_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_mul_inner_toSphere

/--
info: 'MeasureTheory.integral_inner_pow_four_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_pow_four_toSphere

/--
info: 'MeasureTheory.integral_inner_sq_mul_inner_sq_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_sq_mul_inner_sq_toSphere

/--
info: 'MeasureTheory.integral_inner_mul_inner_mul_inner_mul_inner_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_mul_inner_mul_inner_mul_inner_toSphere

/--
info: 'OrthonormalBasis.integral_inner_mul_inner_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.integral_inner_mul_inner_toSphere

/--
info: 'OrthonormalBasis.integral_inner_mul_inner_mul_inner_mul_inner_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.integral_inner_mul_inner_mul_inner_mul_inner_toSphere

/--
info: 'EuclideanSpace.integral_apply_mul_apply_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.integral_apply_mul_apply_toSphere

/--
info: 'EuclideanSpace.integral_apply_mul_apply_mul_apply_mul_apply_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.integral_apply_mul_apply_mul_apply_mul_apply_toSphere

/--
info: 'MeasureTheory.average_inner_mul_inner_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.average_inner_mul_inner_toSphere

/--
info: 'MeasureTheory.average_inner_mul_inner_mul_inner_mul_inner_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.average_inner_mul_inner_mul_inner_mul_inner_toSphere

/--
info: 'OrthonormalBasis.average_inner_mul_inner_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.average_inner_mul_inner_toSphere

/--
info: 'OrthonormalBasis.average_inner_mul_inner_mul_inner_mul_inner_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.average_inner_mul_inner_mul_inner_mul_inner_toSphere

/--
info: 'EuclideanSpace.average_apply_mul_apply_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.average_apply_mul_apply_toSphere

/--
info: 'EuclideanSpace.average_apply_mul_apply_mul_apply_mul_apply_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms EuclideanSpace.average_apply_mul_apply_mul_apply_mul_apply_toSphere

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_inner_mul_inner_div_norm_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioc_inner_mul_inner_div_norm_pow

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_inner_sq_div_norm_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.setIntegral_preimage_norm_Ioc_inner_sq_div_norm_pow

/--
info: 'MeasureTheory.setIntegral_preimage_norm_Ioc_inner_mul_inner_mul_inner_mul_inner_div_norm_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MeasureTheory.setIntegral_preimage_norm_Ioc_inner_mul_inner_mul_inner_mul_inner_div_norm_pow

/--
info: 'InnerProductSpace.volume_toSphere_real_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.volume_toSphere_real_univ

/--
info: 'InnerProductSpace.volume_toSphere_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.volume_toSphere_univ

/--
info: 'InnerProductSpace.volume_toSphere_real_univ_of_dim_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.volume_toSphere_real_univ_of_dim_even

/--
info: 'InnerProductSpace.volume_toSphere_real_univ_of_dim_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.volume_toSphere_real_univ_of_dim_odd

/--
info: 'InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four

/--
info: 'MeasureTheory.Measure.toSphere_real_univ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.toSphere_real_univ_pos

/--
info: 'MeasureTheory.Measure.toSphere_real_univ_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.toSphere_real_univ_ne_zero

/-! ### `ForMathlib.MeasureTheory.Integral.SphereMomentsBilinear` -/

/--
info: 'MeasureTheory.integral_inner_smul_apply_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_smul_apply_toSphere

/--
info: 'MeasureTheory.integral_apply_apply_toSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_apply_apply_toSphere

/--
info: 'MeasureTheory.integral_inner_mul_inner_smul_apply_apply_toSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_inner_mul_inner_smul_apply_apply_toSphere

/-! ### `ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar` -/

/--
info: 'LinearIsometryEquiv.measurePreserving_addHaar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearIsometryEquiv.measurePreserving_addHaar

/--
info: 'LinearIsometryEquiv.addHaarScalarFactor_self_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearIsometryEquiv.addHaarScalarFactor_self_eq_one

/--
info: 'LinearIsometryEquiv.abs_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearIsometryEquiv.abs_det
