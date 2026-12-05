import CoreLean.WilsonLoop.Core.DensityExpansion
import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.PairFamilies
import CoreLean.WilsonLoop.Core.Pairs
import CoreLean.WilsonLoop.Core.TermExpansion
import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# Axiom guards: CoreDensities

The guards of the densities of the Core (`def:density`): the expansions of a measure into
terms, their masses, weights and term expectations (`Core/TermExpansion.lean`), and the labelled
terms of a density with the local form of their measures (`Core/DensityExpansion.lean`).  The
guards are grouped by the module which declares the result; each fails the build if the list of
axioms of the declaration changes.
-/

/-! ### `Core.DensityExpansion` -/

/--
info: 'CoreLean.WilsonLoop.DensityExpansion.toMeasure_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityExpansion.toMeasure_apply_univ

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.isLocalOn_ofWithDensity_haarField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.isLocalOn_ofWithDensity_haarField

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsLocalOn.isHaarOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsLocalOn.isHaarOn

/-! ### `Core.EffectiveTerms` -/

/--
info: 'CoreLean.WilsonLoop.RegularFamily.IsRegular.isRegularAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.IsRegular.isRegularAlong

/--
info: 'CoreLean.WilsonLoop.RegularFamily.TranslationCovariant.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.TranslationCovariant.mono

/--
info: 'CoreLean.WilsonLoop.RTermFamily.sites_vadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RTermFamily.sites_vadd

/--
info: 'CoreLean.WilsonLoop.CubeGrid.mem_pointsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.mem_pointsIn

/--
info: 'CoreLean.WilsonLoop.CubeGrid.pointsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.pointsIn_mono

/--
info: 'CoreLean.WilsonLoop.FitsHalfTorus.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FitsHalfTorus.mono

/--
info: 'CoreLean.WilsonLoop.PairOn.IsRealOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsRealOn.mono

/-! ### `Core.PairFamilies` -/

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.holomorphicAlongFamilies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.holomorphicAlongFamilies

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.anti

/--
info: 'CoreLean.WilsonLoop.PairOn.HolomorphicOn.holomorphicAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.HolomorphicOn.holomorphicAlong

/-! ### `Core.Pairs` -/

/--
info: 'CoreLean.GaugeGroup.mem_lie_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lie_iff

/--
info: 'CoreLean.GaugeGroup.piProj_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.piProj_mem_lie

/--
info: 'CoreLean.GaugeGroup.LieInput.sum_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieInput.sum_mem

/--
info: 'CoreLean.GaugeGroup.LieInput.sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieInput.sub_mem

/--
info: 'CoreLean.imW_conjTranspose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.imW_conjTranspose

/--
info: 'CoreLean.LatticeKappa.IsGField.isGaugeField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticeKappa.IsGField.isGaugeField

/--
info: 'CoreLean.curv_mem_lie_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.curv_mem_lie_of_isGField

/--
info: 'CoreLean.current_mem_lie_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.current_mem_lie_of_isGField

/--
info: 'CoreLean.WilsonLoop.mem_bondsIn_vadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_bondsIn_vadd

/--
info: 'CoreLean.WilsonLoop.PairOn.toAmbient_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.toAmbient_injective

/--
info: 'CoreLean.WilsonLoop.PairOn.gauge_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.gauge_gauge

/--
info: 'CoreLean.WilsonLoop.PairOn.gauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.gauge_one

/--
info: 'CoreLean.WilsonLoop.PairOn.IsComplex.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsComplex.gauge

/--
info: 'CoreLean.WilsonLoop.PairOn.IsReal.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsReal.gauge

/--
info: 'CoreLean.WilsonLoop.PairOn.isReal_ofCurrent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.isReal_ofCurrent

/--
info: 'CoreLean.WilsonLoop.PairOn.translate_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.translate_gauge

/--
info: 'CoreLean.WilsonLoop.PairOn.IsComplex.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsComplex.translate

/--
info: 'CoreLean.WilsonLoop.PairOn.IsReal.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsReal.translate

/--
info: 'CoreLean.WilsonLoop.PairOn.translate_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.translate_zero

/--
info: 'CoreLean.WilsonLoop.PairOn.translate_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.translate_translate

/-! ### `Core.TermExpansion` -/

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.toMeasure_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.toMeasure_apply_univ

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.mass_toReal_smul_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.mass_toReal_smul_expect

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.norm_expect_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.norm_expect_le

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.expect_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.expect_const

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.integral_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.integral_toMeasure

/--
info: 'CoreLean.WilsonLoop.TermExpansion.toMeasure_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.toMeasure_apply_univ

/--
info: 'CoreLean.WilsonLoop.TermExpansion.hasSum_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.hasSum_weight

/--
info: 'CoreLean.WilsonLoop.TermExpansion.weight_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.weight_eq_zero_iff

/--
info: 'CoreLean.WilsonLoop.TermExpansion.hasSum_weight_smul_expect_of_hasSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.hasSum_weight_smul_expect_of_hasSum

/--
info: 'CoreLean.WilsonLoop.TermExpansion.hasSum_weight_smul_expect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.hasSum_weight_smul_expect

/--
info: 'CoreLean.WilsonLoop.TermExpansion.norm_tsum_weight_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.norm_tsum_weight_smul_le

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.lintegral_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.lintegral_toMeasure

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.toMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.toMeasure_apply

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.expect_eq_integral_cond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.expect_eq_integral_cond

/--
info: 'CoreLean.WilsonLoop.TermExpansion.lintegral_toMeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermExpansion.lintegral_toMeasure

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.isPositive_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.isPositive_iff

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.coe_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.coe_density

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.density_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.density_eq

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.complexMeasure_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.complexMeasure_apply

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.integral_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.integral_weighted

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.density_ofWithDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.density_ofWithDensity

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.isPositive_ofWithDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.isPositive_ofWithDensity

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.measurable_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.measurable_density

/-! ### `Proof.LatticeSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.image_translation_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.image_translation_site
