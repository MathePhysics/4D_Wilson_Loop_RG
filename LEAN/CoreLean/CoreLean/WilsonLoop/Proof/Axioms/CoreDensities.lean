import CoreLean.Algebra
import CoreLean.Hessian
import CoreLean.Lattice
import CoreLean.Projection
import CoreLean.WilsonLoop.Core.Density
import CoreLean.WilsonLoop.Core.DensityExpansion
import CoreLean.WilsonLoop.Core.EffectiveAction
import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.PairFamilies
import CoreLean.WilsonLoop.Core.Pairs
import CoreLean.WilsonLoop.Core.TermExpansion
import CoreLean.WilsonLoop.Proof.LatticeSymmetry

/-!
# Axiom guards: CoreDensities

The guards of the densities of the Core (`def:density`):

* the expansions of a measure into terms, their masses, weights and term expectations
  (`Core/TermExpansion.lean`);
* the labelled terms of a density with the local form of their measures
  (`Core/DensityExpansion.lean`);
* the pairs at which the terms of an effective action are read, with their translations and their
  holomorphic families (`Core/Pairs.lean`, `Core/PairFamilies.lean`, and the translations of the
  lattice in `Proof/LatticeSymmetry.lean`);
* the families of terms of an effective action (`Core/EffectiveTerms.lean`), and the effective
  action of a term with its integrand (`Core/EffectiveAction.lean`);
* the terms of a density with their data, the density predicate and the density `ϱ₀`
  (`Core/Density.lean`);
* the lemmas on upstream's Lie algebra, projection, plaquettes and current which the pairs use
  (`CoreLean.Algebra`, `CoreLean.Projection`, `CoreLean.Lattice`, `CoreLean.Hessian`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.Density` -/

/--
info: 'CoreLean.WilsonLoop.CoreTerm.isGField_backgroundConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.isGField_backgroundConfig

/--
info: 'CoreLean.WilsonLoop.DensitySpaces.mem_layerPairsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensitySpaces.mem_layerPairsIn

/--
info: 'CoreLean.WilsonLoop.CoreTerm.testFunction_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.testFunction_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.CoreTerm.testFunction_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.testFunction_mem_Icc

/--
info: 'CoreLean.WilsonLoop.CoreTerm.testFunction_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.testFunction_nonneg

/--
info: 'CoreLean.WilsonLoop.CoreTerm.measurable_testFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.measurable_testFunction

/--
info: 'CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.isPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.isPositive

/--
info: 'CoreLean.WilsonLoop.Density.IsDensity.isPositive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.IsDensity.isPositive

/--
info: 'CoreLean.WilsonLoop.Density.measurable_initialWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.measurable_initialWeight

/--
info: 'CoreLean.WilsonLoop.Density.backgroundConfig_initialTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.backgroundConfig_initialTerm

/--
info: 'CoreLean.WilsonLoop.Density.isDensityTerm_initialTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.isDensityTerm_initialTerm

/--
info: 'CoreLean.WilsonLoop.Density.isDensity_initial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.isDensity_initial

/--
info: 'CoreLean.WilsonLoop.DensitySpaces.mem_relicFamiliesIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensitySpaces.mem_relicFamiliesIn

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

/--
info: 'CoreLean.WilsonLoop.DensityTerm.haarBonds_subset_innerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.haarBonds_subset_innerBonds

/--
info: 'CoreLean.WilsonLoop.DensityTerm.haarBonds_eq_innerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.haarBonds_eq_innerBonds

/-! ### `Core.EffectiveAction` -/

/--
info: 'CoreLean.WilsonLoop.TermAction.im_sumIn_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.im_sumIn_eq_zero

/--
info: 'CoreLean.WilsonLoop.TermAction.im_eval_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.im_eval_eq_zero

/--
info: 'CoreLean.WilsonLoop.TermAction.im_relicPart_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.im_relicPart_eq_zero

/--
info: 'CoreLean.WilsonLoop.coreIntegrand_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.coreIntegrand_eq_ofReal

/--
info: 'CoreLean.WilsonLoop.coreIntegrand_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.coreIntegrand_nonneg

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.isPositive_of_coreIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.isPositive_of_coreIntegrand

/--
info: 'CoreLean.WilsonLoop.Measurable.coreIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Measurable.coreIntegrand

/--
info: 'CoreLean.WilsonLoop.TermAction.eval_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.eval_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.TermAction.relicPart_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.relicPart_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.TermAction.isRealOnReal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.isRealOnReal_zero

/--
info: 'CoreLean.WilsonLoop.TermAction.IsRealOnReal.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.IsRealOnReal.mono

/--
info: 'CoreLean.WilsonLoop.TermAction.IsRealOnReal.rTerm_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.IsRealOnReal.rTerm_succ

/--
info: 'CoreLean.WilsonLoop.TermAction.IsRealOnReal.boundary_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.IsRealOnReal.boundary_succ

/--
info: 'CoreLean.WilsonLoop.TermAction.IsRealOnReal.relic_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.IsRealOnReal.relic_mem

/--
info: 'CoreLean.WilsonLoop.DensityCouplings.isRealOnReal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityCouplings.isRealOnReal_zero

/--
info: 'CoreLean.WilsonLoop.DensityCouplings.IsRealOnReal.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityCouplings.IsRealOnReal.mono

/--
info: 'CoreLean.WilsonLoop.DensityCouplings.IsRealOnReal.regular_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityCouplings.IsRealOnReal.regular_succ

/--
info: 'CoreLean.WilsonLoop.DensityCouplings.IsRealOnReal.regularC_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityCouplings.IsRealOnReal.regularC_succ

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
info: 'CoreLean.WilsonLoop.PairOn.IsRealOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsRealOn.mono

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.IsBoundaryShape.im_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.IsBoundaryShape.im_eq_zero

/--
info: 'CoreLean.WilsonLoop.RegularFamily.coe_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.coe_mk

/--
info: 'CoreLean.WilsonLoop.RegularFamily.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.ext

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

/--
info: 'CoreLean.WilsonLoop.polydisc_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.polydisc_const

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.neg

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.sub

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.mul

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.sum

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.comp_differentiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.comp_differentiable

/--
info: 'CoreLean.WilsonLoop.HolomorphicAlongFamilies.cexp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicAlongFamilies.cexp

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.congr

/--
info: 'CoreLean.WilsonLoop.holomorphicOnSet_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.holomorphicOnSet_const

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.comp_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.comp_differentiable

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.comp₂_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.comp₂_differentiable

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.add

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.sub

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.mul

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.neg

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.sum

/--
info: 'CoreLean.WilsonLoop.HolomorphicOnSet.cexp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolomorphicOnSet.cexp

/-! ### `Core.Pairs` -/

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
info: 'CoreLean.WilsonLoop.PairOn.MemComplexified.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.MemComplexified.gauge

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
info: 'CoreLean.WilsonLoop.PairOn.MemComplexified.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.MemComplexified.translate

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

/--
info: 'CoreLean.WilsonLoop.PairOn.ofCurrent_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.ofCurrent_one

/--
info: 'CoreLean.WilsonLoop.PairOn.ofCurrent_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.ofCurrent_gauge

/--
info: 'CoreLean.WilsonLoop.PairOn.restrict_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.restrict_translate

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
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.coe_posPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.coe_posPart

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.posPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.posPart_eq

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
info: 'CoreLean.WilsonLoop.ExpansionTerm.posPart_ofWithDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.posPart_ofWithDensity

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.isPositive_ofWithDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.isPositive_ofWithDensity

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.measurable_posPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.measurable_posPart

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.integrable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.integrable_iff

/--
info: 'CoreLean.WilsonLoop.ExpansionTerm.IsPositive.complexMeasure_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExpansionTerm.IsPositive.complexMeasure_apply

/-! ### `CoreLean.Algebra` -/

/--
info: 'CoreLean.GaugeGroup.mem_lie_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lie_iff

/--
info: 'CoreLean.GaugeGroup.mem_lieSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.mem_lieSubmodule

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

/-! ### `CoreLean.Hessian` -/

/--
info: 'CoreLean.curv_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.curv_gauge

/--
info: 'CoreLean.current_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.current_gauge

/-! ### `CoreLean.Lattice` -/

/--
info: 'CoreLean.inv_coe_unitary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.inv_coe_unitary

/--
info: 'CoreLean.reW_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.reW_herm

/--
info: 'CoreLean.imW_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.imW_herm

/-! ### `CoreLean.Projection` -/

/--
info: 'CoreLean.proj_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.proj_mem_lie

/-! ### `Proof.LatticeSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.image_translation_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.image_translation_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_invSite' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_invSite

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_site' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.mem_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.mem_image_site

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_injective

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_mem_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_mem_image_site
