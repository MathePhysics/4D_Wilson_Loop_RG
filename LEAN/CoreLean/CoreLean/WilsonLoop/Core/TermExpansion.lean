module

public import CoreLean.WilsonLoop.Proof.ConvexBound
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Algebra.Order.Ring.Star

@[expose] public section

/-!
# Expansions of a measure into terms: masses, weights, term expectations

A density of the order `n` of the Core is a positive measure on the block fields `V_n`, given as
a sum over *terms* (Core, `def:density`, `eq:density`; [WL] `eq:density-expansion`):

`ϱ = ∑_terms 𝐓[F]`,

where each term has its *fields* (the fields of its label), a positive measure `τ` on them, a map
`π` from the fields to the block field, and a function `F` of the fields (the function under the
operation), and `𝐓[F]` is the image of the measure `F τ` under `π` (Core, `def:density`(iv)).
[WL] §8 (`sec:identity`, `eq:term-integral`, `eq:term-expectation`, `thm:stopping-identity`)
reads off from such an expansion the integrals `Z_ℓ` of the terms, the weights
`w_ℓ = Z_ℓ / ∑_{ℓ'} Z_{ℓ'}`, and the term expectations `⟨F⟩_ℓ = Z_ℓ⁻¹ ∫ F d(F_ℓ τ_ℓ)` of functions
of the fields of a term, and writes an expectation of the whole density as the convex combination
`∑_ℓ w_ℓ ⟨·⟩_ℓ`.

This file sets up this measure-theoretic shape for an arbitrary measurable space `V` of block
fields and a countable family of terms, with no analytic content.  The Core's terms, with their
labels and the local form of their measures, are `CoreLean.WilsonLoop.DensityTerm`
(`Core/DensityExpansion.lean`).

## Main definitions

* `CoreLean.WilsonLoop.ExpansionTerm V`: a term: fields, measure `τ`, map `π` to `V`, and a
  complex integrand `F`.
* `ExpansionTerm.IsPositive`: the integrand is real and nonnegative.
* `ExpansionTerm.posPart`: the positive part `(Re F)⁺ : ℝ≥0` of the integrand, which is `F` for
  a positive term (`ExpansionTerm.IsPositive.coe_posPart`).
* `ExpansionTerm.complexMeasure`: the complex measure `π_*(F τ)` of a term with integrable `F`.
* `ExpansionTerm.weighted`: the measure `F τ` on the fields, for a positive term.
* `ExpansionTerm.toMeasure`: the measure `𝐓[F] = π_*(F τ)` on `V`.
* `ExpansionTerm.mass`: the integral `Z_ℓ = ∫ F dτ` ([WL] `eq:term-integral`).
* `ExpansionTerm.expect`: the term expectation `⟨G⟩_ℓ` ([WL] `eq:term-expectation`).
* `ExpansionTerm.ofWithDensity`: the measure `f μ` on `V` as a term with `π = id`.
* `ExpansionTerm.withIntegrand`, `ExpansionTerm.mulIntegrand`: the term with its integrand
  replaced, or multiplied by a measurable function of its fields.
* `CoreLean.WilsonLoop.TermExpansion V`: a countable family of terms; its measure
  `TermExpansion.toMeasure` (the density `ϱ`), `TermExpansion.totalMass`,
  `TermExpansion.weight` (the weights `w_ℓ`) and `TermExpansion.expect`;
  `TermExpansion.IsPositive`: all terms are positive.

## Main results

* `TermExpansion.toMeasure_apply_univ`: the total mass of `ϱ` is `∑' ℓ, Z_ℓ`.
* `TermExpansion.hasSum_weight`: the weights sum to `1` if the total mass is positive and finite.
* `TermExpansion.hasSum_weight_smul_expect_of_hasSum`: if the integrals of insertions `G_ℓ`
  against the terms sum to `N`, then `∑_ℓ w_ℓ ⟨G_ℓ⟩_ℓ = N / ∑_ℓ Z_ℓ` (the step from
  [WL] `eq:numerator-terms` to `eq:stopping-identity`).
* `TermExpansion.hasSum_weight_smul_expect`: the expectation with respect to `ϱ` of a function of
  the block field is `∑_ℓ w_ℓ ⟨·⟩_ℓ`.
* `TermExpansion.norm_tsum_weight_smul_le`: the convex-combination bound of
  [WL] `eq:uniform-bound-split` for the weights of an expansion.

## Implementation notes

* **The integrand takes values in `ℂ`; positivity is a predicate.**  The Core's integrand
  `χ_n(Ω_n) exp(−A + 𝐄_n + 𝐑_n + 𝐁_n − E)` is real only if the exponent is real at the fields of
  the term (ledger #80, tentative), and [WL] applies the `𝐑`-operation to complex numerator
  measures ([WL], the proof of `thm:stopping-identity`; Core `def:r-operation`, "defined for
  complex measures").  So a term carries a complex integrand, with its complex measure
  `ExpansionTerm.complexMeasure`, and that it is a positive measure ([WL], the proof of
  `thm:stopping-identity`: "every term of the construction is a positive measure") is the
  predicate `ExpansionTerm.IsPositive`.
* **The positive-measure quantities are total.**  The measure `F τ`, the mass `Z_ℓ`, the weights
  and the term expectations are defined for every term through `ExpansionTerm.posPart`, the
  positive part of the real part of `F`; for a positive term this is `F`
  (`ExpansionTerm.IsPositive.coe_posPart`), and for another term these quantities are those of
  the positive term with integrand `(Re F)⁺`.  For a positive term of finite mass the complex
  measure is `𝐓[F]` read as a complex measure (`ExpansionTerm.IsPositive.complexMeasure_apply`).
  So the convex-combination results of [WL] §8 hold
  without hypotheses and read as stated for positive terms, as Mathlib's `Real.sqrt` does for
  nonnegative arguments.  A parallel complex variant of the structure would duplicate the fields,
  the maps of the operations, and the expansions over them; a positivity field in the structure
  would forbid the complex terms which the `𝐑`-operation needs.
* **The measures are s-finite** (`ExpansionTerm.sFinite`), as the products and the Fubini
  arguments of the steps require; the measures of the Core (products of Haar measures, Lebesgue
  measures with densities, and measures of finite mass) are.
* The index type and the field spaces are bundled (`TermExpansion.Index`,
  `ExpansionTerm.Field`), so that the expansions of all orders have one type and the operations
  of a step, which change the index and the fields, are maps between expansions.
* The Core states a *finite* set of terms; [WL] §8 sums over the labelled terms.  We allow any
  countable index type, which contains the finite case.  A conclusion which the Core draws from
  the finiteness must carry the hypothesis `Finite 𝔈.Index` (ledger #82).
* Division by zero is Lean's: a term of mass `0` or `∞` has `⟨G⟩_ℓ = 0`.  The terms of mass `0`
  contribute nothing to the sums (`TermExpansion.weight_eq_zero_iff`), which is [WL]'s
  restriction of the sums to the terms with `Z_ℓ > 0`.
-/

open MeasureTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u v w

/-- **A term of an expansion of a measure on `V`** (Core, `def:density`(iv); [WL]
`eq:density-expansion`, `eq:term-integral`): a measurable space of *fields*, a positive measure
`τ` on them, a measurable map `π` from the fields to `V`, and a measurable complex function `F`
of the fields.  The term contributes the measure `𝐓[F] = π_*(F τ)` to the expansion; it is a
positive measure if `F` is real and nonnegative (`ExpansionTerm.IsPositive`). -/
structure ExpansionTerm (V : Type v) [MeasurableSpace V] where
  /-- The fields of the term (the fields of its label). -/
  Field : Type u
  /-- The σ-algebra of the fields. -/
  [instMeasurableSpace : MeasurableSpace Field]
  /-- The positive measure `τ` on the fields. -/
  measure : Measure Field
  /-- The measure `τ` is s-finite. -/
  [sFinite : SFinite measure]
  /-- The map `π` from the fields to the block field. -/
  toBlock : Field → V
  measurable_toBlock : Measurable toBlock
  /-- The function `F` under the operation; for a term of a density of the Core, the function
  under the operation times the exponentials of the relic terms of the measures `τ_X`
  (`Core/DensityExpansion.lean`). -/
  integrand : Field → ℂ
  measurable_integrand : Measurable integrand

attribute [instance] ExpansionTerm.instMeasurableSpace ExpansionTerm.sFinite

namespace ExpansionTerm

variable {V : Type v} [MeasurableSpace V] (t : ExpansionTerm.{u} V)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ComplexOrder in
/-- **A term is positive** if its integrand is real and nonnegative, so that `𝐓[F]` is a positive
measure ([WL], the proof of `thm:stopping-identity`). -/
def IsPositive : Prop := ∀ x, 0 ≤ t.integrand x

/-- The positive part `(Re F)⁺` of the integrand of a term: the integrand of a positive term
(`ExpansionTerm.IsPositive.coe_posPart`), through which the positive-measure quantities (the
measure `F τ`, the mass, the expectations) are defined for every term. -/
def posPart (x : t.Field) : ℝ≥0 := (t.integrand x).re.toNNReal

@[fun_prop]
theorem measurable_posPart : Measurable t.posPart :=
  (Complex.measurable_re.comp t.measurable_integrand).real_toNNReal

open scoped ComplexOrder in
theorem isPositive_iff : t.IsPositive ↔ ∀ x, (t.posPart x : ℂ) = t.integrand x := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ by rw [← h]; exact_mod_cast (t.posPart x).2⟩
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 (h x)
  apply Complex.ext <;> simp [posPart, h1, h2.symm]

/-- The integrand of a positive term is its positive part. -/
theorem IsPositive.coe_posPart {t : ExpansionTerm.{u} V} (h : t.IsPositive) (x : t.Field) :
    (t.posPart x : ℂ) = t.integrand x :=
  t.isPositive_iff.1 h x

theorem IsPositive.posPart_eq {t : ExpansionTerm.{u} V} (h : t.IsPositive) (x : t.Field) :
    (t.posPart x : ℝ) = (t.integrand x).re := by
  rw [← h.coe_posPart x, Complex.ofReal_re]

/-- **The complex measure `𝐓[F] = π_*(F τ)` of a term** (Core, `def:density`(iv),
`def:r-operation`): the image under `π` of the complex measure with density `F` with respect to
`τ`.  It is `0` if `F` is not integrable (Mathlib's `Measure.withDensityᵥ`). -/
def complexMeasure : ComplexMeasure V :=
  (t.measure.withDensityᵥ t.integrand).map t.toBlock

theorem complexMeasure_apply (hF : Integrable t.integrand t.measure) {s : Set V}
    (hs : MeasurableSet s) :
    t.complexMeasure s = ∫ x in t.toBlock ⁻¹' s, t.integrand x ∂t.measure := by
  rw [complexMeasure, VectorMeasure.map_apply _ t.measurable_toBlock hs,
    withDensityᵥ_apply hF (t.measurable_toBlock hs)]

/-- The measure `F τ` on the fields of a term, for a positive term; in general `(Re F)⁺ τ`. -/
def weighted : Measure t.Field := t.measure.withDensity fun x ↦ t.posPart x

/-- The measure `𝐓[F] = π_*(F τ)` of a term on the block fields (Core, `def:density`(iv)), for
a positive term.  For a non-positive term it is the measure of `(Re F)⁺`; use `complexMeasure`
(`IsPositive.complexMeasure_apply` relates the two). -/
def toMeasure : Measure V := t.weighted.map t.toBlock

/-- **The integral `Z_ℓ = ∫ F dτ` of a term** ([WL] `eq:term-integral`), for a positive term;
in general `∫ (Re F)⁺ dτ`. -/
def mass : ℝ≥0∞ := ∫⁻ x, t.posPart x ∂t.measure

/-- **The term expectation** `⟨G⟩_ℓ = Z_ℓ⁻¹ ∫ G F dτ` of a function `G` of the fields of the
term ([WL] `eq:term-expectation`), for a positive term; for a non-positive term it is formed with
`(Re F)⁺`.  It is `0` if `Z_ℓ` is `0` or `∞`. -/
def expect (G : t.Field → E) : E := t.mass.toReal⁻¹ • ∫ x, G x ∂t.weighted

@[simp]
theorem weighted_apply_univ : t.weighted univ = t.mass := by
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, mass]

@[simp]
theorem toMeasure_apply_univ : t.toMeasure univ = t.mass := by
  rw [toMeasure, Measure.map_apply t.measurable_toBlock MeasurableSet.univ, preimage_univ,
    weighted_apply_univ]

theorem toMeasure_apply {s : Set V} (hs : MeasurableSet s) :
    t.toMeasure s = ∫⁻ x in t.toBlock ⁻¹' s, t.posPart x ∂t.measure := by
  rw [toMeasure, Measure.map_apply t.measurable_toBlock hs, weighted,
    withDensity_apply _ (t.measurable_toBlock hs)]

/-- The lower integral against `𝐓[F]` is the lower integral of `F · (f ∘ π)` against `τ`. -/
theorem lintegral_toMeasure {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂t.toMeasure = ∫⁻ x, t.posPart x * f (t.toBlock x) ∂t.measure := by
  rw [toMeasure, lintegral_map hf t.measurable_toBlock, weighted]
  exact lintegral_withDensity_eq_lintegral_mul _ t.measurable_posPart.coe_nnreal_ennreal
    (hf.comp t.measurable_toBlock)

/-- The integrand of a positive term is integrable iff its mass is finite. -/
theorem IsPositive.integrable_iff {t : ExpansionTerm.{u} V} (h : t.IsPositive) :
    Integrable t.integrand t.measure ↔ t.mass ≠ ∞ := by
  have he : ∀ x, ‖t.integrand x‖ₑ = t.posPart x := fun x ↦ by
    rw [← h.coe_posPart x, ← ofReal_norm, Complex.norm_real]
    simp
  simp only [Integrable, HasFiniteIntegral, he, t.measurable_integrand.aestronglyMeasurable,
    true_and, mass, lt_top_iff_ne_top]

/-- **For a positive term of finite mass, the complex measure is the measure `𝐓[F]`**, read as a
complex measure. -/
theorem IsPositive.complexMeasure_apply {t : ExpansionTerm.{u} V} (h : t.IsPositive)
    (hm : t.mass ≠ ∞) {s : Set V} (hs : MeasurableSet s) :
    t.complexMeasure s = t.toMeasure.real s := by
  rw [t.complexMeasure_apply (h.integrable_iff.2 hm) hs, Measure.real, t.toMeasure_apply hs]
  simp_rw [← h.coe_posPart]
  rw [integral_complex_ofReal (f := fun x ↦ (t.posPart x : ℝ)),
    integral_eq_lintegral_of_nonneg_ae]
  · simp
  · exact Filter.Eventually.of_forall fun x ↦ (t.posPart x).2
  · exact t.measurable_posPart.coe_nnreal_real.aestronglyMeasurable

theorem isFiniteMeasure_weighted (h : t.mass ≠ ∞) : IsFiniteMeasure t.weighted :=
  isFiniteMeasure_withDensity h

theorem weighted_eq_zero_iff : t.weighted = 0 ↔ t.mass = 0 := by
  rw [← weighted_apply_univ, Measure.measure_univ_eq_zero]

/-- The integral against `(Re F)⁺ τ` is the integral of `(Re F)⁺ • G` against `τ`. -/
theorem integral_weighted (G : t.Field → E) :
    ∫ x, G x ∂t.weighted = ∫ x, (t.posPart x : ℝ) • G x ∂t.measure :=
  integral_withDensity_eq_integral_smul t.measurable_posPart G

/-- The integral against `F τ` is the integral of `F • G` against `τ`, for a positive term. -/
theorem IsPositive.integral_weighted {t : ExpansionTerm.{u} V} (h : t.IsPositive)
    (G : t.Field → E) :
    ∫ x, G x ∂t.weighted = ∫ x, (t.integrand x).re • G x ∂t.measure := by
  simp_rw [t.integral_weighted, h.posPart_eq]

/-- The integral of a function of the block field against `𝐓[F]` is the integral of its
composition with `π` against `F τ`. -/
theorem integral_toMeasure {f : V → E} (hf : AEStronglyMeasurable f t.toMeasure) :
    ∫ v, f v ∂t.toMeasure = ∫ x, f (t.toBlock x) ∂t.weighted :=
  integral_map t.measurable_toBlock.aemeasurable hf

/-- `Z_ℓ ⟨G⟩_ℓ = ∫ G F dτ` for a term of finite mass, also when `Z_ℓ = 0`. -/
theorem mass_toReal_smul_expect (h : t.mass ≠ ∞) (G : t.Field → E) :
    t.mass.toReal • t.expect G = ∫ x, G x ∂t.weighted := by
  rcases eq_or_ne t.mass 0 with h0 | h0
  · rw [(t.weighted_eq_zero_iff).2 h0, integral_zero_measure, expect, h0]
    simp
  · rw [expect, smul_inv_smul₀ (ENNReal.toReal_ne_zero.2 ⟨h0, h⟩)]

/-- The term expectation is the integral against the normalised measure `F τ / Z_ℓ`, the
conditional measure `(F τ)[|univ]`. -/
theorem expect_eq_integral_cond (G : t.Field → E) :
    t.expect G = ∫ x, G x ∂ProbabilityTheory.cond t.weighted univ := by
  rw [ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure, weighted_apply_univ,
    ENNReal.toReal_inv, expect]

/-- The expectation of a constant on a term of positive finite mass. -/
theorem expect_const [CompleteSpace E] (h0 : t.mass ≠ 0) (h : t.mass ≠ ∞) (c : E) :
    t.expect (fun _ ↦ c) = c := by
  have := t.isFiniteMeasure_weighted h
  rw [expect, integral_const, Measure.real, weighted_apply_univ, inv_smul_smul₀
    (ENNReal.toReal_ne_zero.2 ⟨h0, h⟩)]

theorem expect_add (G G' : t.Field → E) (hG : Integrable G t.weighted)
    (hG' : Integrable G' t.weighted) : t.expect (G + G') = t.expect G + t.expect G' := by
  rw [expect, expect, expect, Pi.add_def, integral_add hG hG', smul_add]

theorem expect_smul (c : ℝ) (G : t.Field → E) : t.expect (c • G) = c • t.expect G := by
  rw [expect, expect, Pi.smul_def, integral_smul, smul_comm]

/-- **The term expectation is a normalised positive functional**: `‖⟨G⟩_ℓ‖ ≤ C` if `‖G‖ ≤ C`
almost everywhere with respect to `F τ`, for a term of finite mass. -/
theorem norm_expect_le (h : t.mass ≠ ∞) {G : t.Field → E} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ᵐ x ∂t.weighted, ‖G x‖ ≤ C) : ‖t.expect G‖ ≤ C := by
  have := t.isFiniteMeasure_weighted h
  rcases eq_or_ne t.mass 0 with h0 | h0
  · simp [expect, h0, hC]
  have hpos : 0 < t.mass.toReal := ENNReal.toReal_pos h0 h
  rw [expect, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos]
  calc ‖∫ x, G x ∂t.weighted‖ ≤ C * t.weighted.real univ := norm_integral_le_of_norm_le_const hG
    _ = t.mass.toReal * C := by rw [Measure.real, weighted_apply_univ, mul_comm]

/-- The measure `f μ` on `V` as a term whose fields are the block fields themselves: `π = id`.
The decompositions of a measure by test functions (`CoreLean.WilsonLoop.softExpansion`) have
such terms. -/
def ofWithDensity (μ : Measure V) [SFinite μ] (f : V → ℝ≥0) (hf : Measurable f) :
    ExpansionTerm.{v} V where
  Field := V
  measure := μ
  toBlock := id
  measurable_toBlock := measurable_id
  integrand v := f v
  measurable_integrand := Complex.measurable_ofReal.comp hf.coe_nnreal_real

@[simp]
theorem posPart_ofWithDensity (μ : Measure V) [SFinite μ] (f : V → ℝ≥0) (hf : Measurable f) :
    (ofWithDensity μ f hf).posPart = f := by
  ext v
  simp [posPart, ofWithDensity]

theorem isPositive_ofWithDensity (μ : Measure V) [SFinite μ] (f : V → ℝ≥0)
    (hf : Measurable f) : (ofWithDensity μ f hf).IsPositive := by
  rw [isPositive_iff, posPart_ofWithDensity]
  exact fun _ ↦ rfl

@[simp]
theorem toMeasure_ofWithDensity (μ : Measure V) [SFinite μ] (f : V → ℝ≥0) (hf : Measurable f) :
    (ofWithDensity μ f hf).toMeasure = μ.withDensity fun v ↦ f v := by
  rw [toMeasure, weighted, posPart_ofWithDensity]
  exact Measure.map_id

/-! ### Replacing and multiplying the integrand -/

/-- The term with the integrand replaced by a measurable function `F` of its fields, and its
fields, measure and map to `V` kept. -/
def withIntegrand (F : t.Field → ℂ) (hF : Measurable F) : ExpansionTerm.{u} V :=
  { t with
    integrand := F
    measurable_integrand := hF }

@[simp]
theorem integrand_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).integrand = F :=
  rfl

/-- Replacing the integrand by itself leaves the term as it is. -/
@[simp]
theorem withIntegrand_integrand : t.withIntegrand t.integrand t.measurable_integrand = t :=
  rfl

/-- The term with a replaced integrand depends on the integrand only. -/
theorem withIntegrand_congr {F F' : t.Field → ℂ} (hF : Measurable F) (hF' : Measurable F')
    (h : F = F') : t.withIntegrand F hF = t.withIntegrand F' hF' := by
  subst h
  rfl

/-- **The term with the integrand multiplied by a measurable function `f` of its fields**: the
operations of the Core multiply the function under the operation of a term by factors read off its
fields (Core, `thm:step-density`, the factor `F_{n+1}`; [WL] `eq:history-factor`). -/
def mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) : ExpansionTerm.{u} V :=
  t.withIntegrand (fun x ↦ t.integrand x * f x) (t.measurable_integrand.mul hf)

@[simp]
theorem integrand_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) (x : t.Field) :
    (t.mulIntegrand f hf).integrand x = t.integrand x * f x :=
  rfl

/-- Multiplying by `1` leaves the term as it is. -/
@[simp]
theorem mulIntegrand_one : t.mulIntegrand 1 measurable_const = t :=
  (t.withIntegrand_congr _ t.measurable_integrand (funext fun x ↦ mul_one (t.integrand x))).trans
    t.withIntegrand_integrand

/-- Multiplying by `f` and then by `g` is multiplying by `f g`. -/
theorem mulIntegrand_mulIntegrand (f g : t.Field → ℂ) (hf : Measurable f) (hg : Measurable g) :
    (t.mulIntegrand f hf).mulIntegrand g hg = t.mulIntegrand (f * g) (hf.mul hg) :=
  t.withIntegrand_congr _ _ (funext fun x : t.Field ↦ mul_assoc (t.integrand x) (f x) (g x))

open scoped ComplexOrder in
/-- **Multiplying by a nonnegative function preserves positivity.** -/
theorem isPositive_mulIntegrand {t : ExpansionTerm.{u} V} (ht : t.IsPositive)
    {f : t.Field → ℂ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (t.mulIntegrand f hf).IsPositive := fun x ↦
  mul_nonneg (ht x) (hf0 x)

open scoped ComplexOrder in
/-- **The measure `F f τ` of a positive term multiplied by a nonnegative function `f`** is the
measure `F τ` with the density `f`. -/
theorem weighted_mulIntegrand {t : ExpansionTerm.{u} V} (ht : t.IsPositive)
    {f : t.Field → ℂ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    (t.mulIntegrand f hf).weighted =
      t.weighted.withDensity fun x ↦ ((f x).re.toNNReal : ℝ≥0∞) := by
  have hA : Measurable fun x ↦ (t.posPart x : ℝ≥0∞) := t.measurable_posPart.coe_nnreal_ennreal
  have hB : Measurable fun x ↦ ((f x).re.toNNReal : ℝ≥0∞) :=
    (Complex.measurable_re.comp hf).real_toNNReal.coe_nnreal_ennreal
  change t.measure.withDensity (fun x ↦ ((t.integrand x * f x).re.toNNReal : ℝ≥0∞)) =
    (t.measure.withDensity fun x ↦ (t.posPart x : ℝ≥0∞)).withDensity
      fun x ↦ ((f x).re.toNNReal : ℝ≥0∞)
  rw [← withDensity_mul _ hA hB]
  congr 1
  funext x
  have hfa : f x = (f x).re := Complex.ext rfl (Complex.nonneg_iff.1 (hf0 x)).2.symm
  rw [Pi.mul_apply, ← ENNReal.coe_mul, hfa, ← ht.coe_posPart x, Complex.ofReal_re,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.toNNReal_mul (NNReal.coe_nonneg _),
    Real.toNNReal_coe]

end ExpansionTerm

/-- **An expansion of a measure on `V` into countably many terms** (Core, `def:density`; [WL]
`eq:density-expansion`): an index type of the terms and, for each index, a term.  The measure of
the expansion is the sum of the measures of its terms (`TermExpansion.toMeasure`). -/
structure TermExpansion (V : Type v) [MeasurableSpace V] where
  /-- The index type of the terms (the labelled terms of [WL] §8). -/
  Index : Type w
  [countable : Countable Index]
  /-- The terms. -/
  term : Index → ExpansionTerm.{u} V

attribute [instance] TermExpansion.countable

namespace TermExpansion

variable {V : Type v} [MeasurableSpace V] (𝔈 : TermExpansion.{u, v, w} V)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **An expansion is positive** if all its terms are: its measure is then the positive measure
`∑_ℓ 𝐓_ℓ[F_ℓ]` ([WL], the proof of `thm:stopping-identity`). -/
def IsPositive : Prop := ∀ ℓ, (𝔈.term ℓ).IsPositive

/-- The measure `ϱ = ∑_ℓ 𝐓_ℓ[F_ℓ]` of a positive expansion; in general the sum of the measures
`(Re F_ℓ)⁺ τ_ℓ` pushed forward to `V` (see `ExpansionTerm.posPart`). -/
def toMeasure : Measure V := Measure.sum fun ℓ ↦ (𝔈.term ℓ).toMeasure

/-- The integral `Z_ℓ` of the term `ℓ` ([WL] `eq:term-integral`). -/
abbrev mass (ℓ : 𝔈.Index) : ℝ≥0∞ := (𝔈.term ℓ).mass

/-- The total mass `∑_ℓ Z_ℓ` of an expansion. -/
def totalMass : ℝ≥0∞ := ∑' ℓ, 𝔈.mass ℓ

/-- **The weight `w_ℓ = Z_ℓ / ∑_{ℓ'} Z_{ℓ'}` of a term** ([WL] `thm:stopping-identity`). -/
def weight (ℓ : 𝔈.Index) : ℝ := (𝔈.mass ℓ).toReal / 𝔈.totalMass.toReal

/-- The expectation `(∑_ℓ Z_ℓ)⁻¹ ∫ f dϱ` of a function of the block field with respect to the
measure of an expansion. -/
def expect (f : V → E) : E := 𝔈.totalMass.toReal⁻¹ • ∫ v, f v ∂𝔈.toMeasure

/-- **The total mass of `ϱ` is `∑_ℓ Z_ℓ`.** -/
@[simp]
theorem toMeasure_apply_univ : 𝔈.toMeasure univ = 𝔈.totalMass := by
  simp [toMeasure, Measure.sum_apply _ MeasurableSet.univ, totalMass, mass]

theorem toMeasure_apply {s : Set V} (hs : MeasurableSet s) :
    𝔈.toMeasure s = ∑' ℓ, (𝔈.term ℓ).toMeasure s :=
  Measure.sum_apply _ hs

/-- The lower integral against `ϱ` is the sum of the lower integrals against the terms. -/
theorem lintegral_toMeasure {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂𝔈.toMeasure =
      ∑' ℓ, ∫⁻ x, (𝔈.term ℓ).posPart x * f ((𝔈.term ℓ).toBlock x) ∂(𝔈.term ℓ).measure := by
  simp_rw [toMeasure, lintegral_sum_measure, (𝔈.term _).lintegral_toMeasure hf]

theorem mass_le_totalMass (ℓ : 𝔈.Index) : 𝔈.mass ℓ ≤ 𝔈.totalMass :=
  le_tsum _ ℓ

theorem mass_ne_top (h : 𝔈.totalMass ≠ ∞) (ℓ : 𝔈.Index) : 𝔈.mass ℓ ≠ ∞ :=
  ne_top_of_le_ne_top h (𝔈.mass_le_totalMass ℓ)

theorem weight_nonneg (ℓ : 𝔈.Index) : 0 ≤ 𝔈.weight ℓ :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The integrals of the terms sum to the total mass, in `ℝ`, if it is finite. -/
theorem hasSum_mass_toReal (h : 𝔈.totalMass ≠ ∞) :
    HasSum (fun ℓ ↦ (𝔈.mass ℓ).toReal) 𝔈.totalMass.toReal := by
  rw [totalMass, ENNReal.tsum_toReal_eq (𝔈.mass_ne_top h)]
  exact ENNReal.hasSum_toReal h

/-- **The weights sum to one** if the total mass is positive and finite
([WL] `thm:stopping-identity`: "`w_ℓ` are nonnegative and `∑_ℓ w_ℓ = 1`"). -/
theorem hasSum_weight (h0 : 𝔈.totalMass ≠ 0) (h : 𝔈.totalMass ≠ ∞) : HasSum 𝔈.weight 1 := by
  rw [← div_self (ENNReal.toReal_ne_zero.2 ⟨h0, h⟩)]
  exact (𝔈.hasSum_mass_toReal h).div_const _

theorem tsum_weight (h0 : 𝔈.totalMass ≠ 0) (h : 𝔈.totalMass ≠ ∞) : ∑' ℓ, 𝔈.weight ℓ = 1 :=
  (𝔈.hasSum_weight h0 h).tsum_eq

/-- A term has weight `0` exactly if its integral vanishes, if the total mass is positive and
finite. -/
theorem weight_eq_zero_iff (h0 : 𝔈.totalMass ≠ 0) (h : 𝔈.totalMass ≠ ∞) (ℓ : 𝔈.Index) :
    𝔈.weight ℓ = 0 ↔ 𝔈.mass ℓ = 0 := by
  rw [weight, div_eq_zero_iff, or_iff_left (ENNReal.toReal_ne_zero.2 ⟨h0, h⟩),
    ENNReal.toReal_eq_zero_iff, or_iff_left (𝔈.mass_ne_top h ℓ)]

/-- `w_ℓ ⟨G⟩_ℓ = (∑_{ℓ'} Z_{ℓ'})⁻¹ ∫ G F_ℓ dτ_ℓ` if the total mass is finite. -/
theorem weight_smul_expect (h : 𝔈.totalMass ≠ ∞) (ℓ : 𝔈.Index) (G : (𝔈.term ℓ).Field → E) :
    𝔈.weight ℓ • (𝔈.term ℓ).expect G =
      𝔈.totalMass.toReal⁻¹ • ∫ x, G x ∂(𝔈.term ℓ).weighted := by
  rw [weight, div_eq_inv_mul, mul_smul, mass, (𝔈.term ℓ).mass_toReal_smul_expect
    (𝔈.mass_ne_top h ℓ)]

/-- **The convex combination of term expectations** (the step from [WL] `eq:numerator-terms` to
`eq:stopping-identity`): if the integrals `∫ G_ℓ F_ℓ dτ_ℓ` of insertions `G_ℓ` in the terms sum
to `N`, then `∑_ℓ w_ℓ ⟨G_ℓ⟩_ℓ = N / ∑_ℓ Z_ℓ`.  The insertions may depend on the term, as the
dressed loops of [WL] `def:dressed-loop` do. -/
theorem hasSum_weight_smul_expect_of_hasSum (h : 𝔈.totalMass ≠ ∞)
    {G : ∀ ℓ, (𝔈.term ℓ).Field → E} {N : E}
    (hG : HasSum (fun ℓ ↦ ∫ x, G ℓ x ∂(𝔈.term ℓ).weighted) N) :
    HasSum (fun ℓ ↦ 𝔈.weight ℓ • (𝔈.term ℓ).expect (G ℓ)) (𝔈.totalMass.toReal⁻¹ • N) := by
  simp_rw [𝔈.weight_smul_expect h]
  exact hG.const_smul _

/-- The integral of a function of the block field against `ϱ` is the sum of its integrals
against the terms. -/
theorem hasSum_integral_toMeasure {f : V → E} (hf : Integrable f 𝔈.toMeasure) :
    HasSum (fun ℓ ↦ ∫ x, f ((𝔈.term ℓ).toBlock x) ∂(𝔈.term ℓ).weighted)
      (∫ v, f v ∂𝔈.toMeasure) := by
  have hle : ∀ ℓ, (𝔈.term ℓ).toMeasure ≤ 𝔈.toMeasure := Measure.le_sum _
  have hint : ∀ ℓ, Integrable f (𝔈.term ℓ).toMeasure := fun ℓ ↦ hf.mono_measure (hle ℓ)
  simp_rw [← fun ℓ ↦ (𝔈.term ℓ).integral_toMeasure (hint ℓ).aestronglyMeasurable]
  exact hasSum_integral_measure hf

/-- **The expectation with respect to `ϱ` as a convex combination of term expectations**:
`(∑_ℓ Z_ℓ)⁻¹ ∫ f dϱ = ∑_ℓ w_ℓ ⟨f ∘ π_ℓ⟩_ℓ` for an integrable function `f` of the block field,
if the total mass is finite. -/
theorem hasSum_weight_smul_expect (h : 𝔈.totalMass ≠ ∞) {f : V → E}
    (hf : Integrable f 𝔈.toMeasure) :
    HasSum (fun ℓ ↦ 𝔈.weight ℓ • (𝔈.term ℓ).expect (f ∘ (𝔈.term ℓ).toBlock)) (𝔈.expect f) :=
  𝔈.hasSum_weight_smul_expect_of_hasSum h (𝔈.hasSum_integral_toMeasure hf)

/-- **The convex-combination bound for the weights of an expansion** ([WL]
`eq:uniform-bound-split`, `eq:uniform-bound`): if the total mass is positive and finite,
`‖a ℓ‖ ≤ A ω ℓ` on the terms of positive mass, `ω ℓ₀ = 1`, and
`∑_{ℓ ≠ ℓ₀} Z_ℓ ω ℓ ≤ δ Z_{ℓ₀}` with a summable family `Z_ℓ ω ℓ`, then
`‖∑_ℓ w_ℓ a ℓ‖ ≤ A (1 + δ)`.  See `CoreLean.WilsonLoop.norm_tsum_weights_le`. -/
theorem norm_tsum_weight_smul_le (h0 : 𝔈.totalMass ≠ 0)
    (h : 𝔈.totalMass ≠ ∞) {ℓ₀ : 𝔈.Index} {ω : 𝔈.Index → ℝ} {a : 𝔈.Index → E} {A δ : ℝ}
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hω₀ : ω ℓ₀ = 1)
    (ha : ∀ ℓ, 𝔈.mass ℓ ≠ 0 → ‖a ℓ‖ ≤ A * ω ℓ)
    (hZω : Summable fun ℓ ↦ (𝔈.mass ℓ).toReal * ω ℓ)
    (hweight : ∑' ℓ, ({ℓ₀}ᶜ : Set 𝔈.Index).indicator (fun ℓ ↦ (𝔈.mass ℓ).toReal * ω ℓ) ℓ ≤
      δ * (𝔈.mass ℓ₀).toReal) :
    ‖∑' ℓ, 𝔈.weight ℓ • a ℓ‖ ≤ A * (1 + δ) := by
  have hS := (𝔈.hasSum_mass_toReal h).tsum_eq
  have hpos : 0 < ∑' ℓ, (𝔈.mass ℓ).toReal := by
    rw [hS]
    exact ENNReal.toReal_pos h0 h
  have key := norm_tsum_weights_le (fun ℓ ↦ ENNReal.toReal_nonneg) hpos hA hδ hω₀
    (fun ℓ hℓ ↦ ha ℓ fun h' ↦ by simp [h'] at hℓ) hZω hweight
  rwa [hS] at key

end TermExpansion

end WilsonLoop

end CoreLean
