module

public import CoreLean.WilsonLoop.Core.TermExpansion

/-!
# Scaling the measures of the terms of an expansion

A density is determined by its terms only up to the measures `τ` of the fields of the terms; the
expectations which [WL] reads off it (the weights `w_ℓ = Z_ℓ / ∑_{ℓ'} Z_{ℓ'}` and the term
expectations `⟨G⟩_ℓ`) do not change when all the measures are multiplied by one positive number.
[WL] uses this freedom in the comparison of two runs: each run is divided by the scalar constant of
its own trivial label before the masses and the numerators of the two runs are compared
(`sec:cauchy-proof`, `thm:lf-comparison`; Supplement `S-prop:two-run-stopping`).

## Main definitions

* `ExpansionTerm.smulMeasure c t`: the term `t` with its measure `τ` multiplied by `c : ℝ≥0`.
* `TermExpansion.smulMeasure c 𝔈`: the expansion `𝔈` with the measures of all its terms
  multiplied by `c`.

## Main statements

* `ExpansionTerm.mass_smulMeasure`, `ExpansionTerm.expect_smulMeasure`: the mass is multiplied by
  `c` and, for `c ≠ 0`, the term expectations do not change.
* `TermExpansion.totalMass_smulMeasure`, `TermExpansion.weight_smulMeasure`: the total mass is
  multiplied by `c` and, for `c ≠ 0`, the weights do not change.

## Implementation notes

The fields, the map to the block field and the integrand of a term do not change, so the scaled
term has the same type of fields as the term, definitionally, and statements about functions of
the fields of a term (dressed loops, their bounds on the support of the integrand) transfer as
they are.

`TermExpansion.smulMeasure` is reducible (an `abbrev`): its index type is that of the expansion,
and the data indexed by it (the labels and the dressed loops of `StoppingTerms.smulMeasure`) are
those of the expansion, which unification sees only through the reducible wrapper.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u v w

namespace ExpansionTerm

variable {V : Type v} [MeasurableSpace V] (c : ℝ≥0) (t : ExpansionTerm.{u} V)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The term with its measure multiplied by `c`**: the measure `c τ` on the same fields, with the
same map to the block field and the same integrand. -/
def smulMeasure : ExpansionTerm.{u} V where
  Field := t.Field
  measure := (c : ℝ≥0∞) • t.measure
  toBlock := t.toBlock
  measurable_toBlock := t.measurable_toBlock
  integrand := t.integrand
  measurable_integrand := t.measurable_integrand

@[simp]
theorem measure_smulMeasure : (t.smulMeasure c).measure = (c : ℝ≥0∞) • t.measure :=
  rfl

@[simp]
theorem integrand_smulMeasure : (t.smulMeasure c).integrand = t.integrand :=
  rfl

@[simp]
theorem toBlock_smulMeasure : (t.smulMeasure c).toBlock = t.toBlock :=
  rfl

/-- The scaled term is positive iff the term is: the integrand is the same. -/
@[simp]
theorem isPositive_smulMeasure_iff : (t.smulMeasure c).IsPositive ↔ t.IsPositive :=
  Iff.rfl

@[simp]
theorem weighted_smulMeasure : (t.smulMeasure c).weighted = (c : ℝ≥0∞) • t.weighted :=
  withDensity_smul_measure _ _

/-- **The mass of the scaled term** is `c Z_ℓ`. -/
@[simp]
theorem mass_smulMeasure : (t.smulMeasure c).mass = c * t.mass :=
  (lintegral_smul_measure _ _).trans (smul_eq_mul _ _)

/-- **The term expectations do not change** when the measure is multiplied by `c ≠ 0`. -/
@[simp]
theorem expect_smulMeasure (hc : c ≠ 0) (G : t.Field → E) :
    (t.smulMeasure c).expect G = t.expect G := by
  change (t.smulMeasure c).mass.toReal⁻¹ • ∫ x, G x ∂(t.smulMeasure c).weighted =
    t.mass.toReal⁻¹ • ∫ x, G x ∂t.weighted
  rw [mass_smulMeasure, weighted_smulMeasure]
  change ((c : ℝ≥0∞) * t.mass).toReal⁻¹ • ∫ x : t.Field, G x ∂((c : ℝ≥0∞) • t.weighted) = _
  rw [integral_smul_measure, ENNReal.toReal_mul,
    ENNReal.coe_toReal, mul_inv_rev, mul_smul, inv_smul_smul₀ (NNReal.coe_ne_zero.2 hc)]

end ExpansionTerm

namespace TermExpansion

variable {V : Type v} [MeasurableSpace V] (c : ℝ≥0) (𝔈 : TermExpansion.{u, v, w} V)

/-- **The expansion with the measures of all its terms multiplied by `c`**
(`ExpansionTerm.smulMeasure`), with the same index type. -/
abbrev smulMeasure : TermExpansion.{u, v, w} V where
  Index := 𝔈.Index
  term ℓ := (𝔈.term ℓ).smulMeasure c

@[simp]
theorem term_smulMeasure (ℓ : 𝔈.Index) : (𝔈.smulMeasure c).term ℓ = (𝔈.term ℓ).smulMeasure c :=
  rfl

/-- The scaled expansion is positive iff the expansion is. -/
@[simp]
theorem isPositive_smulMeasure_iff : (𝔈.smulMeasure c).IsPositive ↔ 𝔈.IsPositive :=
  Iff.rfl

@[simp]
theorem mass_smulMeasure (ℓ : 𝔈.Index) : (𝔈.smulMeasure c).mass ℓ = c * 𝔈.mass ℓ :=
  (𝔈.term ℓ).mass_smulMeasure c

/-- **The total mass of the scaled expansion** is `c ∑_ℓ Z_ℓ`. -/
@[simp]
theorem totalMass_smulMeasure : (𝔈.smulMeasure c).totalMass = c * 𝔈.totalMass :=
  (congrArg tsum (funext (𝔈.mass_smulMeasure c))).trans ENNReal.tsum_mul_left

/-- **The weights do not change** when the measures are multiplied by `c ≠ 0`. -/
@[simp]
theorem weight_smulMeasure (hc : c ≠ 0) (ℓ : 𝔈.Index) :
    (𝔈.smulMeasure c).weight ℓ = 𝔈.weight ℓ := by
  unfold weight
  rw [mass_smulMeasure, totalMass_smulMeasure, ENNReal.toReal_mul,
    ENNReal.toReal_mul, mul_div_mul_left _ _ (by simpa using hc)]

end TermExpansion

end WilsonLoop

end CoreLean
