module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.InvSMul
public import CoreLean.WilsonLoop.Proof.MatchedLabelComparison
public import CoreLean.WilsonLoop.Proof.StoppingTerms

/-!
# The stopping-scale shells of two runs

## Main results

* `TrivialTermPresentation` presents the mass and numerator of the trivial term against a common
  measure. `TrivialTermPresentation.replaced` replaces just its test in the quotient.
* `stopping_shells` bounds the effect of both replacements on the difference of the two
  Wilson loops by `stoppingShellRate` times the uniform bound for the loop.
* `summable_stoppingShellRate` proves summability for the geometric error at `K' = K - j_q`.

## Implementation notes

[WL] `prop:stopping-shells` exchanges the tests in both directions. Each run needs its
density and word wherever **either** test is positive. One may extend both by zero outside
this union. The upper estimate on the remaining density must cover the union, and the
small-ball lower bound of `eq:trivial-term-lower` must hold for both choices of test.
These are inputs here. The one-sided excess on the original support alone would only
control removal. We keep the scalar factor of each run in the mass bounds.

We use `StoppingTerms.eq_numerator_div` and `inv_add_smul_add_sub_inv_smul` as in
[WL] `eq:removal`. The estimate uses the new denominator and a bound on the original
quotient, as in `StoppingTerms.norm_le`.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace CoreLean.WilsonLoop

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L k N : ℕ}
    {W : ℂ} {T : StoppingTerms W L k} {a b : Ω → ℝ} {B C κ : ℝ}

/-- Integral data for the trivial term of one run in [WL] `prop:stopping-shells`.
The original test is `a`, its replacement is `b`. The bounds are those used in the
proofs of `prop:large-field-weight`, `lem:term-bound` and `thm:uniform-bound`. -/
structure TrivialTermPresentation (T : StoppingTerms W L k) (μ : Measure Ω)
    (a b : Ω → ℝ) (B C : ℝ) where
  /-- Remaining density of the term in physical coordinates, including the scalar factor. -/
  ρ : Ω → ℝ
  /-- Conditional loop on this term in the same coordinates. -/
  word : Ω → ℂ
  /-- Scalar factor divided out in [WL] `eq:trivial-term-lower`. -/
  scale : ℝ
  scale_pos : 0 < scale
  nonneg : ∀ᵐ x ∂μ, 0 ≤ ρ x
  integrable : Integrable ρ μ
  original_measurable : AEStronglyMeasurable a μ
  replacement_measurable : AEStronglyMeasurable b μ
  word_measurable : AEStronglyMeasurable word μ
  word_bound : ∀ᵐ x ∂μ, ‖word x‖ ≤ B
  loop_bound : ‖W‖ ≤ B
  mass_eq : T.mass T.trivialTerm = ∫ x, a x * ρ x ∂μ
  numerator_eq : T.termNumerator T.trivialTerm = ∫ x, (a x * ρ x) • word x ∂μ
  upper : (∫ x, ρ x ∂μ) ≤ scale * exp C
  lower : scale * exp (-C) ≤ min (T.mass T.trivialTerm) (∫ x, b x * ρ x ∂μ)

namespace TrivialTermPresentation

variable (A : TrivialTermPresentation T μ a b B C)

/-- [WL] `prop:stopping-shells`. Exchange the stopping test of `ℓ₀` in both numerator
and denominator, leaving every other term unchanged. The result depends on the chosen
extension of `ρ` and `word` to `{b > 0} \ {a > 0}`. Neither `mass_eq` nor `numerator_eq`
fixes their values there. In [WL] they are the density and word of the actual integrand
of the trivial term on that region. -/
def replaced : ℂ :=
  (T.numerator - T.termNumerator T.trivialTerm + ∫ x, (b x * A.ρ x) • A.word x ∂μ) /
    ((T.totalMass - T.mass T.trivialTerm + ∫ x, b x * A.ρ x ∂μ : ℝ) : ℂ)

/-- [WL] `prop:stopping-shells` for one run before division. A uniform difference
`q` of its tests costs at most `q` times the sharp mass bound. -/
theorem abs_mass_sub_and_norm_numerator_sub_le {q : ℝ} (hq : 0 ≤ q)
    (ha : ∀ᵐ x ∂μ, a x ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ᵐ x ∂μ, b x ∈ Set.Icc (0 : ℝ) 1)
    (hab : ∀ᵐ x ∂μ, |a x - b x| ≤ q) :
    |(∫ x, b x * A.ρ x ∂μ) - T.mass T.trivialTerm| ≤ q * (A.scale * exp C) ∧
    ‖(∫ x, (b x * A.ρ x) • A.word x ∂μ) - T.termNumerator T.trivialTerm‖ ≤
      B * (q * (A.scale * exp C)) := by
  have integ {p : Ω → ℝ} (hp : ∀ᵐ x ∂μ, p x ∈ Set.Icc (0 : ℝ) 1)
      (hm : AEStronglyMeasurable p μ) : Integrable (fun x ↦ p x * A.ρ x) μ :=
    A.integrable.bdd_mul (c := 1) hm (hp.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg hx.1]
      exact hx.2)
  have hA := integ ha A.original_measurable
  have hB := integ hb A.replacement_measurable
  have hB₀ := (norm_nonneg W).trans A.loop_bound
  have h := matched_label_comparison (D := 0) (d := 0) (u := A.word) (v := A.word)
    (ha.mono fun _ hx ↦ hx.1) (hb.mono fun _ hx ↦ hx.1) A.nonneg A.nonneg hA hB
    (hA.smul_bdd B A.word_measurable A.word_bound)
    (hB.smul_bdd B A.word_measurable A.word_bound)
    (by simp) (A.integrable.const_mul q) (by
      filter_upwards [hab, A.nonneg] with x hx hρ
      rw [← add_mul, ← neg_sub (a x), posPart_neg, posPart_add_negPart]
      exact mul_le_mul_of_nonneg_right hx hρ)
    hB₀ (A.word_bound.mono fun _ hx _ ↦ hx) (A.word_bound.mono fun _ hx _ ↦ hx)
    le_rfl (by simp)
  simp only [zero_mul, zero_add, add_zero, integral_const_mul] at h
  rw [A.mass_eq, A.numerator_eq]
  have hqρ := mul_le_mul_of_nonneg_left A.upper hq
  exact ⟨h.1.trans hqρ, h.2.trans (mul_le_mul_of_nonneg_left hqρ hB₀)⟩

/-- One run contributes a factor two in [WL] `eq:stopping-shells`, from the
numerator and denominator in `eq:removal`. -/
theorem norm_replaced_sub_le {q : ℝ} (hq : 0 ≤ q)
    (ha : ∀ᵐ x ∂μ, a x ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ᵐ x ∂μ, b x ∈ Set.Icc (0 : ℝ) 1)
    (hab : ∀ᵐ x ∂μ, |a x - b x| ≤ q) :
    ‖A.replaced - W‖ ≤ 2 * q * exp (2 * C) * B := by
  obtain ⟨hm, hn⟩ := A.abs_mass_sub_and_norm_numerator_sub_le hq ha hb hab
  let dz := (∫ x, b x * A.ρ x ∂μ) - T.mass T.trivialTerm
  let dn := (∫ x, (b x * A.ρ x) • A.word x ∂μ) - T.termNumerator T.trivialTerm
  let z := T.totalMass + dz
  have hl : 0 < A.scale * exp (-C) := mul_pos A.scale_pos (exp_pos _)
  have hrest := T.mass_le_totalMass T.trivialTerm
  have hZ := hl.trans_le ((le_min_iff.mp A.lower).1.trans hrest)
  have hz : A.scale * exp (-C) ≤ z := by
    dsimp only [z, dz]
    rw [← add_sub_assoc, ← sub_add_eq_add_sub]
    exact (le_min_iff.mp A.lower).2.trans (le_add_of_nonneg_left (sub_nonneg.mpr hrest))
  have hz₀ := hl.trans_le hz
  have hW : T.totalMass⁻¹ • T.numerator = W := by
    rw [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul]
    exact T.eq_numerator_div.symm
  have hnew : A.replaced = z⁻¹ • (T.numerator + dn) := by
    rw [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul, replaced]
    simp only [sub_add_eq_add_sub, add_sub_assoc, z, dz, dn]
  have heq := inv_add_smul_add_sub_inv_smul (dz := dz) hZ.ne' hz₀.ne' T.numerator dn
  rw [← hnew, hW] at heq
  apply le_of_mul_le_mul_right _ hl
  calc
    _ ≤ ‖A.replaced - W‖ * z := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = ‖dn - dz • W‖ := by
      rw [mul_comm, ← Real.norm_of_nonneg hz₀.le, ← norm_smul, heq, smul_inv_smul₀ hz₀.ne']
    _ ≤ B * (q * (A.scale * exp C)) + q * (A.scale * exp C) * B := by
      refine (norm_sub_le _ _).trans (add_le_add hn ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hm A.loop_bound (norm_nonneg _) ((abs_nonneg _).trans hm)
    _ = _ := by
      rw [two_mul C, exp_add, exp_neg]
      have := exp_pos C
      field_simp
      ring

end TrivialTermPresentation

/-- [WL] `eq:stopping-shells`, with `N = N_q` and `δ = δᶠ_{K'}`. -/
def stoppingShellRate (κ C : ℝ) (N : ℕ) (δ : ℝ) : ℝ :=
  4 * κ⁻¹ * exp (2 * C) * (N : ℝ) ^ 4 * δ

/-- [WL] `prop:stopping-shells`. Replacing each run's stopping test by the other's
changes the difference of the Wilson loops by at most `b^{(S)}_K B`. The comparison hypothesis
is `cor:tested-quantities` at the stopping step, restricted to `min(fᴬ, fᴮ) < (1 + κ)t`.
Both cutoffs vanish outside this region. -/
theorem stopping_shells {W' : ℂ} {k' : ℕ} {T' : StoppingTerms W' L k'}
    {s : Finset ι} {f g : Ω → ι → ℝ≥0∞} {t : ℝ≥0∞} {δ : ℝ≥0}
    (A : TrivialTermPresentation T μ (fun x ↦ softProduct κ t (f x) s)
      (fun x ↦ softProduct κ t (g x) s) B C)
    (A' : TrivialTermPresentation T' μ (fun x ↦ softProduct κ t (g x) s)
      (fun x ↦ softProduct κ t (f x) s) B C)
    (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞) (hcard : s.card ≤ N ^ 4)
    (h : ∀ᵐ x ∂μ, ∀ i ∈ s, min (f x i) (g x i) < (1 + ENNReal.ofReal κ) * t →
      absDiff (f x i) (g x i) ≤ δ * t) :
    ‖(A'.replaced - A.replaced) - (W' - W)‖ ≤ stoppingShellRate κ C N δ * B := by
  let q := (N : ℝ) ^ 4 * (δ / κ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hab : ∀ᵐ x ∂μ, |softProduct κ t (f x) s - softProduct κ t (g x) s| ≤ q := by
    filter_upwards [h] with x hx
    exact (abs_softProduct_sub_le hκ ht₀ ht hx).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg δ.coe_nonneg hκ.le))
  have mem (u : Ω → ι → ℝ≥0∞) : ∀ᵐ x ∂μ, softProduct κ t (u x) s ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun _ ↦ softProduct_mem_Icc _ _ _ _
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add
    (A'.norm_replaced_sub_le hq (mem g) (mem f)
      (hab.mono fun _ hx ↦ (abs_sub_comm _ _).trans_le hx))
    (A.norm_replaced_sub_le hq (mem f) (mem g) hab)).trans_eq ?_)
  unfold q stoppingShellRate
  rw [div_eq_mul_inv]
  ring

/-- Summability in [WL] `prop:stopping-shells`. The fixed `D` includes the logarithmic
factor in `cor:tested-quantities`. The remaining factor is `L^{-σ(K-j)}`. -/
theorem summable_stoppingShellRate (κ C D : ℝ) (N j : ℕ) {L σ : ℝ} (hL : 1 < L) (hσ : 0 < σ) :
    Summable (fun K : ℕ ↦ stoppingShellRate κ C N (D * L ^ (-σ * ((K - j : ℕ) : ℝ)))) := by
  have hL₀ := zero_le_one.trans hL.le
  apply (summable_nat_add_iff j).mp
  simp only [Nat.add_sub_cancel, rpow_mul_natCast hL₀, stoppingShellRate]
  exact ((summable_geometric_of_lt_one (rpow_nonneg hL₀ _)
    (rpow_lt_one_of_one_lt_of_neg hL (neg_lt_zero.mpr hσ))).mul_left D).mul_left _

end

end CoreLean.WilsonLoop
