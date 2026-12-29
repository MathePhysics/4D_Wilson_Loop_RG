module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.NormSq
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# A Gaussian integral restricted to large values on a set of coordinates

Let `E` be a finite-dimensional real inner product space with its Lebesgue measure, `B` a finite
set, and `Q` a real function on `B → E` with `Q(A) ≥ ½ γ₀ Σ_b ‖A(b)‖²`, `γ₀ > 0`.  On the functions
`A` with `‖A(b)‖ ≥ s` at every `b` of a set `S ⊆ B`, the weight `e^{-Q(A)/2}` is at most
`e^{-γ₀ #S s²/8}` times the product of the Gaussians `e^{-γ₀ ‖A(b)‖²/8}`, so that
`∫ ∏_{b ∈ S} 1_T(A(b)) e^{-Q(A)/2} dA ≤ (8π/γ₀)^{dim E · #B/2} e^{-γ₀ #S s²/8}`
for every set `T ⊆ {‖X‖ ≥ s}`.  This is the Gaussian part of the factor of a large fluctuation of
the Balaban Core (`lem:fluctuation-factor`).

## Main statements

* `integral_prod_indicator_mul_exp_neg_le`: the bound, for every `T ⊆ {‖X‖ ≥ s}`.
* `integral_prod_indicator_le_norm_mul_exp_neg_le`: the case `T = {‖X‖ ≥ s}`.

## Implementation notes

No measurability of `Q` or `T` is asked: a non-measurable integrand has the integral `0`.  The
power `(8π/γ₀)^{dim E · #B/2}` is written `√(8π/γ₀)^{dim E · #B}`.  A Mathlib candidate, next to
`GaussianFourier.integral_rexp_neg_mul_sq_norm`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-factor` (proof).
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {B : Type*} [Fintype B]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the functions with `s ≤ ‖A(b)‖` at the points `b ∈ S`, the Gaussian of rate `γ₀/4` is at most
`e^{-γ₀ #S s²/8}` times the Gaussian of rate `γ₀/8`. -/
theorem neg_mul_sum_sq_le_of_le_norm (S : Finset B) {γ₀ s : ℝ} (hγ₀ : 0 ≤ γ₀) (hs : 0 ≤ s)
    (A : B → E) (hA : ∀ b ∈ S, s ≤ ‖A b‖) :
    -(γ₀ / 4 * ∑ b, ‖A b‖ ^ 2) ≤ -(γ₀ * #S * s ^ 2 / 8) + ∑ b, -(γ₀ / 8) * ‖A b‖ ^ 2 := by
  have hS : (#S : ℝ) * s ^ 2 ≤ ∑ b, ‖A b‖ ^ 2 :=
    calc (#S : ℝ) * s ^ 2 = ∑ b ∈ S, s ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ S, ‖A b‖ ^ 2 := sum_le_sum fun b hb ↦ pow_le_pow_left₀ hs (hA b hb) 2
      _ ≤ ∑ b, ‖A b‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ ↦ sq_nonneg _
  rw [← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ γ₀ / 8)]

/-- **A Gaussian integral restricted to large values** (Balaban Core, the proof of
`lem:fluctuation-factor`): let `Q` be a real function of `A : B → E` with
`Q(A) ≥ ½ γ₀ Σ_b ‖A(b)‖²`, `γ₀ > 0`, let `S ⊆ B`, `s ≥ 0` and `T ⊆ {X | s ≤ ‖X‖}`.  Then
`∫ ∏_{b ∈ S} 1_T(A(b)) e^{-Q(A)/2} dA ≤ (8π/γ₀)^{dim E · #B/2} e^{-γ₀ #S s²/8}`. -/
theorem integral_prod_indicator_mul_exp_neg_le (S : Finset B) (Q : (B → E) → ℝ) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hQ : ∀ A, γ₀ / 2 * ∑ b, ‖A b‖ ^ 2 ≤ Q A) {s : ℝ} (hs : 0 ≤ s) {T : Set E}
    (hT : ∀ X ∈ T, s ≤ ‖X‖) :
    ∫ A : B → E, (∏ b ∈ S, T.indicator 1 (A b)) * Real.exp (-(1 / 2) * Q A) ≤
      Real.sqrt (8 * Real.pi / γ₀) ^ (Module.finrank ℝ E * Fintype.card B) *
        Real.exp (-(γ₀ * #S * s ^ 2 / 8)) := by
  set c := Real.exp (-(γ₀ * #S * s ^ 2 / 8))
  set φ : E → ℝ := fun X ↦ Real.exp (-(γ₀ / 8) * ‖X‖ ^ 2)
  -- the Gaussian of rate `γ₀/8` on `E` has the integral `√(8π/γ₀)^{dim E}`
  have hφ : ∫ X, φ X = Real.sqrt (8 * Real.pi / γ₀) ^ Module.finrank ℝ E := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm_eq_sqrt_pow (by positivity),
      div_div_eq_mul_div, mul_comm Real.pi 8]
  have hφi : Integrable φ := GaussianFourier.integrable_rexp_neg_mul_sq_norm (by positivity)
  have hg : Integrable (fun A : B → E ↦ c * ∏ b, φ (A b)) :=
    (Integrable.fintype_prod (f := fun _ ↦ φ) fun _ ↦ hφi).const_mul c
  calc ∫ A : B → E, (∏ b ∈ S, T.indicator 1 (A b)) * Real.exp (-(1 / 2) * Q A)
      ≤ ∫ A : B → E, c * ∏ b, φ (A b) := by
        refine integral_mono_of_nonneg (.of_forall fun A ↦ ?_) hg (.of_forall fun A ↦ ?_)
        · exact mul_nonneg (prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Real.exp_pos _).le
        dsimp only
        by_cases hA : ∀ b ∈ S, A b ∈ T
        · rw [prod_eq_one fun b hb ↦ by simp [hA b hb], one_mul]
          simp only [c, φ, ← Real.exp_sum, ← Real.exp_add]
          refine Real.exp_le_exp.2 (le_trans ?_ (neg_mul_sum_sq_le_of_le_norm S hγ₀.le hs A
            fun b hb ↦ hT _ (hA b hb)))
          nlinarith [hQ A]
        · simp only [not_forall] at hA
          obtain ⟨b, hb, hbT⟩ := hA
          rw [prod_eq_zero hb (by simp [hbT]), zero_mul]
          exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    _ = Real.sqrt (8 * Real.pi / γ₀) ^ (Module.finrank ℝ E * Fintype.card B) * c := by
        rw [integral_const_mul, volume_pi, integral_fintype_prod_eq_prod (fun _ ↦ φ)]
        simp only [hφ, prod_const, card_univ, ← pow_mul]
        ring

/-- **A Gaussian integral restricted to large values**, for the indicator of `{s ≤ ‖X‖}`. -/
theorem integral_prod_indicator_le_norm_mul_exp_neg_le (S : Finset B) (Q : (B → E) → ℝ) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hQ : ∀ A, γ₀ / 2 * ∑ b, ‖A b‖ ^ 2 ≤ Q A) {s : ℝ} (hs : 0 ≤ s) :
    ∫ A : B → E, (∏ b ∈ S, {X : E | s ≤ ‖X‖}.indicator 1 (A b)) * Real.exp (-(1 / 2) * Q A) ≤
      Real.sqrt (8 * Real.pi / γ₀) ^ (Module.finrank ℝ E * Fintype.card B) *
        Real.exp (-(γ₀ * #S * s ^ 2 / 8)) :=
  integral_prod_indicator_mul_exp_neg_le S Q hγ₀ hQ hs fun _ hX ↦ hX
