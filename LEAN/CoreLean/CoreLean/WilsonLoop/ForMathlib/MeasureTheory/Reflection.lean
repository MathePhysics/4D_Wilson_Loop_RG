module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.Chessboard
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Reflection positivity, Cauchy–Schwarz and the chessboard inequality

[WL] `lem:lattice-reflection-positivity` and [FV] `lem:sparse`. Positivity on linear
combinations of two half-space observables gives the reflection Cauchy–Schwarz bound
(`MeasureTheory.norm_integral_mul_conj_comp_sq_le`). For a mixed expectation on a product
of even cycles the same two-term positivity gives `Chessboard.norm_le_prod_rpow`.

Only positivity of the scalar quadratic is needed. In particular one need not first
prove that the form is Hermitian or quotient by its kernel.
-/

@[expose] public section

open scoped ComplexOrder ComplexConjugate

/-- Cauchy–Schwarz for two tests of a positive complex form ([FV] `lem:sparse`).
The imaginary parts at `±1` and `±I` determine the reverse cross term. -/
theorem Complex.norm_sq_le_mul_of_nonneg {a b c d : ℂ}
    (h : ∀ z : ℂ, 0 ≤ a + conj z * b + z * c + z * conj z * d) :
    ‖b‖ ^ 2 ≤ ‖a‖ * ‖d‖ := by
  by_cases hb : b = 0
  · simpa [hb] using mul_nonneg (norm_nonneg a) (norm_nonneg d)
  have hi (z) := (nonneg_iff.mp (h z)).2
  have hc : c = conj b := by
    apply Complex.ext
    · have h₁ := hi I
      have h₂ := hi (-I)
      simp [mul_im] at h₁ h₂ ⊢
      linarith
    · have h₁ := hi 1
      have h₂ := hi (-1)
      simp at h₁ h₂ ⊢
      linarith
  subst c
  have hp (t : ℝ) : 0 ≤ d.re * ‖b‖ ^ 2 * (t * t) + (2 * ‖b‖ ^ 2) * t + a.re := by
    have ht := (nonneg_iff.mp (h (t * b))).1
    simp only [add_re, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im] at ht
    rw [← normSq_eq_norm_sq, normSq_apply]
    linarith only [ht]
  have hs := discrim_le_zero hp
  unfold discrim at hs
  have he : ‖b‖ ^ 2 ≤ a.re * d.re := by
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hb) 2)
    linarith only [hs]
  refine he.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_re_le_norm a) (abs_re_le_norm d) (abs_nonneg _) (norm_nonneg _)

/-- **Mixed chessboard inequality from reflection positivity** ([FV] `lem:sparse`).
For each cut the two tests are the positive half and the reflection of the negative half.
The diagonal entries are the two copies and the cross terms are the original and reflected
labellings. This applies also to multilinear functionals on cell observables. -/
theorem Chessboard.norm_le_prod_rpow {ι α : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    [∀ i, NeZero (n i)] (hn : ∀ i, Even (n i)) (φ : (Cell n → α) → ℂ)
    (h : ∀ f i a (z : ℂ), 0 ≤ φ (f ∘ fold i a true) + conj z * φ f +
      z * φ (f ∘ reflect i (2 * a - 1)) + z * conj z * φ (f ∘ fold i a false))
    (f : Cell n → α) :
    ‖φ f‖ ≤ ∏ x, ‖φ (fun _ ↦ f x)‖ ^ (Fintype.card (Cell n) : ℝ)⁻¹ :=
  le_prod_rpow hn (fun g ↦ ‖φ g‖) (fun _ ↦ norm_nonneg _)
    (fun g i a ↦ Complex.norm_sq_le_mul_of_nonneg (h g i a)) f

namespace MeasureTheory

/-- **Cauchy–Schwarz for the reflection form** ([WL] `lem:lattice-reflection-positivity`,
[FV] `lem:sparse`). Apply reflection positivity to the half-space tests `F + z G`. -/
theorem norm_integral_mul_conj_comp_sq_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {θ : X → X} (hθ : Measurable θ)
    {F G : X → ℂ} (hF : Measurable F) (hG : Measurable G) {C D : ℝ}
    (hC : ∀ x, ‖F x‖ ≤ C) (hD : ∀ x, ‖G x‖ ≤ D)
    (h : ∀ z : ℂ, 0 ≤ ∫ x, (F x + z * G x) * conj (F (θ x) + z * G (θ x)) ∂μ) :
    ‖∫ x, F x * conj (G (θ x)) ∂μ‖ ^ 2 ≤
      ‖∫ x, F x * conj (F (θ x)) ∂μ‖ * ‖∫ x, G x * conj (G (θ x)) ∂μ‖ := by
  have hint {f g : X → ℂ} {A B : ℝ} (hf : Measurable f) (hg : Measurable g)
      (ha : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x, ‖g x‖ ≤ B) :
      Integrable (fun x ↦ f x * conj (g (θ x))) μ := by
    refine Integrable.of_bound (hf.mul (Complex.continuous_conj.measurable.comp
      (hg.comp hθ))).aestronglyMeasurable (A * B) (.of_forall fun x ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (ha x) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (ha x))
  apply Complex.norm_sq_le_mul_of_nonneg (c := ∫ x, G x * conj (F (θ x)) ∂μ)
  intro z
  have h₁ := hint hF hF hC hC
  have h₂ := (hint hF hG hC hD).const_mul (conj z)
  have h₃ := (hint hG hF hD hC).const_mul z
  have h₄ := (hint hG hG hD hD).const_mul (z * conj z)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add' h₁ h₂, ← integral_add' (h₁.add h₂) h₃,
    ← integral_add' ((h₁.add h₂).add h₃) h₄]
  refine (h z).trans_eq (integral_congr_ae (.of_forall fun x ↦ ?_))
  simp only [Pi.add_apply, map_add, map_mul]
  ring

end MeasureTheory
