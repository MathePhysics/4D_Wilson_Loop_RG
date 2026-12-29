module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Comparing two weighted integrals

`MeasureTheory.norm_integral_smul_sub_le` separates the cost of changing the weights in
`L¹` from that of changing the observable on the intersection of the supports.
This is the step for the conditional words in [WL] `sec:cauchy-proof`.
-/

@[expose] public section

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Changing the weights costs their `L¹` distance times the bound for the observables.
The observables need only be bounded on their respective supports, and close where both
weights are nonzero ([WL] proof of `thm:cauchy`). -/
theorem norm_integral_smul_sub_le {a b : Ω → ℝ} {u v : Ω → E} {B d : ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hu : Integrable (fun x ↦ a x • u x) μ) (hv : Integrable (fun x ↦ b x • v x) μ)
    (huB : ∀ᵐ x ∂μ, a x ≠ 0 → ‖u x‖ ≤ B) (hvB : ∀ᵐ x ∂μ, b x ≠ 0 → ‖v x‖ ≤ B)
    (hd : 0 ≤ d) (huv : ∀ᵐ x ∂μ, a x ≠ 0 → b x ≠ 0 → ‖v x - u x‖ ≤ d) :
    ‖(∫ x, b x • v x ∂μ) - ∫ x, a x • u x ∂μ‖ ≤
      B * (∫ x, |b x - a x| ∂μ) + d * ∫ x, |b x| ∂μ := by
  have h₁ : Integrable (fun x ↦ B * |b x - a x|) μ := (hb.sub ha).abs.const_mul B
  have h₂ := hb.abs.const_mul d
  rw [← integral_sub hv hu, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ h₂]
  refine norm_integral_le_of_norm_le (h₁.add h₂) ?_
  filter_upwards [huB, hvB, huv] with x hux hvx hx
  change ‖b x • v x - a x • u x‖ ≤ B * |b x - a x| + d * |b x|
  by_cases hb₀ : b x = 0
  · by_cases ha₀ : a x = 0
    · simp [ha₀, hb₀]
    rw [hb₀, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, zero_sub,
      abs_neg, abs_zero, mul_zero, add_zero, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hux ha₀) (abs_nonneg _)
  by_cases ha₀ : a x = 0
  · rw [ha₀, zero_smul, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_comm B]
    exact (mul_le_mul_of_nonneg_left (hvx hb₀) (abs_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hd (abs_nonneg _)))
  rw [show b x • v x - a x • u x =
      (b x - a x) • u x + b x • (v x - u x) by rw [sub_smul, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm B, mul_comm d]
  exact add_le_add (mul_le_mul_of_nonneg_left (hux ha₀) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hx ha₀ hb₀) (abs_nonneg _))

end MeasureTheory
