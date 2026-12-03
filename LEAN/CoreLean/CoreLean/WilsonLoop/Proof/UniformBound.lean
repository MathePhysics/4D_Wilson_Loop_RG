import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The uniform bound from the identity at the stopping scale

[WL] `thm:uniform-bound` follows from three results about the terms `ℓ` of the density at the
stopping step:

* the identity at the stopping scale, [WL] `thm:stopping-identity`: the integrals `Z_ℓ` of the
  terms are nonnegative with a positive sum, and
  `W_K(𝒞) = ∑_{ℓ | Z_ℓ > 0} w_ℓ ⟨Ŵ_ℓ⟩_ℓ` with the weights `w_ℓ = Z_ℓ / ∑_{ℓ'} Z_{ℓ'}`;
* the bound on the terms, [WL] `lem:term-bound`: `|⟨Ŵ_ℓ⟩_ℓ| ≤ e^{B_E + I_*} ∏_{X ∈ Z(ℓ)} ω_A(X)`,
  where the product is empty on the term `ℓ₀` without large fields;
* the weight of the large-field terms, [WL] `prop:large-field-weight`:
  `∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω_A(X) ≤ δ_LF Z_{ℓ₀}`.

This file proves the step from these three results to the bound
`|W_K(𝒞)| ≤ e^{B_E + I_*} (1 + δ_LF)` of [WL] `eq:uniform-bound`, for an abstract finite family
of terms: `a ℓ` stands for the expectation `⟨Ŵ_ℓ⟩_ℓ`, `ω ℓ` for the product
`∏_{X ∈ Z(ℓ)} ω_A(X)`, and `A` for `e^{B_E + I_*}`.

## Main results

* `CoreLean.WilsonLoop.norm_sum_weights_le`: [WL] `eq:uniform-bound-split` and
  `eq:uniform-bound`.
* `CoreLean.WilsonLoop.one_sub_weight_le`: `1 - w_{ℓ₀} ≤ δ_LF` ([WL] `prop:large-field-weight`,
  "in particular").
-/

namespace CoreLean

namespace WilsonLoop

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- **The uniform bound from the identity at the stopping scale**
([WL] `eq:uniform-bound-split`, `eq:uniform-bound`).  Let `Z ℓ ≥ 0` be the integrals of the terms
`ℓ ∈ s`, with a positive sum, and let `ℓ₀ ∈ s` be the term without large fields, with
`ω ℓ₀ = 1`.  If `‖a ℓ‖ ≤ A ω ℓ` on the terms with `Z ℓ > 0` and
`∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`, then the convex combination of the `a ℓ` with the weights
`Z ℓ / ∑_{ℓ'} Z ℓ'` has norm at most `A (1 + δ)`. -/
theorem norm_sum_weights_le {s : Finset ι} {ℓ₀ : ι} (hℓ₀ : ℓ₀ ∈ s) {Z ω : ι → ℝ} {a : ι → ℂ}
    {A δ : ℝ} (hZ : ∀ ℓ ∈ s, 0 ≤ Z ℓ) (hpos : 0 < ∑ ℓ ∈ s, Z ℓ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hω₀ : ω ℓ₀ = 1) (ha : ∀ ℓ ∈ s, 0 < Z ℓ → ‖a ℓ‖ ≤ A * ω ℓ)
    (hweight : ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ ≤ δ * Z ℓ₀) :
    ‖∑ ℓ ∈ s with 0 < Z ℓ, ((Z ℓ / ∑ ℓ' ∈ s, Z ℓ' : ℝ) : ℂ) * a ℓ‖ ≤ A * (1 + δ) := by
  set S : ℝ := ∑ ℓ ∈ s, Z ℓ with hS
  have hZ₀ : Z ℓ₀ ≤ S := single_le_sum hZ hℓ₀
  -- the triangle inequality and the bound on the terms
  have h1 : ‖∑ ℓ ∈ s with 0 < Z ℓ, ((Z ℓ / S : ℝ) : ℂ) * a ℓ‖ ≤
      ∑ ℓ ∈ s with 0 < Z ℓ, Z ℓ / S * (A * ω ℓ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ hℓ ↦ ?_)
    obtain ⟨hℓs, hℓpos⟩ := mem_filter.1 hℓ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hℓpos.le hpos.le)]
    exact mul_le_mul_of_nonneg_left (ha ℓ hℓs hℓpos) (div_nonneg hℓpos.le hpos.le)
  -- the terms with `Z ℓ = 0` contribute nothing
  have h2 : ∑ ℓ ∈ s with 0 < Z ℓ, Z ℓ / S * (A * ω ℓ) = ∑ ℓ ∈ s, Z ℓ / S * (A * ω ℓ) := by
    refine sum_filter_of_ne fun ℓ hℓ hne ↦ lt_of_le_of_ne (hZ ℓ hℓ) fun h0 ↦ hne ?_
    rw [← h0]
    simp
  -- the term `ℓ₀` and the weight of the others
  have h3 : ∑ ℓ ∈ s, Z ℓ / S * (A * ω ℓ) = A / S * (Z ℓ₀ + ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ) := by
    rw [← add_sum_erase s _ hℓ₀, hω₀, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun ℓ _ ↦ by ring
  have h4 : A / S * (Z ℓ₀ + ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ) ≤ A / S * ((1 + δ) * S) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hA hpos.le)
    nlinarith [mul_le_mul_of_nonneg_left hZ₀ hδ]
  calc ‖∑ ℓ ∈ s with 0 < Z ℓ, ((Z ℓ / S : ℝ) : ℂ) * a ℓ‖
      ≤ A / S * ((1 + δ) * S) := by rw [h2, h3] at h1; exact h1.trans h4
    _ = A * (1 + δ) := by field_simp

/-- The weight of the terms with large fields: if `∑_{ℓ ≠ ℓ₀} Z ℓ ≤ δ Z ℓ₀`, then
`1 - w_{ℓ₀} ≤ δ` ([WL] `prop:large-field-weight`). -/
theorem one_sub_weight_le {s : Finset ι} {ℓ₀ : ι} (hℓ₀ : ℓ₀ ∈ s) {Z : ι → ℝ} {δ : ℝ}
    (hZ : ∀ ℓ ∈ s, 0 ≤ Z ℓ) (hpos : 0 < ∑ ℓ ∈ s, Z ℓ) (hδ : 0 ≤ δ)
    (hweight : ∑ ℓ ∈ s.erase ℓ₀, Z ℓ ≤ δ * Z ℓ₀) :
    1 - Z ℓ₀ / ∑ ℓ ∈ s, Z ℓ ≤ δ := by
  have hZ₀ : Z ℓ₀ ≤ ∑ ℓ ∈ s, Z ℓ := single_le_sum hZ hℓ₀
  have hsplit : ∑ ℓ ∈ s, Z ℓ = Z ℓ₀ + ∑ ℓ ∈ s.erase ℓ₀, Z ℓ := (add_sum_erase s _ hℓ₀).symm
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hZ₀ hδ]

end WilsonLoop

end CoreLean
