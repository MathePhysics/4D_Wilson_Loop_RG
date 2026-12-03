import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A bound on a convex combination with one distinguished term

[WL] `thm:uniform-bound` follows from three results about the terms `ℓ` of the density at the
stopping step:

* the identity at the stopping scale, [WL] `thm:stopping-identity`: the integrals `Z_ℓ` of the
  terms are nonnegative with a positive sum, and
  `W_K(𝒞) = ∑_{ℓ | Z_ℓ > 0} w_ℓ ⟨Ŵ_ℓ⟩_ℓ` with the weights `w_ℓ = Z_ℓ / ∑_{ℓ'} Z_{ℓ'}`;
* the bound on the terms, [WL] `lem:term-bound`: `|Ŵ_ℓ| ≤ e^{B_E + I_*} ∏_{X ∈ Z(ℓ)} ω_A(X)`,
  where the product is empty on the term `ℓ₀` without large fields;
* the weight of the large-field terms, [WL] `prop:large-field-weight`:
  `∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω_A(X) ≤ δ_LF Z_{ℓ₀}`.

This file proves the elementary step from bounds of this form to
`|W_K(𝒞)| ≤ e^{B_E + I_*} (1 + δ_LF)` ([WL] `eq:uniform-bound-split`, `eq:uniform-bound`), for
an abstract finite family of terms.  It contains no statement about the densities of [WL],
which are not yet defined in Lean: the three results above are not formalised.

## Main results

* `CoreLean.WilsonLoop.norm_sum_weights_le`: a convex combination `∑ ℓ, (Z ℓ / S) • a ℓ` has
  norm at most `A (1 + δ)` if `‖a ℓ‖ ≤ A ω ℓ`, `ω ℓ₀ = 1`, and `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`.
-/

namespace CoreLean

namespace WilsonLoop

open Finset

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The convex-combination bound of [WL] `eq:uniform-bound-split` and `eq:uniform-bound`.**
Let `Z ℓ ≥ 0` be numbers indexed by `ℓ ∈ s` with a positive sum `S`, and let `ℓ₀ ∈ s` with
`ω ℓ₀ = 1`.  If `‖a ℓ‖ ≤ A ω ℓ` on the terms with `Z ℓ > 0` and
`∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`, then the convex combination `∑ ℓ, (Z ℓ / S) • a ℓ` has norm at
most `A (1 + δ)`.  The terms with `Z ℓ = 0` vanish, so that the sum is the one of [WL] over
the terms with `Z ℓ > 0`.

In [WL], `Z ℓ` is the integral of the term `ℓ` of the density at the stopping step, `ℓ₀` is the
term without large fields, `a ℓ = ⟨Ŵ_ℓ⟩_ℓ`, `ω ℓ = ∏_{X ∈ Z(ℓ)} ω_A(X)`, `A = e^{B_E + I_*}`,
and `δ = δ_LF`.  The hypothesis `‖a ℓ‖ ≤ A * ω ℓ` is [WL] `lem:term-bound`, a pointwise bound
on `Ŵ_ℓ`, together with the positivity of the functional `⟨·⟩_ℓ`, a normalised integral
against a positive measure; the hypothesis on the weights is
[WL] `prop:large-field-weight`. -/
theorem norm_sum_weights_le {s : Finset ι} {ℓ₀ : ι} (hℓ₀ : ℓ₀ ∈ s) {Z ω : ι → ℝ} {a : ι → E}
    {A δ : ℝ} (hZ : ∀ ℓ ∈ s, 0 ≤ Z ℓ) (hpos : 0 < ∑ ℓ ∈ s, Z ℓ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hω₀ : ω ℓ₀ = 1) (ha : ∀ ℓ ∈ s, 0 < Z ℓ → ‖a ℓ‖ ≤ A * ω ℓ)
    (hweight : ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ ≤ δ * Z ℓ₀) :
    ‖∑ ℓ ∈ s, (Z ℓ / ∑ ℓ' ∈ s, Z ℓ') • a ℓ‖ ≤ A * (1 + δ) := by
  set S : ℝ := ∑ ℓ ∈ s, Z ℓ with hS
  have hZ₀ : Z ℓ₀ ≤ S := single_le_sum hZ hℓ₀
  -- the triangle inequality and the bound on the terms
  have h1 : ‖∑ ℓ ∈ s, (Z ℓ / S) • a ℓ‖ ≤ ∑ ℓ ∈ s, Z ℓ / S * (A * ω ℓ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ℓ hℓ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hZ ℓ hℓ) hpos.le)]
    rcases (hZ ℓ hℓ).eq_or_lt with h0 | hℓpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (ha ℓ hℓ hℓpos) (div_nonneg hℓpos.le hpos.le)
  -- the term `ℓ₀` and the weight of the others
  have h3 : ∑ ℓ ∈ s, Z ℓ / S * (A * ω ℓ) = A / S * (Z ℓ₀ + ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ) := by
    rw [← add_sum_erase s _ hℓ₀, hω₀, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun ℓ _ ↦ by ring
  have h4 : A / S * (Z ℓ₀ + ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ) ≤ A / S * ((1 + δ) * S) := by
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hA hpos.le)
    nlinarith [mul_le_mul_of_nonneg_left hZ₀ hδ]
  calc ‖∑ ℓ ∈ s, (Z ℓ / S) • a ℓ‖
      ≤ A / S * ((1 + δ) * S) := by rw [h3] at h1; exact h1.trans h4
    _ = A * (1 + δ) := by field_simp

end WilsonLoop

end CoreLean
