import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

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
an abstract countable family of terms.  The weights and term expectations of an expansion of a
density are those of `CoreLean.WilsonLoop.TermExpansion` (`Core/TermExpansion.lean`), where the
bound is restated for them.

## Main results

* `CoreLean.WilsonLoop.norm_tsum_weights_le`: a convex combination `∑' ℓ, (Z ℓ / S) • a ℓ` has
  norm at most `A (1 + δ)` if `‖a ℓ‖ ≤ A ω ℓ`, `ω ℓ₀ = 1`, and `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`.

## Implementation notes

The family is indexed by an arbitrary type and summed with `tsum`; for a finite index type the
sums are finite sums (`tsum_fintype`).  The sum over `ℓ ≠ ℓ₀` is written
`∑' ℓ, if ℓ = ℓ₀ then 0 else Z ℓ * ω ℓ`, the form of `Summable.tsum_eq_add_tsum_ite`.
-/

namespace CoreLean

namespace WilsonLoop

variable {ι E : Type*} [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The convex-combination bound of [WL] `eq:uniform-bound-split` and `eq:uniform-bound`.**
Let `Z ℓ ≥ 0` be numbers with a positive sum `S = ∑' ℓ, Z ℓ`, and let `ℓ₀` be an index with
`ω ℓ₀ = 1`.  If `‖a ℓ‖ ≤ A ω ℓ` on the terms with `Z ℓ > 0`, the family `Z ℓ ω ℓ` is summable,
and `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀`, then the convex combination `∑' ℓ, (Z ℓ / S) • a ℓ` has norm
at most `A (1 + δ)`.  The terms with `Z ℓ = 0` vanish, so that the sum is the one of [WL] over
the terms with `Z ℓ > 0`.

In [WL], `Z ℓ` is the integral of the term `ℓ` of the density at the stopping step, `ℓ₀` is the
term without large fields, `a ℓ = ⟨Ŵ_ℓ⟩_ℓ`, `ω ℓ = ∏_{X ∈ Z(ℓ)} ω_A(X)`, `A = e^{B_E + I_*}`,
and `δ = δ_LF`.  The hypothesis `‖a ℓ‖ ≤ A * ω ℓ` is [WL] `lem:term-bound`, a pointwise bound
on `Ŵ_ℓ`, together with the positivity of the functional `⟨·⟩_ℓ`, a normalised integral
against a positive measure; the hypothesis on the weights is
[WL] `prop:large-field-weight`. -/
theorem norm_tsum_weights_le {ℓ₀ : ι} {Z ω : ι → ℝ} {a : ι → E} {A δ : ℝ}
    (hZ : ∀ ℓ, 0 ≤ Z ℓ) (hpos : 0 < ∑' ℓ, Z ℓ) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hω₀ : ω ℓ₀ = 1)
    (ha : ∀ ℓ, 0 < Z ℓ → ‖a ℓ‖ ≤ A * ω ℓ) (hZω : Summable fun ℓ ↦ Z ℓ * ω ℓ)
    (hweight : ∑' ℓ, (if ℓ = ℓ₀ then 0 else Z ℓ * ω ℓ) ≤ δ * Z ℓ₀) :
    ‖∑' ℓ, (Z ℓ / ∑' ℓ', Z ℓ') • a ℓ‖ ≤ A * (1 + δ) := by
  set S : ℝ := ∑' ℓ, Z ℓ
  have hsum : Summable Z := by
    by_contra h
    exact hpos.ne' (tsum_eq_zero_of_not_summable h)
  have hZ₀ : Z ℓ₀ ≤ S := hsum.le_tsum ℓ₀ fun ℓ _ ↦ hZ ℓ
  -- the triangle inequality and the bound on the terms
  have hbound : ∀ ℓ, ‖(Z ℓ / S) • a ℓ‖ ≤ A / S * (Z ℓ * ω ℓ) := fun ℓ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hZ ℓ) hpos.le)]
    rcases (hZ ℓ).eq_or_lt with h0 | hℓpos
    · simp [← h0]
    · calc Z ℓ / S * ‖a ℓ‖ ≤ Z ℓ / S * (A * ω ℓ) :=
            mul_le_mul_of_nonneg_left (ha ℓ hℓpos) (div_nonneg hℓpos.le hpos.le)
        _ = A / S * (Z ℓ * ω ℓ) := by ring
  -- the term `ℓ₀` and the weight of the others
  have hsplit : ∑' ℓ, Z ℓ * ω ℓ ≤ (1 + δ) * S := by
    rw [hZω.tsum_eq_add_tsum_ite ℓ₀, hω₀, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hZ₀ hδ]
  calc ‖∑' ℓ, (Z ℓ / S) • a ℓ‖
      ≤ A / S * ∑' ℓ, Z ℓ * ω ℓ := tsum_of_norm_bounded (hZω.hasSum.mul_left _) hbound
    _ ≤ A / S * ((1 + δ) * S) := mul_le_mul_of_nonneg_left hsplit (div_nonneg hA hpos.le)
    _ = A * (1 + δ) := by field_simp

end WilsonLoop

end CoreLean
