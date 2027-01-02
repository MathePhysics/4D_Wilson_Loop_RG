module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpWeightedSum
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.ExpMulProd

/-!
# The vacuum factor of a marked polymer on two tori — [WL] `eq:vacuum-factor-pair`

The number `e^{-Ψ⁰_∘(M)}` of a marked polymer `M` contains the sum `Ψ⁰_∘(M)` over all clusters of
vacuum polymers incompatible with `M`. On two tori the clusters which embed in the smaller one
have equal weights and cancel in the difference of the two sums. The others are large, and their
exponential weight makes the two tails small. This file bounds the pair of exponentials in the
norm `N` of `eq:pair-norm`, for two arbitrary families of complex numbers with such a matching.

## Main statements

* `pairNorm_exp_neg_le_of_matched_sums`: `eq:vacuum-factor-pair` for matched families, with both
  of its inequalities.

## Implementation notes

In the application `u = ι_{T,k+1}/(16M)` and `B = c #(M)`. For a marked polymer `M` that embeds,
the covering map (text after `lem:torus-condition`) matches the embedding clusters incompatible
with `M` to those incompatible with its lift. The weights agree by `lem:action-two-tori`.
By `lem:torus-condition` a cluster that fails the embedding test for the smaller torus has
connected support of diameter at least `ι_{T,k}/8`. Counting its cubes in the proof of
`prop:torus-consistency`(iii) gives the cost `2u = ι_{T,k+1}/(8M)` as a lower bound.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:pair-norm`,
  `lem:pair-norm`, `prop:torus-consistency`(iii), `eq:vacuum-factor-pair`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {K K' : Type*}

@[deprecated (since := "2027-01-01")]
alias norm_tsum_sub_tsum_le_of_matched := norm_tsum_sub_tsum_le_of_equiv

/-- The real-part consequence of the norm bound for [WL] `eq:vacuum-factor-pair`. -/
theorem re_neg_tsum_le_of_weighted_sum {x : K → ℂ} {D : K → ℝ} (hD : 0 ≤ D) {B : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z) : (-∑' i, x i).re ≤ B :=
  (Complex.re_le_norm _).trans ((norm_neg _).trans_le (norm_tsum_le_of_weighted_sum hD hx))

/-- **The vacuum factor in the norm of a pair** ([WL] `eq:vacuum-factor-pair`, both inequalities,
for abstract families): let `x` and `y` agree on matched indices, let the unmatched nonzero terms
have cost at least `2u`, and let the norms weighted by the exponential of the cost have sums at
most `B`. Then the exponentials of the negative sums satisfy
`N(e^{-Σx}, e^{-Σy}) ≤ e^B (1 + 2B e^{-u}) ≤ e^{2B}`, where `N` has the weight `e^u` on the
difference and `2e^{-u} ≤ 1`.

Assumed here are the bijection from the covering map after `lem:torus-condition`, equal weights
from `lem:action-two-tori`, the cost bound from `lem:torus-condition` and the cube count in
`prop:torus-consistency`(iii), and the weighted sums from Core `lem:fluctuation-kp`(iv).
The second inequality also assumes `hu : 2 * Real.exp (-u) ≤ 1`, expected from
`eq:torus-margin-bound` in the proof of `prop:torus-consistency`(iii). -/
theorem pairNorm_exp_neg_le_of_matched_sums
    (x : K → ℂ) (y : K' → ℂ) {A : Set K} {A' : Set K'}
    (e : A ≃ A') (he : ∀ i : A, x i = y (e i))
    {D : K → ℝ} {D' : K' → ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    {B u : ℝ} (hu : 2 * Real.exp (-u) ≤ 1)
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hy : ∃ z ≤ B, HasSum (fun i ↦ ‖y i‖ * Real.exp (D' i)) z)
    (hl : ∀ i ∉ A, x i ≠ 0 → 2 * u ≤ D i)
    (hr : ∀ i ∉ A', y i ≠ 0 → 2 * u ≤ D' i) :
    pairNorm ℂ (.mk (Real.exp u) (Real.exp_pos _).le)
      (Complex.exp (-(∑' i, x i)), Complex.exp (-(∑' i, y i))) ≤
      Real.exp B * (1 + 2 * B * Real.exp (-u)) ∧
    Real.exp B * (1 + 2 * B * Real.exp (-u)) ≤ Real.exp (2 * B) := by
  have hB := (norm_nonneg _).trans (norm_tsum_le_of_weighted_sum hD hx)
  have hxB := re_neg_tsum_le_of_weighted_sum hD hx
  have hyB := re_neg_tsum_le_of_weighted_sum hD' hy
  have hsub : ‖-∑' i, x i - -∑' i, y i‖ ≤ Real.exp (-(2 * u)) * (B + B) := by
    rw [neg_sub_neg, norm_sub_rev]
    exact norm_tsum_sub_tsum_le_of_equiv x y e he hD hD' hx hy hl hr
  have hexp : Real.exp u * Real.exp (-(2 * u)) = Real.exp (-u) := by
    rw [← Real.exp_add]
    ring_nf
  constructor
  · rw [pairNorm_apply, NNReal.coe_mk, Complex.norm_exp, Complex.norm_exp]
    calc max (Real.exp (-∑' i, x i).re) (Real.exp (-∑' i, y i).re) +
          Real.exp u * ‖Complex.exp (-∑' i, x i) - Complex.exp (-∑' i, y i)‖
        ≤ Real.exp B + Real.exp u * (Real.exp B * (Real.exp (-(2 * u)) * (B + B))) := by
          gcongr
          · exact max_le (Real.exp_le_exp.2 hxB) (Real.exp_le_exp.2 hyB)
          · exact (Complex.norm_exp_sub_exp_le_of_re_le hxB hyB).trans (by gcongr)
      _ = Real.exp B * (1 + 2 * B * (Real.exp u * Real.exp (-(2 * u)))) := by ring
      _ = Real.exp B * (1 + 2 * B * Real.exp (-u)) := by rw [hexp]
  · calc Real.exp B * (1 + 2 * B * Real.exp (-u))
        ≤ Real.exp B * Real.exp B := by
          gcongr
          nlinarith [Real.add_one_le_exp B, mul_le_mul_of_nonneg_left hu hB]
      _ = Real.exp (2 * B) := by rw [← Real.exp_add, two_mul]

end CoreLean.WilsonLoop
