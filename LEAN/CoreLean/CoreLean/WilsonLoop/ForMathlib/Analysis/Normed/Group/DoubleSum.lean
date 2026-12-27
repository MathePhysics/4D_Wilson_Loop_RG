module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# A double sum of terms bounded by a product

If `‖k b b'‖ ≤ c x_b x_{b'}` on a finite set `B`, then
`‖Σ_{b, b' ∈ B} k b b'‖ ≤ c #B Σ_{b ∈ B} x_b²`, by the triangle inequality and the
Cauchy–Schwarz inequality `(Σ_b x_b)² ≤ #B Σ_b x_b²` (`sq_sum_le_card_mul_sum_sq`).  This is the
bound of a quadratic form `⟨A, 𝒬 A⟩` with bounded kernel by the squares of the field (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proofs of `lem:activity-term`, step D, and of
`lem:deviation-test-action`).

## Main statements

* `Finset.norm_sum_sum_le_card_mul_sum_sq`: the bound.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/Normed/Group/Basic.lean` (or next to
`sq_sum_le_card_mul_sum_sq` in `Mathlib/Algebra/Order/Chebyshev.lean`, which would then import
normed groups).
-/

@[expose] public section

namespace Finset

/-- **A double sum of terms bounded by a product**: if `‖k b b'‖ ≤ c x_b x_{b'}` for `b, b' ∈ B`
and `c ≥ 0`, then `‖Σ_{b, b' ∈ B} k b b'‖ ≤ c #B Σ_{b ∈ B} x_b²` (Cauchy–Schwarz). -/
theorem norm_sum_sum_le_card_mul_sum_sq {T E : Type*} [SeminormedAddCommGroup E] (B : Finset T)
    {k : T → T → E} {x : T → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ b ∈ B, ∀ b' ∈ B, ‖k b b'‖ ≤ c * x b * x b') :
    ‖∑ b ∈ B, ∑ b' ∈ B, k b b'‖ ≤ c * (#B * ∑ b ∈ B, x b ^ 2) :=
  calc ‖∑ b ∈ B, ∑ b' ∈ B, k b b'‖ ≤ ∑ b ∈ B, ∑ b' ∈ B, c * x b * x b' :=
        (norm_sum_le _ _).trans <| sum_le_sum fun b hb ↦ (norm_sum_le _ _).trans <|
          sum_le_sum fun b' hb' ↦ hk b hb b' hb'
    _ = c * (∑ b ∈ B, x b) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        simp_rw [mul_sum, mul_assoc]
    _ ≤ c * (#B * ∑ b ∈ B, x b ^ 2) := mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hc

end Finset
