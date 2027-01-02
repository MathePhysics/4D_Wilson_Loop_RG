module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Norm bounds for series with exponential weights

A bound on the sum of `‖x i‖ * Real.exp (D i)` for nonnegative costs controls the norm of the
sum (`norm_tsum_le_of_weighted_sum`). In a complete normed group it also gives summability
and a factor `exp (-R)` on any tail whose nonzero terms cost at least `R`
(`summable_and_norm_tsum_compl_le_of_weighted_sum`).

When two families agree along a bijection of subsets, only their tails contribute to the
difference (`norm_tsum_sub_tsum_le_of_equiv`), as in the proof of [WL] `eq:vacuum-factor-pair`.

Mathlib candidates, next to `Mathlib/Analysis/Normed/Group/InfiniteSum.lean`.
-/

@[expose] public section

variable {α β E : Type*}

/-- For nonnegative costs, a bound on the sum of the exponentially weighted norms bounds
the norm of the sum. Used for each series in [WL] `eq:vacuum-factor-pair`. -/
theorem norm_tsum_le_of_weighted_sum [SeminormedAddCommGroup E] {x : α → E}
    {D : α → ℝ} (hD : 0 ≤ D) {B : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z) :
    ‖∑' i, x i‖ ≤ B := by
  obtain ⟨z, hz, hs⟩ := hx
  exact (tsum_of_norm_bounded hs fun i ↦
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hD i))).trans hz

variable [NormedAddCommGroup E] [CompleteSpace E]

/-- If the exponentially weighted norms have sum at most `B` and costs are nonnegative, then the
series converges. Its sum off `A` has norm at most `e^{-R} B` whenever every nonzero term off `A`
has cost at least `R`. Used in [WL] `eq:vacuum-factor-pair`. -/
theorem summable_and_norm_tsum_compl_le_of_weighted_sum
    (x : α → E) (A : Set α) {D : α → ℝ} (hD : 0 ≤ D) {B R : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hR : ∀ i ∉ A, x i ≠ 0 → R ≤ D i) :
    Summable x ∧ ‖∑' i : ↥Aᶜ, x i‖ ≤ Real.exp (-R) * B := by
  obtain ⟨z, hz, hs⟩ := hx
  refine ⟨hs.summable.of_norm_bounded fun i ↦
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (hD i)), ?_⟩
  have h (i : ↥Aᶜ) : ‖x i‖ ≤ Real.exp (-R) * (‖x i‖ * Real.exp (D i)) := by
    by_cases h0 : x i = 0
    · simp [h0]
    rw [mul_left_comm, ← Real.exp_add, ← sub_eq_neg_add]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sub_nonneg.mpr (hR i i.2 h0)))
  refine (tsum_of_norm_bounded ((hs.summable.subtype _).hasSum.mul_left _) h).trans ?_
  exact mul_le_mul_of_nonneg_left ((hs.summable.tsum_subtype_le _ _ fun i ↦
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hs.tsum_eq.trans_le hz))
    (Real.exp_pos _).le

/-- Two series agreeing along a bijection of subsets differ by at most the two exponential
tails if the unmatched nonzero terms have cost at least `R`.
Used in [WL] `eq:vacuum-factor-pair`. -/
theorem norm_tsum_sub_tsum_le_of_equiv
    (x : α → E) (y : β → E) {A : Set α} {A' : Set β} (e : A ≃ A')
    (he : ∀ i : A, x i = y (e i)) {D : α → ℝ} {D' : β → ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    {B B' R : ℝ}
    (hx : ∃ z ≤ B, HasSum (fun i ↦ ‖x i‖ * Real.exp (D i)) z)
    (hy : ∃ z ≤ B', HasSum (fun i ↦ ‖y i‖ * Real.exp (D' i)) z)
    (hl : ∀ i ∉ A, x i ≠ 0 → R ≤ D i) (hr : ∀ i ∉ A', y i ≠ 0 → R ≤ D' i) :
    ‖∑' i, x i - ∑' i, y i‖ ≤ Real.exp (-R) * (B + B') := by
  obtain ⟨sx, tx⟩ := summable_and_norm_tsum_compl_le_of_weighted_sum x A hD hx hl
  obtain ⟨sy, ty⟩ := summable_and_norm_tsum_compl_le_of_weighted_sum y A' hD' hy hr
  rw [← sx.tsum_subtype_add_tsum_subtype_compl A, ← sy.tsum_subtype_add_tsum_subtype_compl A',
    tsum_congr he, e.tsum_eq fun j : A' ↦ y j, add_sub_add_left_eq_sub, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add tx ty)
