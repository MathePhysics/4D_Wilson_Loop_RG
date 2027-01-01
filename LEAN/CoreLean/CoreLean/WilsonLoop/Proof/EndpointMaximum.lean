module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.UniformComparison
public import Mathlib.Analysis.Complex.Exponential

/-!
# Endpoint comparison with a maximum over surviving orders

## Main statements

* `EndpointComparison.exists_recent_max` selects a maximizing order from a nonempty finite
  set and bounds the cost of its coefficient after geometric weighting.
* `EndpointComparison.exists_of_max_le` incorporates a selected input in the kernel of
  `EndpointComparison`, preserving the data used by `uniform_comparison`.

## Implementation notes

In Supplement `eq:two-run-density-step` the maximum ranges over surviving orders, but the
weighted sum includes every earlier input, even before the retained interval. The two terms
can use the same kernel by adding a point mass at a maximizer. The intended choices are
`b = 1 / 2`, `A = exp η / 2`, `r = exp (-η / d)` and `Q = exp (-2κ) θ`. To bound both
fresh and operated errors by `v`, include the operation increment in `F`. If there is no
maximum term and the errors are nonnegative, one can take `k = n` when `b / r ≤ A`.

## References

Supplement `def:close-densities`, `prop:two-run-density-step`, `prop:two-run-density-operation`
and `lem:young-constants`.
-/

public section

noncomputable section

namespace EndpointComparison

open Finset

/-- The maximum term of Supplement `eq:two-run-density-step` costs at most `exp η / 2`
in the weighted row of `lem:young-constants`. The lag bound on the surviving orders is
assumed here (expected from Core `lem:collection-depth`). The values may have either sign. -/
theorem exists_recent_max {I : Finset ℕ} (hi : I.Nonempty) {n : ℕ}
    {η d : ℝ} (hη : 0 ≤ η) (hd : 0 < d)
    (hI : ∀ k ∈ I, k ≤ n ∧ ((n + 1 - k : ℕ) : ℝ) ≤ d) (v : ℕ → ℝ) :
    ∃ k ≤ n, (1 / 2 : ℝ) / Real.exp (-η / d) ^ (n + 1 - k) ≤ Real.exp η / 2 ∧
      k ∈ I ∧ ∀ i ∈ I, v i ≤ v k := by
  obtain ⟨k, hk, hmax⟩ := I.exists_max_image v hi
  obtain ⟨hkn, hkd⟩ := hI k hk
  refine ⟨k, hkn, ?_, hk, hmax⟩
  rw [← Real.exp_nat_mul, neg_div, mul_neg, Real.exp_neg, div_inv_eq_mul,
    div_mul_eq_mul_div, one_mul]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hd, mul_comm]
  exact mul_le_mul_of_nonneg_left hkd hη

/-- Construct the retained recursions of Supplement `lem:young-constants` from a selected
input of cost at most `A` in each active row. The individual bounds, geometric tail and
weighted row estimate are assumed here (expected from `def:close-densities` and
`lem:young-constants` with the nonnegative weights of `lem:two-run-recursion`).
The step inequality is assumed here (expected from `prop:two-run-density-step` and
`prop:two-run-density-operation`). It suffices to exhibit one such input per step. -/
theorem exists_of_max_le {J K : ℕ} {w D r b A : ℝ} (hw : 0 < w) (hD : 0 ≤ D)
    (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 ≤ b)
    (a : ℕ → ℕ) (v F : ℕ → ℕ → ℝ) (Q : ℕ → ℕ → ℕ → ℝ)
    (hinit : ∀ j ∈ Icc J K, ∀ i ≤ a j, v j i ≤ D)
    (htail : ∀ j ∈ Icc J K, D * r ^ (j - a j) ≤ w)
    (hq : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j, ∀ i ≤ n, 0 ≤ Q j n i)
    (hrow : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j,
      A + (∑ i ∈ range (n + 1), Q j n i / r ^ (n + 1 - i)) ≤ 3 / 4)
    (hstep : ∀ j ∈ Icc J K, ∀ n ∈ Ico (a j) j, ∃ k ≤ n,
      b / r ^ (n + 1 - k) ≤ A ∧
      v j (n + 1) ≤ b * v j k + (∑ i ∈ range (n + 1), Q j n i * v j i) + F j n) :
    ∃ Y : EndpointComparison J K w, Y.a = a ∧ Y.v = v ∧ Y.F = F ∧
      Y.r = r ∧ Y.D = D := by
  -- Choice makes the index a function of the two orders, independent of membership proofs.
  choose! k hk hcost hrec using hstep
  let R (j n i : ℕ) := Q j n i + if i = k j n then b else 0
  -- Test the same row against the inverse geometric weights and against the errors.
  have sum_R (j : ℕ) (hj : j ∈ Icc J K) (n : ℕ) (hn : n ∈ Ico (a j) j) (f : ℕ → ℝ) :
      ∑ i ∈ range (n + 1), R j n i * f i =
        b * f (k j n) + ∑ i ∈ range (n + 1), Q j n i * f i := by
    have hmem : k j n ∈ range (n + 1) := mem_range.mpr (Nat.lt_succ_of_le (hk j hj n hn))
    rw [add_comm (b * _)]
    simp only [R, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', ite_eq_left hmem]
  refine ⟨{
    a := a
    v := v
    R := R
    F := F
    r := r
    D := D
    w_pos := hw
    r_pos := hr
    r_le_one := hr'
    D_nonneg := hD
    init_le := hinit
    tail_le := htail
    R_nonneg := ?_
    row_sum_le := ?_
    retained_step_le := ?_
  }, rfl, rfl, rfl, rfl, rfl⟩
  · intro j hj n hn i hi
    exact add_nonneg (hq j hj n hn i hi) (ite_nonneg hb le_rfl)
  · intro j hj n hn
    have h := (add_le_add (hcost j hj n hn) le_rfl).trans (hrow j hj n hn)
    simpa only [div_eq_mul_inv, sum_R j hj n hn] using h
  · intro j hj n hn
    rw [sum_R j hj n hn]
    exact hrec j hj n hn

end EndpointComparison

end
