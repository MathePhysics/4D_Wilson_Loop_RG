module

public import CoreLean.WilsonLoop.Proof.ScaleSums

/-!
# The sum over the scales with doubling — [WL] `lem:cross-total`, `eq:doubling-sum`

The bound `eq:cross-bound` of the groups of the cross species made at a step `j`, present at a
later step `k`, carries the factor `2^{k-j+1}`, and in units of the scale `j` the lengths of the
stopping step are multiplied by `L^m`, `m = K' - j`.  The proof of [WL] `lem:cross-total` sums
these bounds over the scales with the following consequence of `lem:scale-sums`
(`eq:doubling-sum`): for `c x ≥ 1` and a real number `L ≥ 3`,

`∑_{m ≥ 0} (2L)^m e^{-c x L^m} ≤ e^{-c x} (1 + 4 / (c x)) ≤ 5 e^{-c x}`  and
`(2L)^m e^{-c x L^m} ≤ e^{-c x / 2}`.

## Main statements

* `CoreLean.WilsonLoop.two_mul_pow_mul_exp_le`: `(2L)^m e^{-c x L^m} ≤
  e^{-c x / 2} L^m e^{-(c/2) x L^m}`, the comparison with the sum of `lem:scale-sums` at `c/2`.
* `CoreLean.WilsonLoop.tsum_two_mul_pow_mul_exp_le`, `tsum_two_mul_pow_mul_exp_le_five`,
  `two_mul_pow_mul_exp_le_exp_half`: [WL] `eq:doubling-sum`.
* `CoreLean.WilsonLoop.sum_two_pow_mul_scale_exp_le`: the sum over the steps `j ≤ K'` of
  the proof of [WL] `lem:cross-total`: for numbers `0 ≤ α_j ≤ ᾱ`,
  `∑_{j ≤ K'} 2^{K'-j+1} P L^{K'-j} α_j e^{-c x L^{K'-j}} ≤ 10 P ᾱ e^{-c x}`.

## Implementation notes

[WL] states `eq:doubling-sum` for the blocking factor `L` of the construction; the proof uses
`L^m - 1 ≥ 2m`, which holds for a real number `L ≥ 3`, and `lem:scale-sums`, which asks `L ≥ 2`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `lem:scale-sums`,
  `eq:cross-bound`, `eq:cross-total`, `lem:cross-total`, `eq:doubling-sum`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open Real

variable {x c L : ℝ}

/-- `2^m ≤ e^{c x (L^m - 1) / 2}` for `c x ≥ 1` and `L ≥ 3`: `L^m - 1 ≥ 2m` and `2 ≤ e` ([WL], the
proof of `eq:doubling-sum`). -/
theorem two_pow_le_exp_scale (hL : 3 ≤ L) (hcx : 1 ≤ c * x) (m : ℕ) :
    (2 : ℝ) ^ m ≤ exp (c * x * (L ^ m - 1) / 2) := by
  have hB : 1 + (m : ℝ) * (L - 1) ≤ L ^ m := by
    simpa using one_add_mul_le_pow (a := L - 1) (by linarith) m
  have hm : (m : ℝ) ≤ (L ^ m - 1) / 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ exp 1 ^ m := pow_le_pow_left₀ (by norm_num) h2 m
    _ = exp m := by rw [← exp_nat_mul, mul_one]
    _ ≤ exp (c * x * (L ^ m - 1) / 2) := by
      refine exp_le_exp.2 (hm.trans ?_)
      have h0 : 0 ≤ (L ^ m - 1) / 2 := (Nat.cast_nonneg m).trans hm
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left h0 hcx

/-- **The comparison of [WL] `eq:doubling-sum`**: for `c x ≥ 1` and `L ≥ 3`,
`(2L)^m e^{-c x L^m} ≤ e^{-c x / 2} L^m e^{-(c/2) x L^m}`. -/
theorem two_mul_pow_mul_exp_le (hL : 3 ≤ L) (hcx : 1 ≤ c * x) (m : ℕ) :
    (2 * L) ^ m * exp (-(c * (x * L ^ m))) ≤
      exp (-(c * x) / 2) * (L ^ m * exp (-(c / 2 * (x * L ^ m)))) := by
  have hLm : (0 : ℝ) ≤ L ^ m := pow_nonneg (by linarith) m
  have e : exp (-(c * x) / 2) * (L ^ m * exp (-(c / 2 * (x * L ^ m)))) =
      exp (c * x * (L ^ m - 1) / 2) * (L ^ m * exp (-(c * (x * L ^ m)))) := by
    rw [mul_left_comm, mul_left_comm (exp (c * x * (L ^ m - 1) / 2)), ← exp_add, ← exp_add]
    congr 2
    ring
  rw [e, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_pow_le_exp_scale hL hcx m)
    (mul_nonneg hLm (exp_pos _).le)

/-- The terms `(2L)^m e^{-c x L^m}` of [WL] `eq:doubling-sum` are summable. -/
theorem summable_two_mul_pow_mul_exp (hx : 0 < x) (hL : 3 ≤ L) (hcx : 1 ≤ c * x) :
    Summable fun m : ℕ ↦ (2 * L) ^ m * exp (-(c * (x * L ^ m))) := by
  have hc : 0 < c := (pos_iff_pos_of_mul_pos (zero_lt_one.trans_le hcx)).2 hx
  have hS := ((summable_scale_mul_exp hx (half_pos hc) (by linarith : (2 : ℝ) ≤ L)).mul_left
    x⁻¹).mul_left (exp (-(c * x) / 2))
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hS
  · have : (0 : ℝ) ≤ 2 * L := by linarith
    positivity
  · refine (two_mul_pow_mul_exp_le hL hcx m).trans (le_of_eq ?_)
    field_simp

/-- **[WL] `eq:doubling-sum`**, the first bound: for `c x ≥ 1` and `L ≥ 3`,
`∑_{m ≥ 0} (2L)^m e^{-c x L^m} ≤ e^{-c x} (1 + 4 / (c x))`. -/
theorem tsum_two_mul_pow_mul_exp_le (hx : 0 < x) (hL : 3 ≤ L) (hcx : 1 ≤ c * x) :
    ∑' m : ℕ, (2 * L) ^ m * exp (-(c * (x * L ^ m))) ≤ exp (-(c * x)) * (1 + 4 / (c * x)) := by
  have hc : 0 < c := (pos_iff_pos_of_mul_pos (zero_lt_one.trans_le hcx)).2 hx
  have hL2 : (2 : ℝ) ≤ L := by linarith
  have hsum := summable_scale_mul_exp hx (half_pos hc) hL2
  have hS := (hsum.mul_left x⁻¹).mul_left (exp (-(c * x) / 2))
  calc ∑' m : ℕ, (2 * L) ^ m * exp (-(c * (x * L ^ m)))
      ≤ ∑' m : ℕ, exp (-(c * x) / 2) * (x⁻¹ * (x * L ^ m * exp (-(c / 2 * (x * L ^ m))))) :=
        (summable_two_mul_pow_mul_exp hx hL hcx).tsum_le_tsum (fun m ↦
          (two_mul_pow_mul_exp_le hL hcx m).trans (le_of_eq (by field_simp))) hS
    _ = exp (-(c * x) / 2) * (x⁻¹ * ∑' m : ℕ, x * L ^ m * exp (-(c / 2 * (x * L ^ m)))) := by
        rw [tsum_mul_left, tsum_mul_left]
    _ ≤ exp (-(c * x) / 2) *
          (x⁻¹ * (x * exp (-(c / 2 * x)) * (1 + 2 / (c / 2 * x)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (tsum_scale_mul_exp_le hx (half_pos hc) hL2) (inv_nonneg.2 hx.le)) (exp_pos _).le
    _ = exp (-(c * x)) * (1 + 4 / (c * x)) := by
        have e : exp (-(c * x)) = exp (-(c * x) / 2) * exp (-(c / 2 * x)) := by
          rw [← exp_add]
          congr 1
          ring
        rw [e]
        field_simp
        ring

/-- **[WL] `eq:doubling-sum`**: for `c x ≥ 1` and `L ≥ 3`,
`∑_{m ≥ 0} (2L)^m e^{-c x L^m} ≤ 5 e^{-c x}`. -/
theorem tsum_two_mul_pow_mul_exp_le_five (hx : 0 < x) (hL : 3 ≤ L) (hcx : 1 ≤ c * x) :
    ∑' m : ℕ, (2 * L) ^ m * exp (-(c * (x * L ^ m))) ≤ 5 * exp (-(c * x)) := by
  refine (tsum_two_mul_pow_mul_exp_le hx hL hcx).trans ?_
  have h4 : 4 / (c * x) ≤ 4 := div_le_self (by norm_num) hcx
  nlinarith [exp_pos (-(c * x))]

/-- **[WL] `eq:doubling-sum`**, the second bound: for `c x ≥ 1` and `L ≥ 3`,
`(2L)^m e^{-c x L^m} ≤ e^{-c x / 2}`, from `t e^{-(c/2) t} ≤ 2 / (e c)` at `t = x L^m`. -/
theorem two_mul_pow_mul_exp_le_exp_half (hx : 0 < x) (hL : 3 ≤ L) (hcx : 1 ≤ c * x) (m : ℕ) :
    (2 * L) ^ m * exp (-(c * (x * L ^ m))) ≤ exp (-(c * x) / 2) := by
  refine (two_mul_pow_mul_exp_le hL hcx m).trans
    (mul_le_of_le_one_right (exp_pos _).le ?_)
  have hLm : (0 : ℝ) < L ^ m := pow_pos (by linarith) m
  have hc : 0 < c := (pos_iff_pos_of_mul_pos (zero_lt_one.trans_le hcx)).2 hx
  set u : ℝ := c / 2 * (x * L ^ m) with hu
  have hu1 : u * exp (-u) ≤ exp (-1) := by
    have h := add_one_le_exp (u - 1)
    have e : exp (-1) = exp (u - 1) * exp (-u) := by
      rw [← exp_add]
      congr 1
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have he : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)])
  have e2 : L ^ m * exp (-u) = 2 / (c * x) * (u * exp (-u)) := by
    rw [hu]
    field_simp
  have h2 : 2 / (c * x) ≤ 2 := div_le_self (by norm_num) hcx
  have h0 : 0 ≤ u * exp (-u) :=
    mul_nonneg (by rw [hu]; positivity) (exp_pos _).le
  rw [e2]
  calc 2 / (c * x) * (u * exp (-u)) ≤ 2 * (u * exp (-u)) :=
        mul_le_mul_of_nonneg_right h2 h0
    _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (hu1.trans he) (by norm_num)
    _ = 1 := by norm_num

/-- **The sum over the steps of [WL] `lem:cross-total`.**  Let `c x ≥ 1`, `L ≥ 3`, `P ≥ 0`,
`ᾱ ≥ 0` and `0 ≤ α_j ≤ ᾱ` at the steps `j ≤ K'` of a finite set `s`.  Then

`∑_{j ∈ s} 2^{K'-j+1} P L^{K'-j} α_j e^{-c x L^{K'-j}} ≤ 10 P ᾱ e^{-c x}`.

In [WL], `2^{K'-j+1} A^×_j` bounds the groups of the cross species made at the step `j`
(`eq:cross-bound`), each of the two terms of `A^×_j` is `P_j(𝒞) α_j e^{-c d_j}` with
`P_j(𝒞) = L^{K'-j} P_{K'}(𝒞)`, `d_j = L^{K'-j} d_×` and `α_j = C_cr 𝔞_j ≤ C_cr 𝔞̄`, `c = ν_×/M`,
or `α_j = 𝟏_𝐑(j) C^𝐑_cr 𝔢̄(g_j) ≤ C^𝐑_cr S^𝐑(ḡ)`, `c = ν/(2 u_⋆ M)`, and the right side is the
corresponding term of `A^×(𝒞)` (`eq:cross-total`). -/
theorem sum_two_pow_mul_scale_exp_le (hx : 0 < x) (hL : 3 ≤ L) (hcx : 1 ≤ c * x) {P abar : ℝ}
    (hP : 0 ≤ P) (habar : 0 ≤ abar) {K : ℕ} {s : Finset ℕ} (hs : ∀ j ∈ s, j ≤ K) {α : ℕ → ℝ}
    (hα : ∀ j ∈ s, α j ≤ abar) :
    ∑ j ∈ s, 2 ^ (K - j + 1) * (P * L ^ (K - j) * (α j * exp (-(c * (x * L ^ (K - j)))))) ≤
      10 * (P * (abar * exp (-(c * x)))) := by
  have hL0 : (0 : ℝ) ≤ 2 * L := by linarith
  have hf0 : ∀ m : ℕ, 0 ≤ (2 * L) ^ m * exp (-(c * (x * L ^ m))) := fun m ↦ by positivity
  calc ∑ j ∈ s, 2 ^ (K - j + 1) * (P * L ^ (K - j) * (α j * exp (-(c * (x * L ^ (K - j))))))
      ≤ ∑ j ∈ s, 2 * P * abar * ((2 * L) ^ (K - j) * exp (-(c * (x * L ^ (K - j))))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have e : (2 : ℝ) ^ (K - j + 1) * (P * L ^ (K - j) *
            (α j * exp (-(c * (x * L ^ (K - j)))))) =
            2 * P * α j * ((2 * L) ^ (K - j) * exp (-(c * (x * L ^ (K - j))))) := by
          rw [mul_pow, pow_succ]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hα j hj) (by positivity)) (hf0 _)
    _ ≤ ∑ j ∈ Finset.range (K + 1),
          2 * P * abar * ((2 * L) ^ (K - j) * exp (-(c * (x * L ^ (K - j))))) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hs j hj)))
          fun j _ _ ↦ mul_nonneg (by positivity) (hf0 _)
    _ = 2 * P * abar * ∑ m ∈ Finset.range (K + 1), (2 * L) ^ m * exp (-(c * (x * L ^ m))) := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_range_reflect
          (fun m ↦ (2 * L) ^ m * exp (-(c * (x * L ^ m)))) (K + 1)
    _ ≤ 2 * P * abar * (5 * exp (-(c * x))) :=
        mul_le_mul_of_nonneg_left
          (((summable_two_mul_pow_mul_exp hx hL hcx).sum_le_tsum _ fun m _ ↦ hf0 m).trans
            (tsum_two_mul_pow_mul_exp_le_five hx hL hcx)) (by positivity)
    _ = 10 * (P * (abar * exp (-(c * x)))) := by ring

end WilsonLoop

end CoreLean
