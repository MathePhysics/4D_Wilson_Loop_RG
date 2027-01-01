module

public import Mathlib.Analysis.SpecialFunctions.Exp
import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.GeometricRecursion

/-!
# An exponential weight for the recursion of the densities

In the proof of Supplement `lem:young-constants` the recursion `eq:two-run-density-step` is solved
with the weight `exp (-η * (i - a) / d_K)`, where `d_K` bounds the number of orders a term can
wait before its collection. The rate `η` has to be chosen before the order, and before `d_K`,
which grows with the last common order `K`.

## Main statements

* `exists_exp_weighted_row_le`: one rate `η > 0` serves all `d ≥ 1`, all orders and all rows with
  a bounded recent part and a geometric tail.

## References

Supplement `lem:young-constants`, `eq:two-run-density-step`, `lem:two-run-recursion`.
-/

public section

open Filter Finset Topology

namespace CoreLean.WilsonLoop

/-- The choice of the rate in `exists_exp_weighted_row_le`: at `η = 0` the bound of the row is
strictly below `3 / 4`, so it stays so for some `η > 0`. -/
private theorem exists_exp_row_bound_lt {m : ℕ} {ρ c : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hc : 0 ≤ c) (hs : c * (2 * (m + 1 : ℝ) + 4 * (1 - ρ)⁻¹) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ρ ^ 2 < Real.exp (-η) ∧
      Real.exp η / 2 + c * ((m + 1 : ℝ) / Real.exp (-η) ^ (m + 1) +
        2 / (Real.exp (-η) - ρ ^ 2)) < 3 / 4 := by
  have hsq : ρ ^ 2 < ρ := pow_lt_self_of_lt_one₀ hρ hρ' one_lt_two
  have hgap : 1 - ρ ^ 2 ≠ 0 := by linarith only [hsq, hρ']
  have hzero : c * ((m + 1 : ℝ) + 2 / (1 - ρ ^ 2)) < 1 / 4 := by
    obtain rfl | hc := hc.eq_or_lt
    · norm_num
    have htail : 2 / (1 - ρ ^ 2) < 2 * (1 - ρ)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left two_pos (sub_pos.mpr hρ') (by linarith only [hsq])
    linarith only [hs, mul_lt_mul_of_pos_left htail hc]
  have hexp : ContinuousAt (fun η : ℝ ↦ Real.exp (-η)) 0 := by fun_prop
  have hcont : ContinuousAt (fun η : ℝ ↦ Real.exp η / 2 +
      c * ((m + 1 : ℝ) / Real.exp (-η) ^ (m + 1) + 2 / (Real.exp (-η) - ρ ^ 2))) 0 := by
    fun_prop (disch := simp [hgap])
  have hlt := hcont.eventually_lt_const (u := 3 / 4) (by
    simp only [neg_zero, Real.exp_zero, one_pow, div_one]
    linarith only [hzero])
  have hlt' := hexp.eventually_const_lt (u := ρ ^ 2) (by
    simpa using hsq.trans hρ')
  obtain ⟨η, ⟨h₁, h₂⟩, hη⟩ := (((hlt'.and hlt).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨η, hη, h₁, h₂⟩

/-- **A rate for the recursion of the densities**, in the proof of Supplement
`lem:young-constants`:
`e^η / 2 + c ∑_{j ≤ n} θ_j e^{η (n + 1 - j) / d} ≤ 3 / 4`, for one `η > 0` which depends only on
`m`, `ρ` and `c`, and so neither on the order `n` nor on `d ≥ 1` (`d_K` in the source).

The rows `θ` are arbitrary: the last `m + 1` entries are at most one and the older entries at most
`2 (ρ²)^(n - j)`, as for the weights `θ_{n,j}` of Supplement `lem:two-run-recursion` with
`ρ = L^(-β_d / 2)` and `m = N_t`. With `c = e^{-2κ}` the hypothesis `hs` is the condition
`e^{-2κ} S' ≤ 1 / 2` of that lemma. The weight `e^{η (n + 1 - j) / d}` is written as the inverse of
the power of `e^{-η / d}`, as in `Finset.sum_div_pow_le_of_geometric_tail`. -/
theorem exists_exp_weighted_row_le {m : ℕ} {ρ c : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 ≤ c)
    (hs : c * (2 * (m + 1 : ℝ) + 4 * (1 - ρ)⁻¹) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 1 ≤ d → ∀ (n : ℕ) (θ : ℕ → ℝ),
      (∀ j ≤ n, n < j + m + 1 → θ j ≤ 1) →
      (∀ j, j + m + 1 ≤ n → θ j ≤ 2 * (ρ ^ 2) ^ (n - j)) →
      Real.exp η / 2 +
        (∑ j ∈ range (n + 1), c * θ j / Real.exp (-η / d) ^ (n + 1 - j)) ≤ 3 / 4 := by
  obtain ⟨η, hη, hgap, hlt⟩ := exists_exp_row_bound_lt hρ hρ' hc hs
  refine ⟨η, hη, fun d hd n θ hnear hfar ↦ le_trans ?_ hlt.le⟩
  have hd₀ : 0 < d := one_pos.trans_le hd
  have hr : Real.exp (-η) ≤ Real.exp (-η / d) := by
    rw [Real.exp_le_exp, neg_div]
    exact neg_le_neg (div_le_self hη.le hd)
  have hr₁ : Real.exp (-η / d) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) hd₀.le)
  have hgap' : 0 < Real.exp (-η) - ρ ^ 2 := sub_pos.mpr hgap
  simp only [mul_div_assoc, ← mul_sum]
  gcongr
  refine (sum_div_pow_le_of_geometric_tail (sq_nonneg ρ) (hgap.trans_le hr) hr₁
    hnear hfar).trans ?_
  gcongr

end CoreLean.WilsonLoop
