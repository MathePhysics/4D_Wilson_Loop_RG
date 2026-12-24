module

public import CoreLean.TacticBase
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # `prop:localised-action`(iii): the sum of the weights `ϑ_p`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "`e^{−κd_j(X)/20} ⩽ ϑ_{i−j}`,
`ϑ_p ≔ 𝟙_{p ⩽ N_t+2} + e^{κ/10}e^{−κL^{p−3}/40}`", and "`Σ_{p ⩾ 0}L^{4p}ϑ_p ⩽ (N_t + 3)L^{4N_t+8} + C(κ)`".

* `thetaW Nt κ L p`: the weight `ϑ_p`, with `L^{p−3} = L^p/L³`.
* `exp_neg_le_inv_pow5`: `e^{−y} ⩽ 120/y⁵` for `y > 0` (`e^y ⩾ y⁵/5!`).
* `superexp_sum_le`: `Σ_{p < K}L^{4p}e^{−cL^p/L³} ⩽ 240L^{15}/c⁵` for `L ⩾ 2`, `c > 0`: each term is at most
  `120L^{15}c^{−5}L^{−p}` and `Σ_p L^{−p} ⩽ 2`.
* `theta_sum_le`: `Σ_{p < K}L^{4p}ϑ_p ⩽ (N_t + 3)L^{4(N_t+2)} + e^{κ/10}·240L^{15}(40/κ)⁵`, the constant `C(κ)` of the
  core made explicit. -/

noncomputable section

namespace CoreLean
namespace RetainedUnit

/-- **The weight `ϑ_p`** of the proof of `prop:localised-action`(iii). -/
def thetaW (Nt : ℕ) (κ L : ℝ) (p : ℕ) : ℝ :=
  (if p ≤ Nt + 2 then 1 else 0) + Real.exp (κ / 10) * Real.exp (-(κ * (L ^ p / L ^ 3) / 40))

/-- `e^{−y} ⩽ 120/y⁵` for `y > 0`. -/
theorem exp_neg_le_inv_pow5 {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 120 / y ^ 5 := by
  have h5 : y ^ 5 / 120 ≤ Real.exp y := by
    have := Real.pow_div_factorial_le_exp y hy.le 5
    simpa [Nat.factorial] using this
  have hy5 : 0 < y ^ 5 := pow_pos hy 5
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hy5, one_mul]
  have := mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 120)
  calc y ^ 5 = 120 * (y ^ 5 / 120) := by ring
    _ ≤ 120 * Real.exp y := this

/-- **The super-exponential sum** (see the module documentation). -/
theorem superexp_sum_le {L c : ℝ} (hL : 2 ≤ L) (hc : 0 < c) (K : ℕ) :
    ∑ p ∈ Finset.range K, L ^ (4 * p) * Real.exp (-(c * (L ^ p / L ^ 3))) ≤ 240 * L ^ 15 / c ^ 5 := by
  have hL0 : 0 < L := by linarith only [hL]
  have hterm : ∀ p ∈ Finset.range K, L ^ (4 * p) * Real.exp (-(c * (L ^ p / L ^ 3))) ≤
      120 * L ^ 15 / c ^ 5 * (1 / L) ^ p := by
    intro p _
    have hLp : 0 < L ^ p := pow_pos hL0 p
    have hy : 0 < c * (L ^ p / L ^ 3) := mul_pos hc (div_pos hLp (pow_pos hL0 3))
    have he := exp_neg_le_inv_pow5 hy
    have e : L ^ (4 * p) * (120 / (c * (L ^ p / L ^ 3)) ^ 5) = 120 * L ^ 15 / c ^ 5 * (1 / L) ^ p := by
      rw [one_div_pow]
      have hL3 : (0 : ℝ) < L ^ 3 := pow_pos hL0 3
      field_simp
      rw [mul_comm 4 p, pow_mul]
    calc L ^ (4 * p) * Real.exp (-(c * (L ^ p / L ^ 3)))
        ≤ L ^ (4 * p) * (120 / (c * (L ^ p / L ^ 3)) ^ 5) :=
          mul_le_mul_of_nonneg_left he (pow_nonneg hL0.le _)
      _ = 120 * L ^ 15 / c ^ 5 * (1 / L) ^ p := e
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeo : ∑ p ∈ Finset.range K, (1 / L) ^ p ≤ 2 := by
    have hr0 : 0 ≤ 1 / L := by positivity
    have hr1 : 1 / L ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith only [hL]
    have hr : 1 / L < 1 := lt_of_le_of_lt hr1 (by norm_num)
    rw [geom_sum_eq hr.ne K]
    have hpow : 0 ≤ (1 / L) ^ K := pow_nonneg hr0 K
    rw [div_le_iff_of_neg (by linarith only [hr])]
    linarith only [hpow, hr1]
  have hC : 0 ≤ 120 * L ^ 15 / c ^ 5 := by positivity
  calc 120 * L ^ 15 / c ^ 5 * ∑ p ∈ Finset.range K, (1 / L) ^ p ≤ 120 * L ^ 15 / c ^ 5 * 2 :=
        mul_le_mul_of_nonneg_left hgeo hC
    _ = 240 * L ^ 15 / c ^ 5 := by ring

/-- **The sum of the weights `ϑ_p`** (see the module documentation). -/
theorem theta_sum_le {L κ : ℝ} (hL : 2 ≤ L) (hκ : 0 < κ) (Nt K : ℕ) :
    ∑ p ∈ Finset.range K, L ^ (4 * p) * thetaW Nt κ L p ≤
      (Nt + 3) * L ^ (4 * (Nt + 2)) + Real.exp (κ / 10) * (240 * L ^ 15 / (κ / 40) ^ 5) := by
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hL0 : 0 ≤ L := by linarith only [hL]
  unfold thetaW
  simp only [mul_add, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- the indicator part: at most `N_t + 3` terms, each at most `L^{4(N_t+2)}`
    have hterm : ∀ p ∈ Finset.range K, L ^ (4 * p) * (if p ≤ Nt + 2 then (1 : ℝ) else 0) ≤
        if p ≤ Nt + 2 then L ^ (4 * (Nt + 2)) else 0 := by
      intro p _
      split_ifs with h
      · rw [mul_one]; exact pow_le_pow_right₀ hL1 (by omega)
      · rw [mul_zero]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _)
    have hsub : (Finset.range K).filter (fun p => p ≤ Nt + 2) ⊆ Finset.range (Nt + 3) := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h' : ((((Finset.range K).filter (fun p => p ≤ Nt + 2)).card : ℕ) : ℝ) ≤ ((Nt + 3 : ℕ) : ℝ) :=
      Nat.cast_le.2 this
    push_cast at h'
    exact h'
  · -- the super-exponential part
    have e : ∀ p ∈ Finset.range K, L ^ (4 * p) * (Real.exp (κ / 10) * Real.exp (-(κ * (L ^ p / L ^ 3) / 40))) =
        Real.exp (κ / 10) * (L ^ (4 * p) * Real.exp (-((κ / 40) * (L ^ p / L ^ 3)))) := by
      intro p _
      rw [show κ * (L ^ p / L ^ 3) / 40 = (κ / 40) * (L ^ p / L ^ 3) by ring]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (superexp_sum_le hL (by positivity) K) (Real.exp_pos _).le

end RetainedUnit
end CoreLean
