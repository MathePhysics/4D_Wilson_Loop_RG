/-
`thm:landau-operators`(iii), the pointwise and the Hölder bounds, the abstract steps of the proof:

* `resolvent_identity` (Step 4): `G_♯ = G + GV_♯G_♯` for `ΔG = I` and `(Δ - V_♯)G_♯ = I`, `G` a left inverse of `Δ`;
* `series_correction` (Step 4): for `‖GV_♯‖ ≤ ½` in a norm, `‖Σ_{n≥1}(GV_♯)ⁿA₀‖ ≤ 2‖GV_♯A₀‖`, so that
  `‖G_♯∇^*J - A₀‖ ≤ 2‖GV_♯A₀‖`;
* `C3_bound` (Step 3): `𝒩_ϖ(A₀) ≤ C₃‖ϖJ‖_{∞,(-2)}`, `C₃ = B_g(1 + 2B_g)² + B_h(½)B'_h(½)`, from
  `‖ϖA₀‖ ≤ B_g‖ϖJ‖`, `‖ϖλ_{A₀}‖ ≤ (B_g + B_g²)‖ϖA₀‖`, `‖ϖ∇λ_{A₀}‖ ≤ B_h(½)‖A₀‖_{½} + B_g²‖ϖA₀‖`, and
  `‖A₀‖_{½} ≤ B'_h(½)‖ϖJ‖`.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace LandauBounds

/-- **The resolvent identity** `G_♯ = G + GV_♯G_♯`. -/
theorem resolvent_identity {R : Type*} [Ring R] (Δ V G Gs : R) (hG : G * Δ = 1) (hGs : (Δ - V) * Gs = 1) :
    Gs = G + G * V * Gs := by
  have : G * ((Δ - V) * Gs) = G := by rw [hGs, mul_one]
  have e : G * ((Δ - V) * Gs) = Gs - G * V * Gs := by
    rw [← mul_assoc, mul_sub, hG, sub_mul, one_mul]
  rw [e] at this
  calc Gs = (Gs - G * V * Gs) + G * V * Gs := by abel
    _ = G + G * V * Gs := by rw [this]

/-- **The correction by the series**: `‖Σ_{n≥1}Kⁿx‖ ≤ 2‖Kx‖` for `‖K‖ ≤ ½`. -/
theorem series_correction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (K : V →L[ℂ] V)
    (hK : ‖K‖ ≤ 1 / 2) (x : V) : ‖∑' n : ℕ, (K ^ (n + 1)) x‖ ≤ 2 * ‖K x‖ := by
  have hb : ∀ n : ℕ, ‖(K ^ (n + 1)) x‖ ≤ (1 / 2) ^ n * ‖K x‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      calc ‖K ((K ^ (n + 1)) x)‖ ≤ ‖K‖ * ‖(K ^ (n + 1)) x‖ := K.le_opNorm _
        _ ≤ (1 / 2) * ((1 / 2) ^ n * ‖K x‖) := mul_le_mul hK ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2) ^ (n + 1) * ‖K x‖ := by ring
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖K x‖ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hs' : Summable fun n : ℕ => (K ^ (n + 1)) x := Summable.of_norm_bounded hs hb
  calc ‖∑' n : ℕ, (K ^ (n + 1)) x‖ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ‖K x‖ := tsum_of_norm_bounded hs.hasSum hb
    _ = 2 * ‖K x‖ := by rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- **The constant `C₃` of Step 3.** -/
theorem C3_bound {Bg Bh Bph nJ nA nl ndl nh : ℝ} (hBg : 0 ≤ Bg) (hBh : 0 ≤ Bh) (hBph : 0 ≤ Bph) (hnJ : 0 ≤ nJ)
    (hA : nA ≤ Bg * nJ) (hl : nl ≤ (Bg + Bg ^ 2) * nA) (hdl : ndl ≤ Bh * nh + Bg ^ 2 * nA) (hh : nh ≤ Bph * nJ)
    (hnA : 0 ≤ nA) :
    max nA (max nl ndl) ≤ (Bg * (1 + 2 * Bg) ^ 2 + Bh * Bph) * nJ := by
  have hX : 0 ≤ Bh * Bph * nJ := by positivity
  have hY : 0 ≤ Bg * nJ := by positivity
  have e1 : nA ≤ (Bg * (1 + 2 * Bg) ^ 2 + Bh * Bph) * nJ := by nlinarith [mul_nonneg hBg hBg, mul_nonneg hY hBg]
  have e2 : nl ≤ (Bg * (1 + 2 * Bg) ^ 2 + Bh * Bph) * nJ := by
    have : (Bg + Bg ^ 2) * nA ≤ (Bg + Bg ^ 2) * (Bg * nJ) := mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hBg hBg) hY, mul_nonneg (mul_nonneg hBg (mul_nonneg hBg hBg)) hnJ]
  have e3 : ndl ≤ (Bg * (1 + 2 * Bg) ^ 2 + Bh * Bph) * nJ := by
    have t1 : Bh * nh ≤ Bh * (Bph * nJ) := mul_le_mul_of_nonneg_left hh hBh
    have t2 : Bg ^ 2 * nA ≤ Bg ^ 2 * (Bg * nJ) := mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hBg hBg) hY, mul_nonneg hBg hY]
  exact max_le e1 (max_le e2 e3)

end LandauBounds
end CoreLean

end
