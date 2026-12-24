module

public import CoreLean.RemVgQuadratic
public import CoreLean.RemBound

@[expose] public section

/-! # The bound of `𝒬(Y; A)` in the form of `eq:remainder-local-bounds`

`lem:remainder-local`(iii): with the terms of the cubes bounded by `F_k ≤ C'M⁴e^{-(κ₁ − 1)(#(Y) − 4⁴)}`, those of the
blocks by `F'_y ≤ C₀`, at most `16#(Y)` cubes with `Y_c(□) ⊆ Y` and at most `C_BM⁴#(Y)` blocks with `Y_y = Y`, the
latter only for `#(Y) ≤ 2⁴`, the bound `VgBound` of `Vg_quadratic` at the radius `R = r_*/g`, `r_* = ce^{-128κ₁}`, is
at most `243c^{-3}(16C'e^{256} + C_BC₀e^{32})e^{640κ₁}M⁴g a e^{-(κ₁ − 2)#(Y)}` (`VgBound_le`, from `Q_bound`).
* `VgBound_le`. -/

open Metric Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {α κ π : Type*} [DecidableEq α]

/-- **The bound of `𝒬(Y; A)`** of `eq:remainder-local-bounds`. -/
theorem VgBound_le {κ₁ c g M C' C₀ CB : ℝ} (hκ : 2 ≤ κ₁) (hc : 0 < c) (hg : 0 < g) (hM : 1 ≤ M)
    (hC' : 0 ≤ C') (hC₀ : 0 ≤ C₀) (hCB : 0 ≤ CB) (K : Finset κ) (Yc : κ → Finset α) (Ft : κ → ℝ)
    (Py : Finset π) (Yy : π → Finset α) (FG : π → ℝ) (Y : Finset α)
    (hFt : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), Ft k ≤ C' * M ^ 4 * Real.exp (-(κ₁ - 1) * ((Y.card : ℝ) - 256)))
    (hFG : ∀ y ∈ Py.filter (fun y => Yy y = Y), FG y ≤ C₀)
    (hnC : (K.filter (fun k => Yc k ⊆ Y)).card ≤ 16 * Y.card)
    (hnB : ((Py.filter (fun y => Yy y = Y)).card : ℝ) ≤ CB * M ^ 4 * Y.card)
    (hB16 : 0 < (Py.filter (fun y => Yy y = Y)).card → Y.card ≤ 16) {a : ℝ} (ha : 0 ≤ a) :
    VgBound (g : ℂ) K Yc Ft Py Yy FG Y a (c * Real.exp (-(128 * κ₁)) / g) ≤
      243 * c⁻¹ ^ 3 * (16 * C' * Real.exp 256 + CB * C₀ * Real.exp 32) * Real.exp (640 * κ₁) * M ^ 4 * (g * a) *
        Real.exp (-(κ₁ - 2) * Y.card) := by
  have hR : 0 < c * Real.exp (-(128 * κ₁)) / g := div_pos (mul_pos hc (Real.exp_pos _)) hg
  have hR3 : 0 < (c * Real.exp (-(128 * κ₁)) / g) ^ 3 := pow_pos hR 3
  have hng : ‖((g : ℂ) ^ 2)⁻¹‖ = g⁻¹ ^ 2 := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hg.le, inv_pow]
  have hQ := Q_bound hκ hc hg hM hC' hC₀ hCB Y.card (K.filter (fun k => Yc k ⊆ Y)).card
    (Py.filter (fun y => Yy y = Y)).card hnC hnB hB16 ha
  refine le_trans ?_ hQ
  unfold VgBound
  rw [hng]
  have hg2 : 0 ≤ g⁻¹ ^ 2 := by positivity
  refine add_le_add ?_ ?_
  · -- the cubes: each term at most the one of `C'M⁴e^{-(κ₁ - 1)(#(Y) - 256)}`
    refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
    refine mul_le_mul_of_nonneg_left ?_ hg2
    refine div_le_div_of_nonneg_right ?_ hR3.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFt k hk) (by norm_num)) ha
  · -- the blocks: each term at most the one of `C₀`
    refine (Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
    refine mul_le_mul_of_nonneg_left ?_ hg2
    refine div_le_div_of_nonneg_right ?_ hR3.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hFG y hy) (by norm_num)) ha

end RemainderLocal
end CoreLean
