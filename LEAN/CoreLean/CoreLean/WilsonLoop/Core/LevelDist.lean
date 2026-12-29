module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.KernelSymbol
public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The distance of a fine site from the points of a level, in the units of the level

A kernel from the fields of `T^{(j)}` to those of the fine lattice decays in the distance
`|x - L^j y|_∞ / L^j`, the distance in the units in which the spacing of `T^{(j)}` is `1`.

## Main definitions

* `Scales.levelDist`: the distance of a fine site from a point of `T^{(j)}` in these units.

## Main statements

* `Blocks.dinf_eq_norm_valMinAbs`: the `ℓ^∞`-distance of the torus as the norm of the coordinates of
  the difference.
* `Scales.sum_one_add_levelDist_mul_exp_le`: `Σ_c (1 + t_c)e^{-δt_c} ≤ C(δ)` over the bonds `c` of
  `T^{(j)}`, `t_c` the distance of `x` from `c`, uniformly in the torus, the level and `x`.

## References

* Core `def:lattices`, `lem:summation`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace Blocks

/-- **The `ℓ^∞`-distance of the torus is the norm of the coordinates** of the difference in
`(-n/2, n/2]`. -/
theorem dinf_eq_norm_valMinAbs {n : ℕ} [NeZero n] (x y : Pt n) :
    (dinf x y : ℝ) = ‖fun i ↦ (x i - y i).valMinAbs‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i ↦ ?_)
  · obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ univ_nonempty fun i ↦ cd (x i - y i)
    rw [dinf, hi, cd, Nat.cast_natAbs, Int.cast_abs, ← Int.norm_eq_abs]
    exact norm_le_pi_norm (fun i ↦ (x i - y i).valMinAbs) i
  · rw [Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast cd_le_dinf x y i

end Blocks

namespace WilsonLoop

open Blocks

/-- **The sums of `(1 + t)e^{-δt}`**, `t` the distance to a point, are bounded uniformly in the
torus by the moments of the exponential on `ℤ⁴` (`expMoment`). -/
theorem sum_one_add_dinf_mul_exp_le {n : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ) (x : Site n) :
    ∑ y : Site n, (1 + (dinf x y : ℝ)) * Real.exp (-δ * dinf x y) ≤
      expMoment 4 0 δ + expMoment 4 1 δ := by
  have hK : IsExpDecay 1 δ fun z : Fin 4 → ZMod n ↦
      Real.exp (-δ * ‖fun i ↦ (z i).valMinAbs‖) := fun z ↦ by
    rw [Real.abs_exp, one_mul]
  have h0 := sum_abs_mul_norm_pow_le_expMoment hδ hK 0
  have h1 := sum_abs_mul_norm_pow_le_expMoment hδ hK 1
  rw [one_mul] at h0 h1
  refine le_trans (le_of_eq ?_) (add_le_add h0 h1)
  rw [← sum_add_distrib, ← (Equiv.subLeft x).sum_comp]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [dinf_eq_norm_valMinAbs, Real.abs_exp, pow_zero, pow_one]
  have hy : (fun i ↦ (x i - Equiv.subLeft x y i).valMinAbs) = fun i ↦ (y i).valMinAbs :=
    funext fun i ↦ by rw [Equiv.subLeft_apply, Pi.sub_apply, sub_sub_cancel]
  rw [hy]
  ring

namespace Scales

variable (S : Scales) {j : ℕ}

/-- **The distance of a fine site from a point of `T^{(j)}` in the units of the level** (Core
`def:lattices`): `|x - L^j y|_∞ / L^j`. -/
def levelDist (j : ℕ) (hj : j ≤ S.mT + S.k) (x : Site S.size) (y : Site (S.cellNum j)) : ℝ :=
  dinf x (S.levelEmbedding j hj y) / (S.L : ℝ) ^ j

theorem levelDist_nonneg (hj : j ≤ S.mT + S.k) (x : Site S.size) (y : Site (S.cellNum j)) :
    0 ≤ S.levelDist j hj x y := by
  unfold levelDist
  positivity

/-- **The sums over the bonds of `T^{(j)}` of a kernel with exponential decay in the units of the
level**, with the weight `1 + |x - y|`, are bounded by a constant which depends on the rate only
(Core `lem:summation`): the site `x` is within `L^j` of the centre of its cell, and the distances of
the centres are `L^j` times those of `T^{(j)}`. -/
theorem sum_one_add_levelDist_mul_exp_le (hj : j ≤ S.mT + S.k) {δ : ℝ} (hδ : 0 < δ)
    (x : Site S.size) :
    ∑ c : Fin 4 × Site (S.cellNum j),
        (1 + S.levelDist j hj x c.2) * Real.exp (-δ * S.levelDist j hj x c.2) ≤
      8 * Real.exp δ * (expMoment 4 0 δ + expMoment 4 1 δ) := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 S.L_pos) j
  -- the site `x` is within `L^j` of the centre `L^j u` of its cell
  obtain ⟨u, hu⟩ : ∃ u : Site (S.cellNum j), dinf x (S.levelEmbedding j hj u) ≤ S.L ^ j := by
    refine ⟨(S.grid j hj).cubeOf x, ((S.grid j hj).dinf_centre_le (r := 0) fun μ ↦ ?_).trans ?_⟩
    · simp [cd_zero]
    · rw [grid_side]
      omega
  have hu' : (dinf x (S.levelEmbedding j hj u) : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hu
  have hc (c : Site (S.cellNum j)) :
      |S.levelDist j hj x c - dinf u c| ≤ 1 := by
    have hcc : (dinf (S.levelEmbedding j hj u) (S.levelEmbedding j hj c) : ℝ) =
        (S.L : ℝ) ^ j * dinf u c := by
      exact_mod_cast (S.grid j hj).dinf_centre_centre u c
    have h1 := dinf_triangle x (S.levelEmbedding j hj u) (S.levelEmbedding j hj c)
    have h2 := dinf_triangle (S.levelEmbedding j hj u) x (S.levelEmbedding j hj c)
    rw [dinf_comm (S.levelEmbedding j hj u) x] at h2
    rify at h1 h2
    rw [levelDist, abs_le, le_sub_iff_add_le, le_div_iff₀ hL, sub_le_iff_le_add, div_le_iff₀ hL]
    constructor <;> nlinarith
  calc _ ≤ ∑ c : Fin 4 × Site (S.cellNum j), 2 * Real.exp δ *
        ((1 + (dinf u c.2 : ℝ)) * Real.exp (-δ * dinf u c.2)) := sum_le_sum fun c _ ↦ by
        have h := abs_le.1 (hc c.2)
        set t := S.levelDist j hj x c.2
        have hd : (0 : ℝ) ≤ dinf u c.2 := Nat.cast_nonneg _
        have he : Real.exp (-δ * t) ≤ Real.exp δ * Real.exp (-δ * dinf u c.2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        calc (1 + t) * Real.exp (-δ * t) ≤ (2 * (1 + (dinf u c.2 : ℝ))) *
              (Real.exp δ * Real.exp (-δ * dinf u c.2)) :=
            mul_le_mul (by linarith) he (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
    _ = 8 * Real.exp δ * ∑ c : Site (S.cellNum j), (1 + (dinf u c : ℝ)) *
          Real.exp (-δ * dinf u c) := by
        rw [← mul_sum, Fintype.sum_prod_type]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_one_add_dinf_mul_exp_le hδ u) (by positivity)

end Scales

end WilsonLoop

end CoreLean
