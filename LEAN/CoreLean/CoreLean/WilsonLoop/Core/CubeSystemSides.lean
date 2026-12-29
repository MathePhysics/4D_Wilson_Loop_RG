module

public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.Scales

/-!
# The sides of the grids of a scale

The grids `𝗋_j`, `𝗌_j` and `𝗆_j` of a scale `j` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:parameters`) have the sides `M R_j a_j`, `L M₂ R_j a_j` and `M₂ R_j a_j` in the units of the
fine spacing (`CubeSystem.r_side`, `CubeSystem.s_side`, `CubeSystem.m_side`).  This file compares
them, for the margins of the steps: `L` cubes of `𝗌_j` fit in the side of a cube of `𝗋_j`, as
`M ≥ L² M₂`, and `M₂ R_j a_j` exceeds the blocks of the size `M_c ≤ M₂` of the scale `j`.

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.s_side_eq_mul_m_side`: `s = L m`.
* `CoreLean.WilsonLoop.CubeSystem.mul_s_side_le_r_side`: `L s ≤ M R_j a_j`.
* `CoreLean.WilsonLoop.CubeSystem.mul_pow_mul_pow_le_m_side`: `c M_c a_j ≤ m` for `M_c ≤ M₂`
  and `c ≤ R_j`.
* `CoreLean.WilsonLoop.CubeSystem.two_mul_pow_mul_pow_le_M_mul_R_mul_pow`,
  `CoreLean.WilsonLoop.CubeSystem.two_mul_pow_le_M_mul_R_mul_pow`: `2 M_c a_i ≤ M R_j a_i` for
  `M_c < M`, and `2 a_i ≤ M R_j a_i`.
* `CoreLean.WilsonLoop.CubeSystem.margin_add_s_side_add_m_side_le_r_side`: the margin of a step,
  `(2 M₂ R_j + 21 M_c + 3) a_j + (s - 1)/2 + 2 m ≤ M R_j a_j`.
* `CoreLean.WilsonLoop.CubeSystem.minimalDepth_le_r_side`: the depth `t_j` of the domain `Ω_j(X)`
  of a minimal sequence is at most `M R_j a_j`.

## References

* Core, `def:parameters`, `def:minimal-sequence` and the remark after it, the proof of
  `prop:boundary-change`(i).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- The side of the cubes of `𝗌_j` is `L` times that of the cubes of `𝗆_j`
(Core, `def:parameters`(ii)). -/
theorem s_side_eq_mul_m_side (hj : j ≤ C.k) : (C.s j hj).side = C.L * (C.m j hj).side := by
  rw [C.s_side, C.m_side]; ring

/-- **`L` cubes of `𝗌_j` fit in the side of a cube of `𝗋_j`**: `L · L M₂ R_j a_j ≤ M R_j a_j`, as
`M ≥ L² M₂` (Core, `def:parameters`). -/
theorem mul_s_side_le_r_side (hj : j ≤ C.k) : C.L * (C.s j hj).side ≤ (C.r j hj).side := by
  rw [C.r_side, C.s_side, CubeSystem.M, CubeSystem.M₂]
  have h : C.L * C.L * C.L ^ C.eM₂ ≤ C.L ^ C.eM := by
    rw [← pow_two, ← pow_add]
    exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
  calc C.L * (C.L * C.L ^ C.eM₂ * C.R j * C.L ^ j)
      = C.L * C.L * C.L ^ C.eM₂ * (C.R j * C.L ^ j) := by ring
    _ ≤ C.L ^ C.eM * (C.R j * C.L ^ j) := Nat.mul_le_mul_right _ h
    _ = C.L ^ C.eM * C.R j * C.L ^ j := by ring

/-- **`c M_c a_j ≤ M₂ R_j a_j`** for `M_c = L^e ≤ M₂` and `c ≤ R_j`: the side of the cubes of
`𝗆_j` against the blocks of the size `M_c` of the scale `j`. -/
theorem mul_pow_mul_pow_le_m_side (hj : j ≤ C.k) {e c : ℕ} (he : e ≤ C.eM₂) (hc : c ≤ C.R j) :
    c * (C.L ^ e * C.L ^ j) ≤ (C.m j hj).side := by
  rw [C.m_side, CubeSystem.M₂]
  calc c * (C.L ^ e * C.L ^ j) = C.L ^ e * c * C.L ^ j := by ring
    _ ≤ C.L ^ C.eM₂ * C.R j * C.L ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right C.L_pos he) hc)

/-- `2 M_c a_i ≤ M R_j a_i` for `M_c = L^e < M`: a layer of cubes of `𝗋_j` is thicker than two
blocks of the size `M_c` of the scale `i`. -/
theorem two_mul_pow_mul_pow_le_M_mul_R_mul_pow {e : ℕ} (he : e < C.eM) (i j : ℕ) :
    2 * C.L ^ e * C.L ^ i ≤ C.M * C.R j * C.L ^ i := by
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos he)
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_right _ C.one_lt_L

/-- `2 a_i ≤ M R_j a_i`: a layer of cubes of `𝗋_j` is thicker than the blocks of a plaquette. -/
theorem two_mul_pow_le_M_mul_R_mul_pow (i j : ℕ) : 2 * C.L ^ i ≤ C.M * C.R j * C.L ^ i := by
  simpa using C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (e := 0)
    (by have := C.eM₂_add_two_le; omega) i j

/-- **The margin of a step** (Core, the proof of `prop:boundary-change`(i), `def:parameters`):
for `M_c = L^e ≤ M₂` and `R_j ≥ 50`,
`(2 M₂ R_j + 21 M_c + 3) a_j + (s - 1)/2 + 2 m ≤ M R_j a_j`, for the sides `s` of `𝗌_j` and `m`
of `𝗆_j`: `m = M₂ R_j a_j ≥ 50 M_c a_j`, `s = L m`, `M R_j a_j ≥ L s` and `L ≥ 3`.  The Core's
form is `(L² - 2) M₂ R_{n+1} - 20 M_c - 3 ≥ 2 M₂ R_{n+1}`. -/
theorem margin_add_s_side_add_m_side_le_r_side (hj : j ≤ C.k) {e : ℕ} (he : e ≤ C.eM₂)
    (hR : 50 ≤ C.R j) :
    2 * C.M₂ * C.R j * C.L ^ j + 21 * C.L ^ e * C.L ^ j + 3 * C.L ^ j +
        ((C.s j hj).side - 1) / 2 + 2 * (C.m j hj).side ≤ (C.r j hj).side := by
  have h3 := C.three_le_L
  have hm := C.m_side hj
  have hs := C.s_side_eq_mul_m_side hj
  have hr := C.mul_s_side_le_r_side hj
  have hq := C.mul_pow_mul_pow_le_m_side hj he hR
  have ha : C.L ^ j ≤ C.L ^ e * C.L ^ j := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h3s : 3 * (C.s j hj).side ≤ C.L * (C.s j hj).side := Nat.mul_le_mul_right _ h3
  have h3m : 3 * (C.m j hj).side ≤ C.L * (C.m j hj).side := Nat.mul_le_mul_right _ h3
  have e₁ : 2 * C.M₂ * C.R j * C.L ^ j = 2 * (C.m j hj).side := by rw [hm]; ring
  have e₂ : 21 * C.L ^ e * C.L ^ j = 21 * (C.L ^ e * C.L ^ j) := Nat.mul_assoc ..
  omega

/-- **The depth of `Ω_j(X)` is at most a cube of `𝗋_j`** (Core, the remark after
`def:minimal-sequence`, `eq:block-size`): the depth `t_j ≤ 20 M_c a_j` (`minimalDepth`) of the
domain `Ω_j(X)` of a minimal sequence with `M₁ ≤ M_c = L^e` is at most `M R_j a_j`, for
`M ≥ L² M_c` and the condition `8 L R_j > 27` of a step to the scale `j`: `20 ≤ L² R_j`, as for
`L = 3` the condition gives `R_j ≥ 3`. -/
theorem minimalDepth_le_r_side (hj : j ≤ C.k) {e M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ e)
    (he : e + 2 ≤ C.eM) (hLR : 27 < 8 * C.L * C.R j) :
    minimalDepth C.toScales e M₁ j ≤ (C.r j hj).side := by
  refine (minimalDepth_le_twenty_mul (S := C.toScales) hM₁ j).trans ?_
  rw [C.r_side hj]
  refine Nat.mul_le_mul_right _ ?_
  have hM : C.L ^ e * C.L ^ 2 ≤ C.M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right C.L_pos he
  have key : 20 ≤ C.L ^ 2 * C.R j := by
    have hR : 1 ≤ C.R j := pow_pos C.L_pos _
    rcases Nat.lt_or_ge C.L 5 with h | h
    · obtain ⟨q, hq⟩ := C.odd_L
      have h3 := C.three_le_L
      have hL : C.L = 3 := by omega
      have hR' : C.R j = 3 ^ C.eR j := by rw [CubeSystem.R, hL]
      rw [hL] at hLR ⊢
      rcases Nat.eq_zero_or_pos (C.eR j) with h0 | h0
      · rw [hR', h0] at hLR
        omega
      · have : 3 ^ 1 ≤ C.R j := hR' ▸ Nat.pow_le_pow_right (by norm_num) h0
        omega
    · nlinarith [Nat.mul_le_mul h h]
  calc 20 * C.L ^ e ≤ C.L ^ 2 * C.R j * C.L ^ e := Nat.mul_le_mul_right _ key
    _ = C.L ^ e * C.L ^ 2 * C.R j := by ring
    _ ≤ C.M * C.R j := Nat.mul_le_mul_right _ hM

end CubeSystem

end WilsonLoop

end CoreLean
