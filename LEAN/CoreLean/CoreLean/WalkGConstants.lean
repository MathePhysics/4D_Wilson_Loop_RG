/-
The constants of `thm:walks`(vi) (BALABAN_CORE.tex, the proof of `thm:walks`, "the constants of (vi)"): the constants
produced by the steps (a)–(c) and the bounds in `L²`, with the factors `4` (families of differences) and `3`, `2` (the
passage from the local form of the Hölder norms), are at most
`B_G = 2⁸L²c_Σ²(1 + c_I)C_nB_sf(1 + 48C_{V,2})`, `B_G(β₀) = 2304L²c_ΣC_n(B_e(β₀) + c_v(β₀)B_sf)`, and
`B'_G(ε, β₀) = 2304Lc_Σ(C'_e(ε, β₀) + C_nb_v(ε)B_e(β₀)/B_sf)`; and `B_G ≥ 2304C_nB_sf`, `B_G(β₀) ≥ 2304C_nB_e(β₀)`,
`B'_G(ε, β₀) ≥ 2304C'_e(ε, β₀)`.

* `BG_bounds`, `BGb_bounds`, `BGp_bounds`, `BG_lower`.
-/
module

public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace WalkGSeries

/-- The constants of the supremum and `L²` bounds are at most `B_G` (with `c_I ≥ 2¹²`). -/
theorem BG_bounds {L cS cI Cn Bsf CV M : ℝ} (hL : 1 ≤ L) (hcS : 1 ≤ cS) (hcI' : 2 ^ 12 ≤ cI) (hCn : 0 ≤ Cn)
    (hB : 0 ≤ Bsf) (hCV : 0 ≤ CV) (hM : 1 ≤ M) :
    4 * 96 * L * cS * Cn * Bsf ≤ 2 ^ 8 * L ^ 2 * cS ^ 2 * (1 + cI) * Cn * Bsf * (1 + 48 * CV) ∧
    4 * 48 * L * (1 + cI) * Cn * Bsf ≤ 2 ^ 8 * L ^ 2 * cS ^ 2 * (1 + cI) * Cn * Bsf * (1 + 48 * CV) ∧
    4 * 48 * Cn * Bsf * (1 + L * (1 + cI) * cS ^ 2 * 48 * CV * M⁻¹) ≤
      2 ^ 8 * L ^ 2 * cS ^ 2 * (1 + cI) * Cn * Bsf * (1 + 48 * CV) := by
  have hcI : 0 ≤ cI := by linarith
  have hCB : 0 ≤ Cn * Bsf := mul_nonneg hCn hB
  set W := L ^ 2 * cS ^ 2 * ((1 + cI) * (1 + 48 * CV)) with hWd
  have eR : 2 ^ 8 * L ^ 2 * cS ^ 2 * (1 + cI) * Cn * Bsf * (1 + 48 * CV) = 2 ^ 8 * W * (Cn * Bsf) := by
    rw [hWd]; ring
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hcS2 : cS ≤ cS ^ 2 := by nlinarith
  have hLc : L * cS ≤ L ^ 2 * cS ^ 2 := mul_le_mul hL2 hcS2 (by linarith) (by positivity)
  have h1L : 1 ≤ L * cS := by nlinarith
  have hW1 : 1 ≤ (1 + cI) * (1 + 48 * CV) := by nlinarith
  have hW2 : 1 + cI ≤ (1 + cI) * (1 + 48 * CV) := by nlinarith
  have hLW : L * cS ≤ W := by
    rw [hWd]; nlinarith [mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ L ^ 2 * cS ^ 2)]
  have hLW2 : 2 * (L * cS) ≤ W := by
    have a1 : (2 : ℝ) ≤ (1 + cI) * (1 + 48 * CV) := by nlinarith
    rw [hWd]
    nlinarith [mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ L ^ 2 * cS ^ 2)]
  have hMi : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM
  have hMi0 : 0 ≤ M⁻¹ := by positivity
  rw [eR]
  refine ⟨?_, ?_, ?_⟩
  · have e : 4 * 96 * L * cS * Cn * Bsf = 384 * (L * cS) * (Cn * Bsf) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hCB
  · have e : 4 * 48 * L * (1 + cI) * Cn * Bsf = 192 * (L * (1 + cI)) * (Cn * Bsf) := by ring
    rw [e]
    have hX : L * (1 + cI) ≤ W := by
      rw [hWd]
      have a1 : L * (1 + cI) ≤ L ^ 2 * cS ^ 2 * (1 + cI) := by
        have : L ≤ L ^ 2 * cS ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hW2 (by positivity : (0 : ℝ) ≤ L ^ 2 * cS ^ 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hCB
  · have e : 4 * 48 * Cn * Bsf * (1 + L * (1 + cI) * cS ^ 2 * 48 * CV * M⁻¹) =
        192 * (1 + L * (1 + cI) * cS ^ 2 * 48 * CV * M⁻¹) * (Cn * Bsf) := by ring
    rw [e]
    have hX : 1 + L * (1 + cI) * cS ^ 2 * 48 * CV * M⁻¹ ≤ W := by
      have a0 : 0 ≤ L * (1 + cI) * cS ^ 2 * 48 * CV := by positivity
      have a1 : L * (1 + cI) * cS ^ 2 * 48 * CV * M⁻¹ ≤ L * (1 + cI) * cS ^ 2 * 48 * CV := by
        calc L * (1 + cI) * cS ^ 2 * 48 * CV * M⁻¹ ≤ L * (1 + cI) * cS ^ 2 * 48 * CV * 1 :=
              mul_le_mul_of_nonneg_left hMi a0
          _ = _ := mul_one _
      have a2 : 1 + L * (1 + cI) * cS ^ 2 * 48 * CV ≤ W := by
        rw [hWd]
        have b1 : 1 ≤ L ^ 2 * cS ^ 2 * (1 + cI) := by
          have : 1 ≤ L ^ 2 * cS ^ 2 := by nlinarith
          nlinarith
        have b2 : L * (1 + cI) * cS ^ 2 ≤ L ^ 2 * cS ^ 2 * (1 + cI) := by
          have : L * ((1 + cI) * cS ^ 2) ≤ L ^ 2 * ((1 + cI) * cS ^ 2) :=
            mul_le_mul_of_nonneg_right hL2 (by positivity)
          nlinarith
        have e2 : L ^ 2 * cS ^ 2 * ((1 + cI) * (1 + 48 * CV)) =
            L ^ 2 * cS ^ 2 * (1 + cI) + L ^ 2 * cS ^ 2 * (1 + cI) * 48 * CV := by ring
        rw [e2]
        nlinarith [mul_le_mul_of_nonneg_right b2 (by positivity : (0 : ℝ) ≤ 48 * CV)]
      linarith
    exact mul_le_mul_of_nonneg_right (by nlinarith) hCB

/-- The constants of the Hölder bounds of the first differences are at most `B_G(β₀)`. -/
theorem BGb_bounds {L cS Cn Be cv Bsf : ℝ} (hL : 1 ≤ L) (hcS : 1 ≤ cS) (hCn : 0 ≤ Cn) (hBe : 0 ≤ Be)
    (hcv : 0 ≤ cv) (hB : 0 ≤ Bsf) :
    24 * 96 * cS * Cn * Be ≤ 2304 * L ^ 2 * cS * Cn * (Be + cv * Bsf) ∧
    24 * (48 * Cn * Be + 48 * L ^ 2 * cS * Cn * cv * Bsf) ≤ 2304 * L ^ 2 * cS * Cn * (Be + cv * Bsf) := by
  have h1 : 1 ≤ L ^ 2 := by nlinarith
  have hLc : 1 ≤ L ^ 2 * cS := by nlinarith
  have hcvB : 0 ≤ Cn * (cv * Bsf) := mul_nonneg hCn (mul_nonneg hcv hB)
  have hCBe : 0 ≤ Cn * Be := mul_nonneg hCn hBe
  have eR : 2304 * L ^ 2 * cS * Cn * (Be + cv * Bsf) = 2304 * (L ^ 2 * cS) * (Cn * Be) +
      2304 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) := by ring
  rw [eR]
  have p1 : 0 ≤ 2304 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) := by positivity
  refine ⟨?_, ?_⟩
  · have e : 24 * 96 * cS * Cn * Be = 2304 * cS * (Cn * Be) := by ring
    rw [e]
    have : 2304 * cS * (Cn * Be) ≤ 2304 * (L ^ 2 * cS) * (Cn * Be) := by
      refine mul_le_mul_of_nonneg_right ?_ hCBe
      nlinarith
    linarith
  · have e : 24 * (48 * Cn * Be + 48 * L ^ 2 * cS * Cn * cv * Bsf) =
        1152 * (Cn * Be) + 1152 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) := by ring
    rw [e]
    have a1 : 1152 * (Cn * Be) ≤ 2304 * (L ^ 2 * cS) * (Cn * Be) := by nlinarith
    have a2 : 1152 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) ≤ 2304 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) := by nlinarith
    linarith

/-- The constants of the bounds of the second differences are at most `B'_G(ε, 0)` and `B'_G(ε, β₀)`. -/
theorem BGp_bounds {L cS Cn Bp0 Bpb C0 Cb bv Be0 Beb Bsf : ℝ} (hL : 1 ≤ L) (hcS : 1 ≤ cS) (hCn : 0 ≤ Cn)
    (hbv : 0 ≤ bv) (hB : 0 < Bsf) (hBp0 : 0 ≤ Bp0) (hBpb : 0 ≤ Bpb) (hBeb : 0 ≤ Beb)
    (hC0 : Cn * Bp0 ≤ C0) (hCb : Cn * Bpb ≤ Cb) (hBe0 : Bsf ≤ Be0) :
    8 * 48 * Cn * (Bp0 + L * cS * bv) ≤ 2304 * L * cS * (C0 + Cn * bv * Be0 / Bsf) ∧
    24 * 48 * Cn * (Bpb + L * cS * bv * Beb / Bsf) ≤ 2304 * L * cS * (Cb + Cn * bv * Beb / Bsf) := by
  have hLc : 1 ≤ L * cS := by nlinarith
  have hq0 : 1 ≤ Be0 / Bsf := by rw [le_div_iff₀ hB]; linarith
  have hCbv : 0 ≤ Cn * bv := mul_nonneg hCn hbv
  refine ⟨?_, ?_⟩
  · have e1 : 8 * 48 * Cn * (Bp0 + L * cS * bv) = 384 * (Cn * Bp0) + 384 * (L * cS) * (Cn * bv) := by ring
    have e2 : 2304 * L * cS * (C0 + Cn * bv * Be0 / Bsf) =
        2304 * (L * cS) * C0 + 2304 * (L * cS) * ((Cn * bv) * (Be0 / Bsf)) := by ring
    rw [e1, e2]
    have a1 : 384 * (Cn * Bp0) ≤ 2304 * (L * cS) * C0 := by nlinarith [mul_nonneg hCn hBp0]
    have a2 : Cn * bv ≤ (Cn * bv) * (Be0 / Bsf) := by nlinarith
    have a3 : 384 * (L * cS) * (Cn * bv) ≤ 2304 * (L * cS) * ((Cn * bv) * (Be0 / Bsf)) := by
      have : 0 ≤ L * cS := by linarith
      nlinarith [mul_le_mul_of_nonneg_left a2 this]
    linarith
  · have hq : 0 ≤ Cn * bv * Beb / Bsf := div_nonneg (by positivity) hB.le
    have e1 : 24 * 48 * Cn * (Bpb + L * cS * bv * Beb / Bsf) =
        1152 * (Cn * Bpb) + 1152 * (L * cS) * (Cn * bv * Beb / Bsf) := by ring
    have e2 : 2304 * L * cS * (Cb + Cn * bv * Beb / Bsf) =
        2304 * (L * cS) * Cb + 2304 * (L * cS) * (Cn * bv * Beb / Bsf) := by ring
    rw [e1, e2]
    have a1 : 1152 * (Cn * Bpb) ≤ 2304 * (L * cS) * Cb := by nlinarith [mul_nonneg hCn hBpb]
    have a3 : 1152 * (L * cS) * (Cn * bv * Beb / Bsf) ≤ 2304 * (L * cS) * (Cn * bv * Beb / Bsf) := by
      have : 0 ≤ L * cS * (Cn * bv * Beb / Bsf) := mul_nonneg (by linarith) hq
      nlinarith
    linarith

/-- **The lower bounds**: `B_G ≥ 2304C_nB_sf`, `B_G(β₀) ≥ 2304C_nB_e(β₀)`, `B'_G(ε, β₀) ≥ 2304C'_e(ε, β₀)`. -/
theorem BG_lower {L cS cI Cn Bsf CV Be cv Ce bv Beb : ℝ} (hL : 1 ≤ L) (hcS : 1 ≤ cS) (hcI : 2 ^ 12 ≤ cI)
    (hCn : 0 ≤ Cn) (hB : 0 < Bsf) (hCV : 0 ≤ CV) (hBe : 0 ≤ Be) (hcv : 0 ≤ cv) (hCe : 0 ≤ Ce) (hbv : 0 ≤ bv)
    (hBeb : 0 ≤ Beb) :
    2304 * Cn * Bsf ≤ 2 ^ 8 * L ^ 2 * cS ^ 2 * (1 + cI) * Cn * Bsf * (1 + 48 * CV) ∧
    2304 * Cn * Be ≤ 2304 * L ^ 2 * cS * Cn * (Be + cv * Bsf) ∧
    2304 * Ce ≤ 2304 * L * cS * (Ce + Cn * bv * Beb / Bsf) := by
  have hCB : 0 ≤ Cn * Bsf := mul_nonneg hCn hB.le
  have h1 : 1 ≤ L ^ 2 * cS ^ 2 := by nlinarith [mul_le_mul (by nlinarith : (1:ℝ) ≤ L ^ 2) (by nlinarith : (1:ℝ) ≤ cS ^ 2) zero_le_one (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · have e : 2 ^ 8 * L ^ 2 * cS ^ 2 * (1 + cI) * Cn * Bsf * (1 + 48 * CV) =
        (2 ^ 8 * (L ^ 2 * cS ^ 2) * (1 + cI) * (1 + 48 * CV)) * (Cn * Bsf) := by ring
    have e' : 2304 * Cn * Bsf = 2304 * (Cn * Bsf) := by ring
    rw [e, e']
    refine mul_le_mul_of_nonneg_right ?_ hCB
    have a1 : (2304 : ℝ) ≤ 2 ^ 8 * (1 + cI) := by nlinarith
    have a2 : 2 ^ 8 * (1 + cI) ≤ 2 ^ 8 * (L ^ 2 * cS ^ 2) * (1 + cI) := by nlinarith
    have a3 : 2 ^ 8 * (L ^ 2 * cS ^ 2) * (1 + cI) ≤ 2 ^ 8 * (L ^ 2 * cS ^ 2) * (1 + cI) * (1 + 48 * CV) := by
      have : 0 ≤ 2 ^ 8 * (L ^ 2 * cS ^ 2) * (1 + cI) := by positivity
      nlinarith
    linarith
  · have hLc : 1 ≤ L ^ 2 * cS := by nlinarith
    have e : 2304 * L ^ 2 * cS * Cn * (Be + cv * Bsf) = 2304 * (L ^ 2 * cS) * (Cn * Be) +
        2304 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) := by ring
    rw [e]
    have a1 : 2304 * Cn * Be ≤ 2304 * (L ^ 2 * cS) * (Cn * Be) := by nlinarith [mul_nonneg hCn hBe]
    have a2 : 0 ≤ 2304 * (L ^ 2 * cS) * (Cn * (cv * Bsf)) := by
      have : 0 ≤ cv * Bsf := mul_nonneg hcv hB.le
      positivity
    linarith
  · have hLc : 1 ≤ L * cS := by nlinarith
    have hq : 0 ≤ Cn * bv * Beb / Bsf := div_nonneg (by positivity) hB.le
    have e : 2304 * L * cS * (Ce + Cn * bv * Beb / Bsf) = 2304 * (L * cS) * Ce +
        2304 * (L * cS) * (Cn * bv * Beb / Bsf) := by ring
    rw [e]
    have a1 : 2304 * Ce ≤ 2304 * (L * cS) * Ce := by nlinarith
    have a2 : 0 ≤ 2304 * (L * cS) * (Cn * bv * Beb / Bsf) := mul_nonneg (by positivity) hq
    linarith

end WalkGSeries
end CoreLean

end
