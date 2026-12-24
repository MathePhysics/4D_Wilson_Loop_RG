module

public import CoreLean.TacticBase
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! # The radius `r_* = c_rl e^{-128κ₁}` of `lem:remainder-local`

"`c_rl` is taken so small that the finitely many conditions below hold." The conditions of the proof are of eight
kinds, all linear in `r_*` once the quadratic terms are absorbed: for `K ≥ 1` bounding the factors `1 + 2L³C_b` of
the data maps and `X(K, x) = Kx + 2L³C_ul(Kx)²`,
* `2Kr_* < a₇` and `(2 + 4L³C_ul)r_* ≤ a₇`;
* `2L³C_ul·Kr_* ≤ 1`, so that `X(K, x) ≤ 2Kx`;
* `16e^{112κ_p}‖P‖X(K, r_*) ≤ c₁₂` with `κ_p = κ₁ + ½`, where `e^{112κ_p}r_* ≤ e^{56}c_rl`;
* `X(K, r_*) < c_m` for the radii `c_m` of the holomorphy of the gauge-fixing and Jacobian terms;
* `2det_K·2L³·4C_ul·Kr_* ≤ 1`;
* `C₁₉e^{112κ_p}·4c₁·‖P‖X(K, r_*) ≤ 1/2560`;
* for `γ ≤ r_*`, `30C₁₉²L^{4+2β}e^{128κ_p}γ ≤ 1/1024`, where `e^{128κ_p}γ ≤ e^{64}c_rl`;
* `r_* ≤ 1` and `B_H X(K, r_*) < a₄`.
`crlOf` is `1/(1 + Q)` with `Q` the sum of the ratios of the coefficients to the bounds, so that each condition holds.
* `crlOf`, `crlOf_pos`, `crlOf_le`, `rstar_conditions`. -/

noncomputable section

namespace CoreLean
namespace RemainderLocal

/-- **The number `c_rl`**, from the bound `K` of the factors of the data maps, `L₃ = 2L³`, `C_ul`, `a₇`, `‖P‖`, `c₁₂`,
the radius `c_m`, `det_K`, `C₁₉`, `c₁ = c₁(¼, θ)`, `Λ_β = 30L^{4+2β}`, `a₄`, and `B_H`. -/
def crlOf (K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH : ℝ) : ℝ :=
  (1 + (4 * K / a7 + L₃ * Cul * K + 32 * Real.exp 56 * P * 2 * K / c12 + 4 * K / cm + 2 * dK * L₃ * 4 * Cul * K +
    2560 * C19 * Real.exp 56 * 4 * c1 * P * 2 * K + 1024 * C19 ^ 2 * Lβ * Real.exp 64 + 1 +
    (2 + 2 * L₃ * Cul) / a7 + BH * 4 * K / a4))⁻¹

section

variable {K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH : ℝ}

/-- The terms of `Q` are nonnegative. -/
lemma crlOf_Q_nonneg (hK : 0 ≤ K) (hL : 0 ≤ L₃) (hC : 0 ≤ Cul) (ha7 : 0 < a7) (hP : 0 ≤ P) (hc12 : 0 < c12)
    (hcm : 0 < cm) (hdK : 0 ≤ dK) (hC19 : 0 ≤ C19) (hc1 : 0 ≤ c1) (hLβ : 0 ≤ Lβ) (ha4 : 0 < a4) (hBH : 0 ≤ BH) :
    0 ≤ 4 * K / a7 + L₃ * Cul * K + 32 * Real.exp 56 * P * 2 * K / c12 + 4 * K / cm + 2 * dK * L₃ * 4 * Cul * K +
      2560 * C19 * Real.exp 56 * 4 * c1 * P * 2 * K + 1024 * C19 ^ 2 * Lβ * Real.exp 64 + 1 +
      (2 + 2 * L₃ * Cul) / a7 + BH * 4 * K / a4 := by
  positivity

lemma crlOf_pos (hK : 0 ≤ K) (hL : 0 ≤ L₃) (hC : 0 ≤ Cul) (ha7 : 0 < a7) (hP : 0 ≤ P) (hc12 : 0 < c12)
    (hcm : 0 < cm) (hdK : 0 ≤ dK) (hC19 : 0 ≤ C19) (hc1 : 0 ≤ c1) (hLβ : 0 ≤ Lβ) (ha4 : 0 < a4) (hBH : 0 ≤ BH) :
    0 < crlOf K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH := by
  unfold crlOf
  have := crlOf_Q_nonneg hK hL hC ha7 hP hc12 hcm hdK hC19 hc1 hLβ ha4 hBH
  positivity

/-- `c_rl·t ≤ 1` for every term `t` of `Q`, and `c_rl·(1 + Q) = 1`. -/
lemma crlOf_mul_le (hK : 0 ≤ K) (hL : 0 ≤ L₃) (hC : 0 ≤ Cul) (ha7 : 0 < a7) (hP : 0 ≤ P) (hc12 : 0 < c12)
    (hcm : 0 < cm) (hdK : 0 ≤ dK) (hC19 : 0 ≤ C19) (hc1 : 0 ≤ c1) (hLβ : 0 ≤ Lβ) (ha4 : 0 < a4) (hBH : 0 ≤ BH)
    {t : ℝ} (ht : 0 ≤ t)
    (hle : t ≤ 4 * K / a7 + L₃ * Cul * K + 32 * Real.exp 56 * P * 2 * K / c12 + 4 * K / cm +
      2 * dK * L₃ * 4 * Cul * K + 2560 * C19 * Real.exp 56 * 4 * c1 * P * 2 * K + 1024 * C19 ^ 2 * Lβ * Real.exp 64 +
      1 + (2 + 2 * L₃ * Cul) / a7 + BH * 4 * K / a4) :
    crlOf K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH * t < 1 := by
  have hQ := crlOf_Q_nonneg hK hL hC ha7 hP hc12 hcm hdK hC19 hc1 hLβ ha4 hBH
  unfold crlOf
  rw [inv_mul_lt_iff₀ (by positivity)]
  linarith only [hle]

end

/-- **The conditions on `r_*`**: for `x ≤ r_* = c_rl e^{-128κ₁}`, `κ₁ ≥ 0`, `κ_p = κ₁ + ½` and `γ ≤ r_*`. -/
theorem rstar_conditions {K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH : ℝ} (hK : 1 ≤ K) (hL : 0 ≤ L₃) (hC : 0 ≤ Cul)
    (ha7 : 0 < a7) (hP : 0 ≤ P) (hc12 : 0 < c12) (hcm : 0 < cm) (hdK : 0 ≤ dK) (hC19 : 0 ≤ C19) (hc1 : 0 ≤ c1)
    (hLβ : 0 ≤ Lβ) (ha4 : 0 < a4) (hBH : 0 ≤ BH) (hCK : 1 + L₃ * Cul ≤ K) {κ₁ κp : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκp : κp = κ₁ + 1 / 2) {r : ℝ} (hr : r = crlOf K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH * Real.exp (-(128 * κ₁)))
    {γ : ℝ} (hγ : γ ≤ r) :
    0 < r ∧ r ≤ 1 ∧ 2 * (K * r) < a7 ∧ (2 + 2 * L₃ * Cul) * r ≤ a7 ∧
    (∀ K' : ℝ, 1 ≤ K' → K' ≤ K → ∀ x : ℝ, 0 ≤ x → x ≤ r →
      K' * x + L₃ * (Cul * (K' * x) ^ 2) ≤ 2 * (K * r) ∧
      16 * (Real.exp (112 * κp) * (P * (K' * x + L₃ * (Cul * (K' * x) ^ 2)))) ≤ c12 ∧
      K' * x + L₃ * (Cul * (K' * x) ^ 2) < cm ∧
      2 * dK * (L₃ * (4 * Cul * (K' * x))) ≤ 1 ∧
      C19 * Real.exp (112 * κp) * (4 * c1 * (P * (K' * x + L₃ * (Cul * (K' * x) ^ 2)))) ≤ 1 / 512 / 5 ∧
      BH * (K' * x + L₃ * Cul * (K' * x) ^ 2) < a4) ∧
    C19 * Real.exp (112 * κp) * (6 * C19 * Real.exp (16 * κp) * (Lβ / 30 * 5 * γ)) ≤ 1 / 1024 := by
  set c := crlOf K L₃ Cul a7 P c12 cm dK C19 c1 Lβ a4 BH with hcdef
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hc := crlOf_pos hK0 hL hC ha7 hP hc12 hcm hdK hC19 hc1 hLβ ha4 hBH
  -- `c·t < 1` for the terms `t` of `Q`
  have hterm : ∀ t, 0 ≤ t → t ≤ 4 * K / a7 + L₃ * Cul * K + 32 * Real.exp 56 * P * 2 * K / c12 + 4 * K / cm +
      2 * dK * L₃ * 4 * Cul * K + 2560 * C19 * Real.exp 56 * 4 * c1 * P * 2 * K + 1024 * C19 ^ 2 * Lβ * Real.exp 64 +
      1 + (2 + 2 * L₃ * Cul) / a7 + BH * 4 * K / a4 → c * t < 1 := fun t ht hle =>
    crlOf_mul_le hK0 hL hC ha7 hP hc12 hcm hdK hC19 hc1 hLβ ha4 hBH ht hle
  have t1 : 0 ≤ 4 * K / a7 := by positivity
  have t2 : 0 ≤ L₃ * Cul * K := by positivity
  have t3 : 0 ≤ 32 * Real.exp 56 * P * 2 * K / c12 := by positivity
  have t4 : 0 ≤ 4 * K / cm := by positivity
  have t5 : 0 ≤ 2 * dK * L₃ * 4 * Cul * K := by positivity
  have t6 : 0 ≤ 2560 * C19 * Real.exp 56 * 4 * c1 * P * 2 * K := by positivity
  have t7 : 0 ≤ 1024 * C19 ^ 2 * Lβ * Real.exp 64 := by positivity
  have t9 : 0 ≤ (2 + 2 * L₃ * Cul) / a7 := by positivity
  have t10 : 0 ≤ BH * 4 * K / a4 := by positivity
  have c1' := hterm _ t1 (by linarith only [t2, t3, t4, t5, t6, t7, t9, t10])
  have c2' := hterm _ t2 (by linarith only [t1, t3, t4, t5, t6, t7, t9, t10])
  have c3' := hterm _ t3 (by linarith only [t1, t2, t4, t5, t6, t7, t9, t10])
  have c4' := hterm _ t4 (by linarith only [t1, t2, t3, t5, t6, t7, t9, t10])
  have c5' := hterm _ t5 (by linarith only [t1, t2, t3, t4, t6, t7, t9, t10])
  have c6' := hterm _ t6 (by linarith only [t1, t2, t3, t4, t5, t7, t9, t10])
  have c7' := hterm _ t7 (by linarith only [t1, t2, t3, t4, t5, t6, t9, t10])
  have c8' := hterm 1 zero_le_one (by linarith only [t1, t2, t3, t4, t5, t6, t7, t9, t10])
  have c9' := hterm _ t9 (by linarith only [t1, t2, t3, t4, t5, t6, t7, t10])
  have c10' := hterm _ t10 (by linarith only [t1, t2, t3, t4, t5, t6, t7, t9])
  -- the bounds in the original form
  have b1 : c * (4 * K) < a7 := by
    have e : c * (4 * K / a7) = c * (4 * K) / a7 := by ring
    rw [e, div_lt_one ha7] at c1'; exact c1'
  have b3 : c * (32 * Real.exp 56 * P * 2 * K) < c12 := by
    have e : c * (32 * Real.exp 56 * P * 2 * K / c12) = c * (32 * Real.exp 56 * P * 2 * K) / c12 := by ring
    rw [e, div_lt_one hc12] at c3'; exact c3'
  have b4 : c * (4 * K) < cm := by
    have e : c * (4 * K / cm) = c * (4 * K) / cm := by ring
    rw [e, div_lt_one hcm] at c4'; exact c4'
  have b9 : c * (2 + 2 * L₃ * Cul) < a7 := by
    have e : c * ((2 + 2 * L₃ * Cul) / a7) = c * (2 + 2 * L₃ * Cul) / a7 := by ring
    rw [e, div_lt_one ha7] at c9'; exact c9'
  have b10 : c * (BH * 4 * K) < a4 := by
    have e : c * (BH * 4 * K / a4) = c * (BH * 4 * K) / a4 := by ring
    rw [e, div_lt_one ha4] at c10'; exact c10'
  -- the exponentials
  have hE : 0 < Real.exp (-(128 * κ₁)) := Real.exp_pos _
  have hE1 : Real.exp (-(128 * κ₁)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hκ₁])
  have hrc : r ≤ c := by rw [hr]; exact mul_le_of_le_one_right hc.le hE1
  have hr0 : 0 < r := by rw [hr]; exact mul_pos hc hE
  have hE112 : Real.exp (112 * κp) * r ≤ Real.exp 56 * c := by
    have e : Real.exp (112 * κp) * r = c * Real.exp (56 - 16 * κ₁) := by
      rw [hr, hκp, mul_left_comm, ← Real.exp_add, show 112 * (κ₁ + 1 / 2) + -(128 * κ₁) = 56 - 16 * κ₁ by ring]
    rw [e, mul_comm (Real.exp 56)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hκ₁])) hc.le
  have hE128 : Real.exp (112 * κp) * Real.exp (16 * κp) * r = Real.exp 64 * c := by
    rw [hr, hκp, ← Real.exp_add]
    have e : Real.exp (112 * (κ₁ + 1 / 2) + 16 * (κ₁ + 1 / 2)) * (c * Real.exp (-(128 * κ₁))) =
        c * Real.exp (112 * (κ₁ + 1 / 2) + 16 * (κ₁ + 1 / 2) + -(128 * κ₁)) := by
      rw [Real.exp_add (112 * (κ₁ + 1 / 2) + 16 * (κ₁ + 1 / 2)) (-(128 * κ₁))]; ring
    rw [e, mul_comm, show 112 * (κ₁ + 1 / 2) + 16 * (κ₁ + 1 / 2) + -(128 * κ₁) = 64 by ring]
  have hKr : K * r ≤ K * c := mul_le_mul_of_nonneg_left hrc hK0
  have hKr0 : 0 ≤ K * r := mul_nonneg hK0 hr0.le
  have hqr : L₃ * Cul * (K * r) ≤ 1 := by
    have h1 : L₃ * Cul * (K * r) ≤ c * (L₃ * Cul * K) := by
      have h2 := mul_le_mul_of_nonneg_left hrc t2
      linarith only [h2]
    linarith only [h1, c2']
  refine ⟨hr0, by linarith only [hrc, c8'], by linarith only [hKr, b1, hKr0], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hrc (show 0 ≤ 2 + 2 * L₃ * Cul by positivity)
    linarith only [h1, b9]
  · intro K' hK'1 hK'K x hx hxr
    have hK'0 : 0 ≤ K' := by linarith only [hK'1]
    have hKx : K' * x ≤ K * r := mul_le_mul hK'K hxr hx hK0
    have hKx0 : 0 ≤ K' * x := mul_nonneg hK'0 hx
    have hsq : (K' * x) ^ 2 ≤ (K * r) * (K * r) := by
      rw [sq]; exact mul_le_mul hKx hKx hKx0 hKr0
    have hLC : 0 ≤ L₃ * Cul := mul_nonneg hL hC
    have hquad : L₃ * (Cul * (K' * x) ^ 2) ≤ K * r := by
      have h1 : L₃ * (Cul * (K' * x) ^ 2) = L₃ * Cul * (K' * x) ^ 2 := by ring
      rw [h1]
      calc L₃ * Cul * (K' * x) ^ 2 ≤ L₃ * Cul * ((K * r) * (K * r)) := mul_le_mul_of_nonneg_left hsq hLC
        _ = (L₃ * Cul * (K * r)) * (K * r) := by ring
        _ ≤ 1 * (K * r) := mul_le_mul_of_nonneg_right hqr hKr0
        _ = K * r := one_mul _
    have hX : K' * x + L₃ * (Cul * (K' * x) ^ 2) ≤ 2 * (K * r) := by linarith only [hKx, hquad]
    have hEX : Real.exp (112 * κp) * (K' * x + L₃ * (Cul * (K' * x) ^ 2)) ≤ 2 * K * (Real.exp 56 * c) := by
      have h1 := mul_le_mul_of_nonneg_left hX (Real.exp_pos (112 * κp)).le
      have h2 : Real.exp (112 * κp) * (2 * (K * r)) = 2 * K * (Real.exp (112 * κp) * r) := by ring
      have h3 := mul_le_mul_of_nonneg_left hE112 (show 0 ≤ 2 * K by positivity)
      linarith only [h1, h2, h3]
    refine ⟨hX, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left hEX hP
      have e : 16 * (Real.exp (112 * κp) * (P * (K' * x + L₃ * (Cul * (K' * x) ^ 2)))) =
          16 * (P * (Real.exp (112 * κp) * (K' * x + L₃ * (Cul * (K' * x) ^ 2)))) := by ring
      have e2 : 16 * (P * (2 * K * (Real.exp 56 * c))) = c * (32 * Real.exp 56 * P * 2 * K) / 2 := by ring
      have h0 : 0 ≤ c * (32 * Real.exp 56 * P * 2 * K) := by positivity
      rw [e]
      linarith only [h1, e2, b3, h0]
    · have h1 : 2 * (K * r) ≤ c * (4 * K) / 2 := by linarith only [hKr]
      have h0 : 0 ≤ c * (4 * K) := by positivity
      linarith only [hX, h1, b4, h0]
    · have h1 : 2 * dK * (L₃ * (4 * Cul * (K' * x))) ≤ c * (2 * dK * L₃ * 4 * Cul * K) := by
        have hm : 0 ≤ 2 * dK * L₃ * 4 * Cul := by positivity
        have h2 := mul_le_mul_of_nonneg_left (hKx.trans hKr) hm
        linarith only [h2]
      linarith only [h1, c5']
    · have h1 := mul_le_mul_of_nonneg_left hEX (show 0 ≤ C19 * (4 * c1 * P) by positivity)
      have e : C19 * Real.exp (112 * κp) * (4 * c1 * (P * (K' * x + L₃ * (Cul * (K' * x) ^ 2)))) =
          C19 * (4 * c1 * P) * (Real.exp (112 * κp) * (K' * x + L₃ * (Cul * (K' * x) ^ 2))) := by ring
      have e2 : C19 * (4 * c1 * P) * (2 * K * (Real.exp 56 * c)) =
          c * (2560 * C19 * Real.exp 56 * 4 * c1 * P * 2 * K) / 2560 := by ring
      rw [e]
      linarith only [h1, e2, c6']
    · have hX' : K' * x + L₃ * Cul * (K' * x) ^ 2 ≤ 2 * (K * r) := by
        have e : L₃ * Cul * (K' * x) ^ 2 = L₃ * (Cul * (K' * x) ^ 2) := by ring
        rw [e]; exact hX
      have h1 := mul_le_mul_of_nonneg_left hX' hBH
      have h2 := mul_le_mul_of_nonneg_left hKr (show 0 ≤ 2 * BH by positivity)
      have e : c * (BH * 4 * K) = 2 * (2 * BH * (K * c)) := by ring
      have h0 : 0 ≤ 2 * BH * (K * c) := by positivity
      linarith only [h1, h2, b10, e, h0]
  · -- the condition on `γ`
    have e : C19 * Real.exp (112 * κp) * (6 * C19 * Real.exp (16 * κp) * (Lβ / 30 * 5 * γ)) =
        C19 ^ 2 * Lβ * (Real.exp (112 * κp) * Real.exp (16 * κp)) * γ := by ring
    have hm : 0 ≤ C19 ^ 2 * Lβ * (Real.exp (112 * κp) * Real.exp (16 * κp)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hγ hm
    have e2 : C19 ^ 2 * Lβ * (Real.exp (112 * κp) * Real.exp (16 * κp)) * r =
        c * (1024 * C19 ^ 2 * Lβ * Real.exp 64) / 1024 := by
      rw [show C19 ^ 2 * Lβ * (Real.exp (112 * κp) * Real.exp (16 * κp)) * r =
        C19 ^ 2 * Lβ * (Real.exp (112 * κp) * Real.exp (16 * κp) * r) by ring, hE128]
      ring
    rw [e]
    linarith only [h1, e2, c7']

end RemainderLocal
end CoreLean
