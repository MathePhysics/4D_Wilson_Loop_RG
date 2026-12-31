module

public import CoreLean.WilsonLoop.Core.LinearGauge

/-!
# First differences after the linear gauge of a cell

Core `lem:cell-smooth`, "The linear gauge", and `lem:linear-gauge`.
The increment of `upsilon` in the exponent is quadratic in the small fields. Apply
Cauchy's Lipschitz estimate to the whole increment, first in the exponent, then in
the residual field. This retains the extra factor of the scale ratio when comparing
first differences with those at the centre.

## Main definitions

`upsilonDiff` records a difference of the logarithmic correction in the linear gauge.

## Main statements

`norm_upsilonDiff_scaled` gives the difference estimate in scale units.
-/

@[expose] public section

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RelativeAverage

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The increment in the logarithm of a gauged bond when the exponent increases by
`w` and the residual field by `v` (Core `lem:cell-smooth`, "The linear gauge"). -/
def upsilonDiff (y c b w v : Mat) : Mat := upsilon (y + w) c (b + v) - upsilon y c b

variable {y c b w v v₀ : Matrix (Fin N) (Fin N) ℂ} {ε σ : ℝ}

/-- The two contributions to the first difference in Core `eq:linear-gauge`. -/
theorem norm_upsilonDiff_le (hy : ‖y‖ ≤ 1 / 256) (hw : ‖w‖ ≤ 1 / 256)
    (hc : ‖c‖ ≤ 1 / 256) (hb : ‖b‖ ≤ 1 / 256) (hv : ‖v‖ ≤ 1 / 256) :
    ‖upsilonDiff y c b w v‖ ≤ 32 * ‖v‖ + 8192 * ‖w‖ * max ‖c‖ ‖b‖ := by
  have h₁ := norm_upsilon_sub_le (y := y + w) (c := c) (β := b + v) (β' := b)
    ((norm_add_le _ _).trans_lt (by linarith)) (by linarith)
    ((norm_add_le _ _).trans (by linarith)) (by linarith)
  rw [add_sub_cancel_left] at h₁
  have h₂ := norm_upsilon_add_sub_le (y := y) (w := w) (c := c) (β := b)
    (by linarith) (by linarith) (by linarith) (by linarith)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (upsilon (y + w) c b) _).trans
    (add_le_add (by norm_num at h₁; exact h₁) (by norm_num at h₂; exact h₂))

private theorem differentiableAt_upsilonDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y B : E → Mat} {p : E} (hY : DifferentiableAt ℂ Y p) (hB : DifferentiableAt ℂ B p)
    (hy : ‖Y p‖ ≤ 1 / 256) (hw : ‖w‖ ≤ 1 / 256) (hc : ‖c‖ ≤ 1 / 256)
    (hb : ‖B p‖ ≤ 1 / 256) (hv : ‖v‖ ≤ 1 / 256) :
    DifferentiableAt ℂ (fun q ↦ upsilonDiff (Y q) c (B q) w v) p := by
  exact (differentiableAt_upsilon (hY.add_const w) (differentiableAt_const c)
    (hB.add_const v) ((norm_add_le _ _).trans (by linarith)) (by linarith)
    ((norm_add_le _ _).trans (by linarith))).sub
    (differentiableAt_upsilon hY (differentiableAt_const c) hB
      (by linarith) (by linarith) (by linarith))

/-- Variation of the first difference from its value at the centre in Core
`lem:cell-smooth`. The scales are `ε = a₀ h t / aⱼ` and `σ = (a₀ / aⱼ)² h² t`.
The factor `σ` in front of the exponent variation is needed uniformly in the mesh. -/
theorem norm_upsilonDiff_sub_le (he : ε ≤ 1 / 1024) (hs : σ ≤ ε) (hes : ε ^ 2 ≤ σ)
    (hy : ‖y‖ ≤ 1 / 512) (hc : ‖c‖ ≤ ε) (hb : ‖b‖ ≤ 2 * ε) (hw : ‖w‖ ≤ ε)
    (hv : ‖v‖ ≤ σ) (hv₀ : ‖v₀‖ ≤ σ) :
    ‖upsilonDiff y c b w v - upsilonDiff 0 c 0 w v₀‖ ≤
      2 ^ 24 * σ * ‖y‖ + 2 ^ 15 * ε * ‖b‖ + 32 * ‖v - v₀‖ := by
  have hp := (norm_nonneg _).trans hc
  have hw' : ‖w‖ ≤ 1 / 256 := by linarith
  have hc' : ‖c‖ ≤ 1 / 256 := by linarith
  have hb' : ‖b‖ ≤ 1 / 256 := by linarith
  have hv' : ‖v‖ ≤ 1 / 256 := by linarith
  have hz : ‖(0 : Mat)‖ ≤ 1 / 256 := by norm_num
  have h₁ := lip_half_ball (f := fun p ↦ upsilonDiff p c b w v)
    (R := 1 / 256) (K := 2 ^ 15 * σ) (by norm_num)
    (fun p h ↦ (differentiableAt_upsilonDiff differentiableAt_id (differentiableAt_const b)
      (mem_ball_zero_iff.mp h).le hw' hc' hb' hv').differentiableWithinAt)
    (fun p h ↦ by
      refine (norm_upsilonDiff_le (mem_ball_zero_iff.mp h).le hw' hc' hb' hv').trans ?_
      have hm : max ‖c‖ ‖b‖ ≤ 2 * ε := max_le (by linarith) hb
      have hmul := mul_le_mul hw hm (by positivity) hp
      nlinarith only [hv, hmul, hes, sq_nonneg ε])
    (x := y) (y := 0) (by linarith) (by norm_num)
  have h₂ := lip_half_ball (f := fun p ↦ upsilonDiff 0 c p w v)
    (R := 1 / 256) (K := 64 * ε) (by norm_num)
    (fun p h ↦ (differentiableAt_upsilonDiff (differentiableAt_const 0) differentiableAt_id
      hz hw' hc' (mem_ball_zero_iff.mp h).le hv').differentiableWithinAt)
    (fun p h ↦ by
      have h' := (mem_ball_zero_iff.mp h).le
      refine (norm_upsilonDiff_le hz hw' hc' h' hv').trans ?_
      have hmul := mul_le_mul hw (max_le hc' h') (by positivity) hp
      linarith only [hmul, hv, hs])
    (x := b) (y := 0) (by linarith) (by norm_num)
  rw [sub_zero] at h₁ h₂
  have h₃ : ‖upsilonDiff 0 c 0 w v - upsilonDiff 0 c 0 w v₀‖ ≤ 32 * ‖v - v₀‖ := by
    simp only [upsilonDiff, zero_add, sub_sub_sub_cancel_right]
    exact (norm_upsilon_sub_le (by linarith) (by linarith) (by linarith)
      (by linarith)).trans_eq (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (upsilonDiff 0 c 0 w v) _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (upsilonDiff 0 c b w v) _).trans ?_) h₃)
  linarith only [h₁, h₂]

variable {l h t r H : ℝ}

private theorem scaled_small (hl : 1 ≤ l) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : h * t ≤ 1 / 1024) :
    h * t / l ≤ 1 / 1024 ∧ h ^ 2 * t / l ^ 2 ≤ h * t / l ∧
      (h * t / l) ^ 2 ≤ h ^ 2 * t / l ^ 2 := by
  have hl' := zero_lt_one.trans_le hl
  have h₀ := hh.1
  have ht₀ := ht.1
  refine ⟨(div_le_self (by positivity) hl).trans he, ?_, ?_⟩
  · exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_of_le_one h₀ hh.2 (show (2 : ℕ) ≠ 0 by decide)) ht₀)
      hl' (le_self_pow₀ hl (by decide))
  · rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one ht₀ ht.2 (by decide)) (by positivity)) (by positivity)

/-- Core `lem:cell-smooth`, "The linear gauge", in units `l = aⱼ / a₀`. The bounds
are for the residual field, a first difference, and its variation from the centre.
The last estimate takes `H` from (S2). -/
theorem norm_upsilonDiff_scaled (hl : 1 ≤ l) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : h * t ≤ 1 / 1024) (hr : 0 ≤ r)
    (hy : ‖y‖ ≤ r * (h * t)) (hy' : ‖y‖ ≤ 1 / 512)
    (hc : l * ‖c‖ ≤ h * t) (hw : l * ‖w‖ ≤ h * t)
    (hb : l * ‖b‖ ≤ 2 * (h * t)) (hb' : l * ‖b‖ ≤ r * (h ^ 2 * t))
    (hv : l ^ 2 * ‖v‖ ≤ h ^ 2 * t) (hv₀ : l ^ 2 * ‖v₀‖ ≤ h ^ 2 * t)
    (hd : l ^ 2 * ‖v - v₀‖ ≤ H) :
    l * ‖upsilon y c b‖ ≤ 4128 * r * h ^ 2 * t ∧
    l ^ 2 * ‖upsilonDiff y c b w v‖ ≤ 16416 * h ^ 2 * t ∧
    l ^ 2 * ‖upsilonDiff y c b w v - upsilonDiff 0 c 0 w v₀‖ ≤
      32 * H + 16809984 * r * h ^ 3 * t := by
  have hl' := zero_lt_one.trans_le hl
  have hh₀ := hh.1
  have ht₀ := ht.1
  obtain ⟨hp, hq, hs⟩ := scaled_small hl hh ht he
  have hc' := (le_div_iff₀' hl').2 hc
  have hw' := (le_div_iff₀' hl').2 hw
  have hb₁ := (le_div_iff₀' hl').2 hb
  rw [mul_div_assoc] at hb₁
  have hv' := (le_div_iff₀' (sq_pos_of_pos hl')).2 hv
  have ht₂ := pow_le_of_le_one ht₀ ht.2 (show (2 : ℕ) ≠ 0 by decide)
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := norm_upsilon_zero_le (y := y) (c := c) (by linarith) (by linarith)
    have h₂ := norm_upsilon_sub_le (y := y) (c := c) (β := b) (β' := 0)
      (by linarith) (by linarith) (by linarith) (by norm_num)
    rw [sub_zero] at h₂
    have h₃ := (norm_le_norm_sub_add (upsilon y c b) (upsilon y c 0)).trans (add_le_add h₂ h₁)
    refine (mul_le_mul_of_nonneg_left h₃ hl'.le).trans ?_
    have h₄ := mul_le_mul hy hc (by positivity) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ r * h ^ 2 by positivity)
    linarith only [h₄, h₅, hb']
  · have h₁ := norm_upsilonDiff_le (y := y) (c := c) (b := b) (w := w) (v := v)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg l)).trans ?_
    have h₂ : l * max ‖c‖ ‖b‖ ≤ 2 * (h * t) := by
      rw [mul_max_of_nonneg _ _ hl'.le]
      exact max_le (hc.trans (by linarith [show 0 ≤ h * t by positivity])) hb
    have h₃ := mul_le_mul hw h₂ (by positivity) (by positivity)
    have h₄ := mul_le_mul_of_nonneg_left ht₂ (sq_nonneg h)
    linarith only [hv, h₃, h₄]
  · have h₁ := norm_upsilonDiff_sub_le hp hq hs hy' hc' hb₁ hw' hv'
      ((le_div_iff₀' (sq_pos_of_pos hl')).2 hv₀)
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg l)).trans ?_
    have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ h ^ 2 * t by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hb' (show 0 ≤ h * t by positivity)
    have h₄ := mul_le_mul_of_nonneg_left ht₂ (show 0 ≤ r * h ^ 3 by positivity)
    have eq : l ^ 2 * (2 ^ 24 * (h ^ 2 * t / l ^ 2) * ‖y‖ +
        2 ^ 15 * (h * t / l) * ‖b‖ + 32 * ‖v - v₀‖) =
        2 ^ 24 * (h ^ 2 * t) * ‖y‖ + 2 ^ 15 * (h * t) * (l * ‖b‖) +
        32 * (l ^ 2 * ‖v - v₀‖) := by field_simp
    rw [eq]
    linarith only [h₂, h₃, h₄, hd]

end CoreLean.WilsonLoop
