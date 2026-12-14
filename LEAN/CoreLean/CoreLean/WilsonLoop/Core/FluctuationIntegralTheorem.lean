import CoreLean.WilsonLoop.Core.MeanIntegral
import CoreLean.WilsonLoop.Core.VacuumActivityBound

/-!
# The fluctuation integral — `thm:fluctuation-integral` and `cor:step-kp` for data

The Core's `thm:fluctuation-integral` (`Continuum Limit Drafts/BALABAN_CORE.tex`) writes the
fluctuation integral of a step as a polymer sum, `eq:fluctuation-polymers` (i), bounds its
activities by `|𝖧(Z)| ≤ C₁₁ ε^f e^{-(1 + δ_L) κ d_{n+1}(Z)}`, `δ_L = 1/10`, at the background and
at the pairs of the space of (ii) (iii), and writes the logarithm of the integral as the sum of
the functions `𝖤(X)` of `eq:polymer-logarithm`, `|𝖤(X)| ≤ C₇ C₁₁ ε^f e^{-κ d_{n+1}(X)}`.  Its
proof verifies the hypotheses of `lem:activity-term`, `lem:fluctuation-identity` and
`lem:activity-sum` for the data of the step and deduces (i), (iii) and the last statement; the
Core states these lemmata for any data of a fluctuation integral (`def:fluctuation-data`: "we
state them for data of this kind").  This file proves the theorem for such data: under the
conditions of the theorem on the threshold, the constant `ε_H` of `lem:activity-sum` is at most
`C_H ε^f` (`eq:step-activity-constant`), and (i), (iii) and the last statement follow from the
existing lemmata.  It also proves `cor:step-kp` for such data.

## Main definitions

* `stepActivityConstant`, `fluctuationConstant`: the numbers `C_H` and `C₁₁` of the proof of
  `thm:fluctuation-integral`, for data with `ε_V ≤ C_V ε^f`.
* `IsFluctuationThreshold`: the conditions of the theorem on the threshold `ε^f`:
  `ε_V ≤ C_V ε^f`, `C₁₁ ε^f ≤ c₇ e^{-3(1 + δ_L)κ}` and `e^{-t²/C₁₁} ≤ ε^f`.
* `IsFluctuationIntegralSetting`: the setting of the theorem for data: that of
  `lem:fluctuation-identity` and of `lem:activity-sum`, with the conditions on the threshold.

## Main statements

* `IsFluctuationThreshold.activitySumConstant_le`, `two_pow_eleven_mul_activitySumConstant_le`:
  **`eq:step-activity-constant`**, `ε_H ≤ C_H ε^f` and `2¹¹ ε_H ≤ C₁₁ ε^f ≤ 1`;
  `IsFluctuationThreshold.two_mul_mul_pow_le`: the third condition of `eq:activity-conditions`.
* `IsActivityTermConstants.norm_activity_paramTerm_le_fluctuationConstant` and
  `IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le_fluctuationConstant`:
  **(iii)**, at the background and at the operators of a quadruple of the case (b).
* `IsFluctuationIntegralSetting.integral_eq_polymerSum`: **(i)**;
  `IsFluctuationIntegralSetting.norm_activity_le`, `differentiableOn_activity`: (iii) and the
  holomorphy in `λ`; `IsFluctuationIntegralSetting.fluctuation_integral_logarithm`,
  `differentiableOn_polymerLog`: **the last statement**;
  `IsFluctuationIntegralSetting.fluctuation_integral`: the theorem.
* `IsFluctuationIntegralSetting.kappaVac_le`, `isVacuumBounded_vacuumActivity`,
  `vacuumIntegral_ne_zero`, `inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct`, and
  `IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le_exp`: **`cor:step-kp`**.

## Implementation notes

* **Data, not the step.**  The theorem is stated for data of a fluctuation integral in the setting
  of `lem:fluctuation-identity` (`IsFluctuationIdentitySetting`, abstract operators) and of
  `lem:activity-sum`, with `ε_V ≤ C_V ε^f`.  The Core's step "The data" (the potentials of
  `prop:localised-action` are such data, with `C_V = C₁₀(κ, 𝗆) M^q`, the threshold `t = ε^f/g`
  and no parameters) and the parts of (ii) about the pairs of the spaces `𝔘^c_{n+1}` (a function of
  the pair, holomorphy in the pair, gauge invariance, independence of `Λ`) need
  `prop:localised-action`, which is not formalised.  The abstract counterpart of (ii) is the
  holomorphy in the parameters `λ ∈ 𝓛` and the bound (iii) at the operators of a quadruple of the
  case (b) (`IsActivityOperatorsOn`).
* **The threshold.**  The Core asks `e^{-(ε^f/g)²/C₁₁} ≤ ε^f` with `t = ε^f/g`; for data the
  condition is `e^{-t²/C₁₁} ≤ ε^f` in the threshold `t` of the data, which for `t = ε^f/g` is the
  Core's.
* **The numbers.**  `C_H = ε_H(0)|_{ε_V = C_V} + 1`, the first term of `eq:activity-sum-constant`
  with `C_V` in the place of `ε_V`, plus one, which is the Core's
  `4L⁴(2^{6·2¹⁰} + 1)(1 + 2¹²M⁴) e^{19κ + 2⁹ + α₄} C₁₀ M^{q+8}/c_A + 1` for `C_V = C₁₀ M^q`
  (`stepActivityConstant_eq`).  The conditions on `M` of `eq:activity-conditions` and the choice
  `M ≥ M'(κ)` are fields of `IsActivitySetting`, as in `lem:activity-term`; the third,
  `2 ε_V M⁸ ≤ c_A`, follows from the conditions on the threshold
  (`IsFluctuationThreshold.two_mul_mul_pow_le`), as in the Core's proof.
* **`X_sup`.**  The data of the theorem have no marked factors and `𝒳 = 1` (`[IsEmpty 𝔊]`,
  `m () = 1`); the bounds of (iii) at any data carry the bound `X_sup` of the setting.

## References

* Core, `thm:fluctuation-integral` and its proof, `eq:step-activity-constant`,
  `eq:fluctuation-polymers`, `cor:step-kp`, `lem:activity-sum`, `eq:activity-sum-constant`,
  `lem:fluctuation-identity`, `thm:polymer-logarithm`, `lem:marked-expansion`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

/-! ### The numbers `C_H` and `C₁₁` -/

/-- **`c₇ < 1`** (Core, `thm:polymer-logarithm`: `c₇ = (9 e^{2⁹} c_dom)⁻¹`, `c_dom ≥ 1`). -/
theorem PolymerGrid.c7_lt_one : c7 < 1 := by
  have he : 1 ≤ Real.exp (2 ^ 9) := Real.one_le_exp (by positivity)
  exact inv_lt_one_of_one_lt₀ (by nlinarith [one_le_D7])

/-- **The number `C_H`** (Core, the proof of `thm:fluctuation-integral`, "The numbers"), for data
with `ε_V ≤ C_V ε^f`: the first term of `ε_H` (`eq:activity-sum-constant`, `activitySumConstant`
at `w = 0`) with `C_V` in the place of `ε_V`, plus one.  For the step, `C_V = C₁₀(κ, 𝗆) M^q`. -/
def stepActivityConstant (L M κ E₀ CV cA : ℝ) : ℝ :=
  activitySumConstant 377 L M κ E₀ CV cA 0 + 1

/-- **`C_H` is the Core's number**:
`4L⁴(2^{6·2¹⁰} + 1)(1 + 2¹²M⁴) e^{19κ + 2⁹ + α₄} M⁸ C_V/c_A + 1`, `α₄ = c_A E₀ M⁻⁸`. -/
theorem stepActivityConstant_eq (L M κ E₀ CV cA : ℝ) :
    stepActivityConstant L M κ E₀ CV cA =
      4 * L ^ 4 * D7 * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9 + cA * E₀ / M ^ 8) *
        (M ^ 8 * CV / cA) + 1 := by
  rw [stepActivityConstant, activitySumConstant_eq, mul_zero, add_zero]

/-- **The number `C₁₁`** (Core, the proof of `thm:fluctuation-integral`, "The numbers"):
`max(2¹¹ C_H, 16M⁴/c_A, 8(LM)⁴ e^{377κ + 32})`. -/
def fluctuationConstant (L M κ E₀ CV cA : ℝ) : ℝ :=
  max (2 ^ 11 * stepActivityConstant L M κ E₀ CV cA)
    (max (16 * M ^ 4 / cA) (8 * (L * M) ^ 4 * Real.exp (377 * κ + 32)))

section Constants

variable {L M κ E₀ CV cA : ℝ}

/-- `2¹¹ C_H ≤ C₁₁`. -/
theorem two_pow_eleven_mul_stepActivityConstant_le_fluctuationConstant :
    2 ^ 11 * stepActivityConstant L M κ E₀ CV cA ≤ fluctuationConstant L M κ E₀ CV cA :=
  le_max_left ..

/-- `16M⁴/c_A ≤ C₁₁`. -/
theorem sixteen_mul_pow_div_le_fluctuationConstant :
    16 * M ^ 4 / cA ≤ fluctuationConstant L M κ E₀ CV cA :=
  (le_max_left ..).trans (le_max_right ..)

/-- `8(LM)⁴ e^{377κ + 32} ≤ C₁₁`. -/
theorem eight_mul_pow_mul_exp_le_fluctuationConstant :
    8 * (L * M) ^ 4 * Real.exp (377 * κ + 32) ≤ fluctuationConstant L M κ E₀ CV cA :=
  (le_max_right ..).trans (le_max_right ..)

/-- `C₁₁ > 0`, from `C₁₁ ≥ 16M⁴/c_A`. -/
theorem fluctuationConstant_pos (hM : 0 < M) (hcA : 0 < cA) :
    0 < fluctuationConstant L M κ E₀ CV cA :=
  (by positivity : (0 : ℝ) < 16 * M ^ 4 / cA).trans_le sixteen_mul_pow_div_le_fluctuationConstant

end Constants

/-! ### The conditions on the threshold and `eq:step-activity-constant` -/

/-- **The conditions of `thm:fluctuation-integral` on the threshold** (Core), for data of a
fluctuation integral with the constants `(κ, E₀, ε_V)` and the threshold `t`, on grids of ratio
`L`, with cubes of side `M`, and the number `c_A` of `lem:activity-term`: `ε^f > 0`,
`ε_V ≤ C_V ε^f` (the Core's `ε_V = C₁₀(κ, 𝗆) ε^f M^q`), `C₁₁ ε^f ≤ c₇ e^{-3(1 + δ_L)κ}` with
`δ_L = 1/10`, and `e^{-t²/C₁₁} ≤ ε^f` (the Core's `e^{-(ε^f/g)²/C₁₁} ≤ ε^f` for `t = ε^f/g`). -/
structure IsFluctuationThreshold (L M κ E₀ CV cA εV t εf : ℝ) : Prop where
  /-- `ε^f > 0`. -/
  εf_pos : 0 < εf
  /-- `ε_V ≤ C_V ε^f`. -/
  εV_le : εV ≤ CV * εf
  /-- `C₁₁ ε^f ≤ c₇ e^{-3(1 + δ_L)κ}`. -/
  le_c7 : fluctuationConstant L M κ E₀ CV cA * εf ≤ c7 * Real.exp (-3 * (11 / 10 * κ))
  /-- `e^{-t²/C₁₁} ≤ ε^f`. -/
  exp_le : Real.exp (-(t ^ 2 / fluctuationConstant L M κ E₀ CV cA)) ≤ εf

namespace IsFluctuationThreshold

variable {L M κ E₀ CV cA εV t εf : ℝ} (h : IsFluctuationThreshold L M κ E₀ CV cA εV t εf)
include h

/-- `C₁₁ ε^f ≤ 1` (Core, the proof of `thm:fluctuation-integral`: "since `c₇ < 1`"). -/
theorem fluctuationConstant_mul_le_one (hκ : 0 ≤ κ) : fluctuationConstant L M κ E₀ CV cA * εf ≤ 1 :=
  h.le_c7.trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith))
    c7_pos.le).trans (by rw [mul_one]; exact PolymerGrid.c7_lt_one.le)

/-- **The weight of the cut-offs is at most `(ε^f)²`** (Core, the proof of
`thm:fluctuation-integral`: `½γ₂r² ≥ 2t²/C₁₁` by `C₁₁ ≥ 16M⁴/c_A`, so that
`e^{-½γ₂r²} ≤ (e^{-t²/C₁₁})² ≤ (ε^f)²`). -/
theorem cutoffWeight_le_sq (hM : 0 < M) (hcA : 0 < cA) : cutoffWeight cA M t ≤ εf ^ 2 := by
  set C := fluctuationConstant L M κ E₀ CV cA
  have hC : 0 < C := fluctuationConstant_pos hM hcA
  have h16 : 16 * M ^ 4 / cA ≤ C := sixteen_mul_pow_div_le_fluctuationConstant
  have hr : 2 * (t ^ 2 / C) ≤ 1 / 2 * (cA / M ^ 4) * (t / 2) ^ 2 := by
    have hM4 : 0 < M ^ 4 := by positivity
    rw [div_le_iff₀ hcA] at h16
    rw [mul_div_assoc', div_le_iff₀ hC]
    have : 0 ≤ t ^ 2 := sq_nonneg t
    calc 2 * t ^ 2 = 1 / 8 * t ^ 2 / M ^ 4 * (16 * M ^ 4) := by field_simp; ring
      _ ≤ 1 / 8 * t ^ 2 / M ^ 4 * (C * cA) := by gcongr
      _ = _ := by field_simp; ring
  calc cutoffWeight cA M t ≤ Real.exp (-(t ^ 2 / C)) ^ 2 := by
        rw [cutoffWeight, ← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
    _ ≤ εf ^ 2 := by gcongr; exact h.exp_le

/-- **`ε_H ≤ C_H ε^f`** (Core, `eq:step-activity-constant`): the first term of `ε_H` is linear in
`ε_V ≤ C_V ε^f`, and the second, `8(LM)⁴ e^{377κ + 32} e^{-½γ₂r²}`, is at most
`C₁₁ (ε^f)² ≤ ε^f`. -/
theorem activitySumConstant_le (hM : 0 < M) (hcA : 0 < cA) (hκ : 0 ≤ κ) :
    activitySumConstant 377 L M κ E₀ εV cA (cutoffWeight cA M t) ≤
      stepActivityConstant L M κ E₀ CV cA * εf := by
  set C := fluctuationConstant L M κ E₀ CV cA
  have hεf := h.εf_pos
  have hw := h.cutoffWeight_le_sq hM hcA
  have h8 : 8 * (L * M) ^ 4 * Real.exp (377 * κ + 32) ≤ C :=
    eight_mul_pow_mul_exp_le_fluctuationConstant
  have hC1 := h.fluctuationConstant_mul_le_one hκ
  -- the coefficient of `ε_V` in the first term
  set a := 4 * L ^ 4 * D7 * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9 + cA * E₀ / M ^ 8)
  have ha : 0 ≤ a := by have := D7_pos; positivity
  have hfirst : a * (M ^ 8 * εV / cA) ≤ a * (M ^ 8 * CV / cA) * εf :=
    calc a * (M ^ 8 * εV / cA) ≤ a * (M ^ 8 * (CV * εf) / cA) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h.εV_le (by positivity)) hcA.le) ha
      _ = a * (M ^ 8 * CV / cA) * εf := by ring
  have hsecond : 8 * (L * M) ^ 4 * Real.exp (377 * κ + 32) * cutoffWeight cA M t ≤ εf :=
    calc _ ≤ C * εf ^ 2 := mul_le_mul h8 hw cutoffWeight_pos.le (fluctuationConstant_pos hM hcA).le
      _ = C * εf * εf := by ring
      _ ≤ εf := mul_le_of_le_one_left hεf.le hC1
  rw [activitySumConstant_eq, stepActivityConstant_eq]
  linear_combination hfirst + hsecond

/-- **`2¹¹ ε_H ≤ C₁₁ ε^f`** (Core, `eq:step-activity-constant`, with `C₁₁ ≥ 2¹¹ C_H`). -/
theorem two_pow_eleven_mul_activitySumConstant_le (hM : 0 < M) (hcA : 0 < cA) (hκ : 0 ≤ κ) :
    2 ^ 11 * activitySumConstant 377 L M κ E₀ εV cA (cutoffWeight cA M t) ≤
      fluctuationConstant L M κ E₀ CV cA * εf :=
  calc _ ≤ 2 ^ 11 * (stepActivityConstant L M κ E₀ CV cA * εf) := by
        gcongr; exact h.activitySumConstant_le hM hcA hκ
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          two_pow_eleven_mul_stepActivityConstant_le_fluctuationConstant h.εf_pos.le

/-- **`2⁹ ε_H ≤ 1`**, `eq:activity-sum-conditions` (Core, `eq:step-activity-constant`). -/
theorem two_pow_nine_mul_activitySumConstant_le_one (hM : 0 < M) (hcA : 0 < cA) (hκ : 0 ≤ κ) :
    2 ^ 9 * activitySumConstant 377 L M κ E₀ εV cA (cutoffWeight cA M t) ≤ 1 := by
  have h₁ := h.two_pow_eleven_mul_activitySumConstant_le hM hcA hκ
  have h₂ := h.fluctuationConstant_mul_le_one hκ
  rcases le_total (activitySumConstant 377 L M κ E₀ εV cA (cutoffWeight cA M t)) 0 with h₀ | h₀
  · linarith
  · linarith

/-- **The third condition of `eq:activity-conditions`, `2 ε_V M⁸ ≤ c_A`** (Core, the proof of
`thm:fluctuation-integral`, "The conditions on the threshold": `C_H ≥ 4 C_V M⁸/c_A` and
`2¹¹ C_H ε^f ≤ C₁₁ ε^f ≤ 1`), for `L, M ≥ 1` and `κ, E₀ ≥ 0`. -/
theorem two_mul_mul_pow_le (hL : 1 ≤ L) (hM : 1 ≤ M) (hcA : 0 < cA) (hκ : 0 ≤ κ)
    (hE₀ : 0 ≤ E₀) : 2 * εV * M ^ 8 ≤ cA := by
  have hεf := h.εf_pos
  have hM8 : 0 < M ^ 8 := by positivity
  rcases le_or_gt CV 0 with hCV | hCV
  · -- `ε_V ≤ C_V ε^f ≤ 0`
    have : εV ≤ 0 := h.εV_le.trans (mul_nonpos_of_nonpos_of_nonneg hCV hεf.le)
    nlinarith
  -- `C_H ≥ 4 M⁸ C_V/c_A`, every other factor of its first term being at least one
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hM4 : 1 ≤ 1 + 2 ^ 12 * M ^ 4 := le_add_of_nonneg_right (by positivity)
  have he : 1 ≤ Real.exp (19 * κ + 2 ^ 9 + cA * E₀ / M ^ 8) := Real.one_le_exp (by positivity)
  have hq : 0 ≤ M ^ 8 * CV / cA := by positivity
  have hCH : 4 * (M ^ 8 * CV / cA) ≤ stepActivityConstant L M κ E₀ CV cA := by
    rw [stepActivityConstant_eq]
    have : 1 ≤ L ^ 4 * D7 * (1 + 2 ^ 12 * M ^ 4) * Real.exp (19 * κ + 2 ^ 9 + cA * E₀ / M ^ 8) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hL4 one_le_D7) hM4) he
    nlinarith
  have h11 : 2 ^ 11 * stepActivityConstant L M κ E₀ CV cA * εf ≤ 1 :=
    (mul_le_mul_of_nonneg_right two_pow_eleven_mul_stepActivityConstant_le_fluctuationConstant
      hεf.le).trans (h.fluctuationConstant_mul_le_one hκ)
  -- `2 ε_V M⁸ ≤ 2 C_V ε^f M⁸ ≤ c_A · 2⁻¹¹ ≤ c_A`
  have h4 : 4 * (M ^ 8 * CV / cA) * εf ≤ 1 / 2 ^ 11 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have h4' : 4 * (M ^ 8 * (CV * εf)) ≤ cA / 2 ^ 11 := by
    have : 4 * (M ^ 8 * CV / cA) * εf = 4 * (M ^ 8 * (CV * εf)) / cA := by ring
    rw [this, div_le_iff₀ hcA] at h4
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have : M ^ 8 * εV ≤ M ^ 8 * (CV * εf) := mul_le_mul_of_nonneg_left h.εV_le hM8.le
  nlinarith

/-- **The bound of (iii) from `eq:activity-sum`** (Core, the proof of `thm:fluctuation-integral`,
"(iii)"): `2¹¹ X ε_H e ≤ X C₁₁ ε^f e` for `X, e ≥ 0`, by `2¹¹ ε_H ≤ C₁₁ ε^f`. -/
theorem mul_activitySumConstant_mul_le (hM : 0 < M) (hcA : 0 < cA) (hκ : 0 ≤ κ) {X e : ℝ}
    (hX : 0 ≤ X) (he : 0 ≤ e) :
    2 ^ 11 * X * activitySumConstant 377 L M κ E₀ εV cA (cutoffWeight cA M t) * e ≤
      X * (fluctuationConstant L M κ E₀ CV cA * εf) * e := by
  have := h.two_pow_eleven_mul_activitySumConstant_le hM hcA hκ
  calc _ = X * (2 ^ 11 * activitySumConstant 377 L M κ E₀ εV cA (cutoffWeight cA M t)) * e := by
        ring
    _ ≤ _ := by gcongr

end IsFluctuationThreshold

/-! ### (iii): the bound of the activities -/

/-- `κ ≥ 0` in the setting of `lem:activity-sum`, from `κ ≥ 10κ₂`. -/
theorem IsActivitySumSetting.kappa_nonneg {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁) :
    0 ≤ κ :=
  le_trans (by linarith [kappa2_nonneg]) hA.ten_kappa2_le

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ}

/-- **The setting of `lem:activity-term` with another bound of the marked factors**: if every
value of the product `m` of the marked factors has norm at most `X`, the setting holds with
`X_sup = X`; for the data without marked factors and `m() = 1`, with the Core's `‖𝒳‖_sup = 1`. -/
theorem of_forall_norm_le (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) {X : ℝ}
    (hm : ∀ x, ‖m x‖ ≤ X) : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M X cA CA :=
  { h with norm_marked_le := fun _ _ _ _ ↦ hm _ }

end IsActivitySetting

namespace IsActivityTermConstants

universe u

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup CV εf : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {Z : Finset G.Idx}
  (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
  (hA : IsActivitySumSetting g G K κ κ₁)
  (hT : IsFluctuationThreshold ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA εV t εf)
include hc hS hA hT

/-- **`thm:fluctuation-integral`(iii) at the background, for data** (Core): in the setting of
`lem:activity-term`, without marked factors, and of `lem:activity-sum`, under the conditions of
the theorem on the threshold (`IsFluctuationThreshold`), the activity `𝖧(Z)` of every polymer `Z`
of `π_{n+1}` satisfies `|𝖧(Z)| ≤ X_sup C₁₁ ε^f e^{-(1 + δ_L)κ d_{n+1}(Z)}`, `δ_L = 1/10`; the
Core's `X_sup = 1`.  The proof is the Core's: `lem:activity-sum`(i) in the case (a)
(`norm_activity_paramTerm_le`) and `eq:step-activity-constant`. -/
theorem norm_activity_paramTerm_le_fluctuationConstant
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB) (hZ : Cubes.IsConn Z)
    (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      Xsup * (fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  (hc.norm_activity_paramTerm_le hS hO hA
    (hT.two_pow_nine_mul_activitySumConstant_le_one hS.toActivityConditions.M_pos hS.cA_pos
      hA.kappa_nonneg) hZ hl).trans
    (hT.mul_activitySumConstant_mul_le hS.toActivityConditions.M_pos hS.cA_pos hA.kappa_nonneg
      (hS.Xsup_nonneg hl) (Real.exp_pos _).le)

/-- **`thm:fluctuation-integral`(iii) at a quadruple of the case (b), for data** (Core: "for
`Z ⊂ Λ` on the space of (ii)"): for data given at a quadruple of the case (b) for the polymer `Z`,
with the same constants and threshold (the Core's `prop:localised-action`(ii), (iii)), and the
bounds of the walk expansions for the activity pairs of `Z` only (`IsActivityOperatorsOn`), the
activity `𝖧(Z)` of the case (b) satisfies `|𝖧(Z)| ≤ X_sup C₁₁ ε^f e^{-(1 + δ_L)κ d_{n+1}(Z)}`:
`lem:activity-sum`(i) in the case (b) (`norm_activity_activityRestrict_paramTerm_le`) and
`eq:step-activity-constant`. -/
theorem norm_activity_activityRestrict_paramTerm_le_fluctuationConstant
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB) (hZ : Cubes.IsConn Z)
    (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z‖ ≤
      Xsup * (fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  (hc.norm_activity_activityRestrict_paramTerm_le hS hO hA
    (hT.two_pow_nine_mul_activitySumConstant_le_one hS.toActivityConditions.M_pos hS.cA_pos
      hA.kappa_nonneg) hZ hl).trans
    (hT.mul_activitySumConstant_mul_le hS.toActivityConditions.M_pos hS.cA_pos hA.kappa_nonneg
      (hS.Xsup_nonneg hl) (Real.exp_pos _).le)

/-- **The vacuum bound at a quadruple of the case (b)** (Core, `cor:step-kp`: the activities
"satisfy `eq:vacuum-activity-bound` […] for `Z ⊂ Λ`, at the pairs of the space of (ii)"): if
moreover `C₁₁ ε^f ≤ e^{-5κ}` and `X_sup ≤ 1`, then `|𝖧(Z)| ≤ e^{-5κ} e^{-κ d_{n+1}(Z)}`, by
upstream's `CoreLean.StepKP.kp_bound`. -/
theorem norm_activity_activityRestrict_paramTerm_le_exp
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB) (hZ : Cubes.IsConn Z)
    (hl : l ∈ 𝓛) (hX : Xsup ≤ 1)
    (h5 : fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf ≤
      Real.exp (-5 * κ)) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z‖ ≤
      Real.exp (-5 * κ) * Real.exp (-κ * G.linSize Z) := by
  have hC : 0 ≤ fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf :=
    mul_nonneg (fluctuationConstant_pos hS.toActivityConditions.M_pos hS.cA_pos).le
      hT.εf_pos.le
  have h := hc.norm_activity_activityRestrict_paramTerm_le_fluctuationConstant hS hA hT hO hZ hl
  simp only [neg_mul] at h5 ⊢
  refine CoreLean.StepKP.kp_bound (δL := 1 / 10) hA.kappa_nonneg (by norm_num)
    (CubeGrid.linSize_nonneg Z) (h.trans ?_) h5
  calc _ ≤ 1 * (fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf) *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) := by gcongr
    _ = _ := by ring_nf

end IsActivityTermConstants

/-! ### The setting of the theorem for data -/

section Setting

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {T ι 𝔊 P E' : Type} {E : 𝔊 → Type} [Fintype T] [DecidableEq T] [Fintype ι] [Fintype 𝔊]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The setting of `thm:fluctuation-integral` for data** (Core; the hypotheses which its proof
verifies, "We fix the numbers, verify the hypotheses of Lemmata `lem:activity-term`,
`lem:fluctuation-identity`, and `lem:activity-sum`"): the setting of `lem:fluctuation-identity`
(`IsFluctuationIdentitySetting`: the data on `Λ`, the operators of the walk families at the
background, the numbers `c_A`, `C_A` of `lem:activity-term` and its conditions on `M`), that of
`lem:activity-sum` (`L ≥ 49`, `κ ≥ 10κ₂`, `κ₁ = 4κ`), and the conditions of the theorem on the
threshold `ε^f` (`IsFluctuationThreshold`, with `ε_V ≤ C_V ε^f`). -/
structure IsFluctuationIntegralSetting (c : FibrePairing F W) (γf CB cA CA : ℝ)
    (K : FluctuationGeometry T ι 𝔊 g.Idx) (D : FluctuationData T F P ι 𝔊 E)
    (m : ContinuousMultilinearMap ℂ E E') (ν : Seminorm ℝ F) (𝓛 : Set P)
    (κ E₀ εV t κ₁ δI M Xsup : ℝ)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W)
    (Γ : QuadraticForm ℝ (T → F)) (Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)) (l : P)
    (Λ : Finset G.Idx) (CV εf : ℝ) : Prop
    extends IsFluctuationIdentitySetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ,
      IsActivitySumSetting g G K κ κ₁ where
  /-- The conditions on the threshold. -/
  isFluctuationThreshold :
    IsFluctuationThreshold ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA εV t εf

namespace IsFluctuationIntegralSetting

variable {c : FibrePairing F W} {γf CB cA CA : ℝ} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup CV εf : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {Γ : QuadraticForm ℝ (T → F)} {Tr : PiLp 2 (fun _ : T ↦ F) →L[ℝ] (T → F)} {Λ : Finset G.Idx}

/-! #### The numbers -/

section Numbers

variable {m : ContinuousMultilinearMap ℂ E E'}
  (h : IsFluctuationIntegralSetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ
    CV εf)
include h

/-- `κ₂ ≤ (1 + δ_L)κ`, the hypothesis of `thm:polymer-logarithm` at the rate `(1 + δ_L)κ`. -/
theorem kappa2_le_eleven_tenths_mul : kappa2 ≤ 11 / 10 * κ := by
  linarith [h.ten_kappa2_le, kappa2_nonneg]

/-- `C₁₁ ε^f ≥ 0`. -/
theorem fluctuationConstant_mul_nonneg :
    0 ≤ fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf :=
  mul_nonneg (fluctuationConstant_pos h.toActivityConditions.M_pos h.cA_pos).le
    h.isFluctuationThreshold.εf_pos.le

/-- **`κ ≥ κ_vac`** (Core, `cor:step-kp`), from `κ ≥ 10κ₂`. -/
theorem kappaVac_le : kappaVac ≤ κ :=
  h.toIsActivitySumSetting.kappaVac_le

/-- **`2¹¹ ε_H ≤ e^{-5κ}`** (Core, the proof of `cor:step-kp`), from `2¹¹ ε_H ≤ C₁₁ ε^f`
(`eq:step-activity-constant`) and `C₁₁ ε^f ≤ e^{-5κ}`. -/
theorem two_pow_eleven_mul_activitySumConstant_le_exp
    (h5 : fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf ≤
      Real.exp (-5 * κ)) :
    2 ^ 11 * activitySumConstant 377 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ Real.exp (-5 * κ) :=
  (h.isFluctuationThreshold.two_pow_eleven_mul_activitySumConstant_le
    h.toActivityConditions.M_pos h.cA_pos h.toIsActivitySumSetting.kappa_nonneg).trans h5

end Numbers

/-! #### The data of the theorem: no marked factors -/

section NoMarks

variable [IsEmpty 𝔊] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, BorelSpace (E G)]
  {m : ContinuousMultilinearMap ℂ E ℂ}
  (h : IsFluctuationIntegralSetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ
    CV εf) (hm : ∀ x, m x = 1)
include h hm

/-- **`thm:fluctuation-integral`(i)**, `eq:fluctuation-polymers` (Core): at the background, the
fluctuation integral of the data without marked factors is the polymer sum of the activities
`𝖧(Z)` of the polymers of `π_{n+1}` which meet `Λ` (`lem:fluctuation-identity`(iv),
`IsActivityTermConstants.integral_eq_polymerSum`). -/
theorem integral_eq_polymerSum :
    D.integral m Γ l = Cubes.polymerSum (Cubes.polymersMeeting Λ)
      fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1 :=
  h.isActivityTermConstants.integral_eq_polymerSum h.γf_pos h.toIsActivitySetting h.side_dvd
    h.isProper h.isConnected hm h.toIsBackgroundOperatorsAt h.param_mem h.posDef
    h.not_disjoint_cover_domainCubes h.not_disjoint_cover_endCubes

/-- **`thm:fluctuation-integral`(iii) at the background** (Core): for every parameter `λ ∈ 𝓛` and
every polymer `Z` of `π_{n+1}`, `|𝖧(Z)| ≤ C₁₁ ε^f e^{-(1 + δ_L)κ d_{n+1}(Z)}`, `δ_L = 1/10`. -/
theorem norm_activity_le {l' : P} (hl' : l' ∈ 𝓛) {Z : Finset G.Idx} (hZ : Cubes.IsConn Z) :
    ‖activity g G (D.paramTerm K m c O l' 0) Z‖ ≤
      fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf *
        Real.exp (-(11 / 10 * κ * G.linSize Z)) :=
  (h.isActivityTermConstants.norm_activity_paramTerm_le_fluctuationConstant
    (h.toIsActivitySetting.of_forall_norm_le fun x ↦ by rw [hm, norm_one])
    h.toIsActivitySumSetting h.isFluctuationThreshold h.isBackgroundActivityOperators hZ
    hl').trans_eq (by rw [one_mul])

omit [IsEmpty 𝔊] hm in
/-- **The activities are holomorphic in the parameters** (Core, `thm:fluctuation-integral`(ii) in
the parameters `λ` of the data, from `lem:activity-sum`(i)): `λ ↦ 𝖧(Z)` is holomorphic on `𝓛`. -/
theorem differentiableOn_activity (Z : Finset G.Idx) :
    DifferentiableOn ℂ (fun l' ↦ activity g G (D.paramTerm K m c O l' 0) Z) 𝓛 :=
  h.isActivityTermConstants.differentiableOn_activity_paramTerm h.toIsActivitySetting
    h.isBackgroundActivityOperators Z

open scoped Classical in
/-- **`thm:fluctuation-integral`, the last statement** (Core, "Consequently the logarithm of the
integral is the sum of the functions `𝖤(X)`"): the integral does not vanish; its logarithm `L`,
continued from `0` along the multiples `t𝖧`, `t ∈ [0, 1]`, of the activities, is
`L(1) = Σ_X 𝖤(X)`, the sum over the connected unions `X` of cubes of `π_{n+1}` of the functions
`eq:polymer-logarithm` of the activities of the polymers which meet `Λ`; and
`|𝖤(X)| ≤ C₇ C₁₁ ε^f e^{-κ d_{n+1}(X)}`.  The proof is the Core's: `thm:polymer-logarithm`
(`CubeGrid.polymer_logarithm`) at the rate `(1 + δ_L)κ` with `ε = C₁₁ ε^f`, by (i) and (iii). -/
theorem fluctuation_integral_logarithm :
    D.integral m Γ l ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L s) = Cubes.polymerSum (Cubes.polymersMeeting Λ)
          fun Z ↦ (s : ℂ) * activity g G (D.paramTerm K m c O l 0) Z.1) ∧
        L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1) X) ∧
      ∀ X, ‖Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1) X‖ ≤
        C7 * (fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf) *
          Real.exp (-(κ * G.linSize X)) := by
  obtain ⟨hne, hL, -, -, hbd⟩ := CubeGrid.polymer_logarithm (Cubes.polymersMeeting Λ)
    (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) h.kappa2_le_eleven_tenths_mul
    h.fluctuationConstant_mul_nonneg
    h.isFluctuationThreshold.le_c7 (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1)
    fun Z ↦ (h.norm_activity_le hm h.param_mem (Cubes.isConn_of_mem_polymersMeeting Z.2)).trans_eq
      (by rw [neg_mul])
  refine ⟨h.integral_eq_polymerSum hm ▸ hne, hL, fun X ↦ (hbd X).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (exp_neg_eleven_tenths_sub_kappa2_mul_le h.ten_kappa2_le (CubeGrid.linSize_nonneg X))
    (mul_nonneg C7_pos.le h.fluctuationConstant_mul_nonneg)

/-- **The functions `𝖤(X)` are holomorphic in the parameters** (Core, `thm:fluctuation-integral`,
the last statement with (ii), in the parameters `λ` of the data): `λ ↦ 𝖤(X)` is holomorphic on
`𝓛` (`CubeGrid.polymer_logarithm_holomorphic`, the bound (iii) being uniform on `𝓛`). -/
theorem differentiableOn_polymerLog (X : Finset G.Idx) :
    DifferentiableOn ℂ (fun l' ↦ Cubes.polymerLog (Cubes.polymersMeeting Λ)
      (fun Z ↦ activity g G (D.paramTerm K m c O l' 0) Z.1) X) 𝓛 :=
  (CubeGrid.polymer_logarithm_holomorphic (Cubes.polymersMeeting Λ)
    (fun _ ↦ Cubes.isConn_of_mem_polymersMeeting) h.kappa2_le_eleven_tenths_mul
    h.fluctuationConstant_mul_nonneg
    h.isFluctuationThreshold.le_c7 h.isOpen
    (fun l' Z ↦ activity g G (D.paramTerm K m c O l' 0) Z.1)
    (fun Z ↦ h.differentiableOn_activity Z.1)
    fun _ hl' Z ↦ (h.norm_activity_le hm hl' (Cubes.isConn_of_mem_polymersMeeting Z.2)).trans_eq
      (by rw [neg_mul])).1 X

open scoped Classical in
/-- **`thm:fluctuation-integral`, for data** (Core): in the setting of the theorem for data
(`IsFluctuationIntegralSetting`), without marked factors,
* (i) the fluctuation integral is the polymer sum `eq:fluctuation-polymers` of the activities
  `𝖧(Z)` of the polymers of `π_{n+1}` which meet `Λ`;
* (ii), in the parameters `λ ∈ 𝓛`: the activities are holomorphic in `λ`;
* (iii) `|𝖧(Z)| ≤ C₁₁ ε^f e^{-(1 + δ_L)κ d_{n+1}(Z)}`, `δ_L = 1/10`, for every polymer `Z` and
  every `λ ∈ 𝓛`;
* the last statement: the integral does not vanish, its logarithm is `Σ_X 𝖤(X)`, and
  `|𝖤(X)| ≤ C₇ C₁₁ ε^f e^{-κ d_{n+1}(X)}`, the `𝖤(X)` being holomorphic in `λ`.
The parts of (ii) at the pairs of the spaces `𝔘^c_{n+1}` need the data of the step
(`prop:localised-action`); the bound (iii) at the operators of a quadruple of the case (b) is
`IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le_fluctuationConstant`. -/
theorem fluctuation_integral :
    D.integral m Γ l = Cubes.polymerSum (Cubes.polymersMeeting Λ)
        (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1) ∧
      (∀ Z, DifferentiableOn ℂ (fun l' ↦ activity g G (D.paramTerm K m c O l' 0) Z) 𝓛) ∧
      (∀ l' ∈ 𝓛, ∀ Z, Cubes.IsConn Z → ‖activity g G (D.paramTerm K m c O l' 0) Z‖ ≤
        fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf *
          Real.exp (-(11 / 10 * κ * G.linSize Z))) ∧
      D.integral m Γ l ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L s) = Cubes.polymerSum (Cubes.polymersMeeting Λ)
          fun Z ↦ (s : ℂ) * activity g G (D.paramTerm K m c O l 0) Z.1) ∧
        L 1 = ∑ X ∈ univ.filter Cubes.IsConn, Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1) X) ∧
      (∀ X, ‖Cubes.polymerLog (Cubes.polymersMeeting Λ)
          (fun Z ↦ activity g G (D.paramTerm K m c O l 0) Z.1) X‖ ≤
        C7 * (fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf) *
          Real.exp (-(κ * G.linSize X))) ∧
      ∀ X, DifferentiableOn ℂ (fun l' ↦ Cubes.polymerLog (Cubes.polymersMeeting Λ)
        (fun Z ↦ activity g G (D.paramTerm K m c O l' 0) Z.1) X) 𝓛 :=
  have ⟨hne, hL, hbd⟩ := h.fluctuation_integral_logarithm hm
  ⟨h.integral_eq_polymerSum hm, h.differentiableOn_activity, fun _ hl' _ hZ ↦
    h.norm_activity_le hm hl' hZ, hne, hL, hbd, h.differentiableOn_polymerLog hm⟩

end NoMarks

/-! #### `cor:step-kp`: the data with marked factors added -/

section StepKP

variable [∀ G, FiniteDimensional ℂ (E G)] [∀ G, BorelSpace (E G)]
  {m : ContinuousMultilinearMap ℂ E E'}
  (h : IsFluctuationIntegralSetting c γf CB cA CA K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup O Γ Tr l Λ
    CV εf)
  (h5 : fluctuationConstant ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA * εf ≤ Real.exp (-5 * κ))
include h h5

/-- **The activities satisfy the vacuum bound** (Core, `cor:step-kp`): if `C₁₁ ε^f ≤ e^{-5κ}`, the
activities `𝖧_∅(Z)` of the data without its marked factors (the activities of the theorem) of the
polymers which meet `Λ` satisfy `eq:vacuum-activity-bound`, `|𝖧(Z)| ≤ e^{-5κ} e^{-κ d_{n+1}(Z)}`
(`IsActivityTermConstants.isVacuumBounded_vacuumActivity`).  At the operators of a quadruple of the
case (b) it is `IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le_exp`. -/
theorem isVacuumBounded_vacuumActivity :
    G.IsVacuumBounded κ fun Z : Cubes.polymersMeeting Λ ↦ D.vacuumActivity g G K c O l 0 Z :=
  h.isActivityTermConstants.isVacuumBounded_vacuumActivity h.toIsActivitySetting
    h.isBackgroundActivityOperators h.toIsActivitySumSetting
    (h.two_pow_eleven_mul_activitySumConstant_le_exp h5) h.param_mem
    fun _ ↦ Cubes.isConn_of_mem_polymersMeeting

/-- **`𝖨_∅ ≠ 0`** (Core, `cor:step-kp`: "`lem:marked-expansion` applies"): if `C₁₁ ε^f ≤ e^{-5κ}`,
the fluctuation integral of the data without its marked factors does not vanish. -/
theorem vacuumIntegral_ne_zero : D.vacuumIntegral Γ l ≠ 0 :=
  h.toIsFluctuationIdentitySetting.vacuumIntegral_ne_zero h.kappaVac_le
    (h.isVacuumBounded_vacuumActivity h5)

open scoped Classical in
/-- **`eq:marked-expansion` for the data of the theorem with marked factors added** (Core,
`cor:step-kp`: "`lem:marked-expansion` applies to the data of the theorem with marked factors
added"): if `C₁₁ ε^f ≤ e^{-5κ}`,
`𝖨 / 𝖨_∅ = Σ_𝔐 Q(𝔐) ⊗_{M ∈ 𝔐} e^{-Ψ(M)} 𝖧_{𝔊(M)}(M)` with the tensor products of the marked
factors (`IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct`),
`Ψ(M)` and `Q(𝔐)` formed from the activities `𝖧_∅` of the polymers which meet `Λ`. -/
theorem inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct [CompleteSpace E']
    [DecidableEq 𝔊] :
    (D.vacuumIntegral Γ l)⁻¹ • D.integral m Γ l =
      ∑ 𝔐 with Cubes.IsMarkedFamily (K.markedCover g G) 𝔐,
        Qm (Cubes.polymersMeeting Λ) (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) 𝔐 •
          (ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct m).glueAlong
            (Cubes.marksIn (K.markedCover g G)) 𝔐 fun M ↦
            Complex.exp (-Psi (Cubes.polymersMeeting Λ)
                (fun Z ↦ D.vacuumActivity g G K c O l 0 Z) M) •
              activity g G (D.restrictParamTerm K (Cubes.marksIn (K.markedCover g G) M)
                (PiTensorProduct.tprodL ℂ) c O l 0) M :=
  h.toIsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct
    h.kappaVac_le (h.isVacuumBounded_vacuumActivity h5)

end StepKP

end IsFluctuationIntegralSetting

end Setting

end CoreLean.WilsonLoop
