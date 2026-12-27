module

public import CoreLean.WilsonLoop.Core.ActivitySumBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial

/-!
# The numbers of the fluctuation integral — `C_H`, `C₁₁`, `eq:step-activity-constant`

The arithmetic of the proof of the Core's `thm:fluctuation-integral`
(`Continuum Limit Drafts/BALABAN_CORE.tex`, "The numbers" and "The conditions on the threshold"):
the numbers `C_H` and `C₁₁`, the conditions of the theorem on the threshold `ε^f`, and the bounds
`ε_H ≤ C_H ε^f`, `2¹¹ ε_H ≤ C₁₁ ε^f ≤ 1` (`eq:step-activity-constant`) of the constant `ε_H` of
`lem:activity-sum`, for data of a fluctuation integral with `ε_V ≤ C_V ε^f`.  The conditions of
`eq:activity-conditions` follow: the third from the threshold, and the two on the side `M` of the
cubes for every large `M` (the Core's `M ≥ M'(κ)`).

## Main definitions

* `stepActivityConstant`, `fluctuationConstant`: the numbers `C_H` and `C₁₁`.
* `IsFluctuationThreshold`: the conditions of the theorem on the threshold `ε^f`:
  `ε_V ≤ C_V ε^f`, `C₁₁ ε^f ≤ c₇ e^{-3(1 + δ_L)κ}` and `e^{-t²/C₁₁} ≤ ε^f`, `δ_L = 1/10`.

## Main statements

* `IsFluctuationThreshold.activitySumConstant_le`,
  `IsFluctuationThreshold.two_pow_eleven_mul_activitySumConstant_le`,
  `IsFluctuationThreshold.two_pow_nine_mul_activitySumConstant_le_one`:
  **`eq:step-activity-constant`**.
* `IsFluctuationThreshold.two_mul_mul_pow_le`: the third condition of `eq:activity-conditions`,
  `2 ε_V M⁸ ≤ c_A`.
* `exists_activityConditions_side_affine`: **the number `M'(κ)` is linear in `κ`**: the first two
  conditions of `eq:activity-conditions` hold for every `M ≥ K (1 + κ₁)`, `K ≥ 1` chosen before
  `κ₁`.
* `eventually_activityConditions_side`, `exists_activityConditions_side`: **the number
  `M'(κ)`**: the first two conditions of `eq:activity-conditions` hold for every large `M`.
* `WalkFamilies.exists_blockThr_affine`: the same in the form of upstream's
  `WalkFamilies.exists_blockThr`, `κ₁ = 4κ`.
* `ActivityConditions.of_isFluctuationThreshold`: the conditions of `lem:activity-term` from those
  on `M`, the setting of `lem:activity-sum` and the conditions on the threshold.

## Implementation notes

* **The numbers.**  `C_H = ε_H(0)|_{ε_V = C_V} + 1`, the first term of `eq:activity-sum-constant`
  with `C_V` in the place of `ε_V`, plus one, which is the Core's
  `4L⁴(2^{6·2¹⁰} + 1)(1 + 2¹²M⁴) e^{19κ + 2⁹ + α₄} C₁₀ M^{q+8}/c_A + 1` for `C_V = C₁₀ M^q`
  (`stepActivityConstant_eq`).  `C₁₁` depends on `(L, M, κ, E₀, C_V, c_A)`; the Core's dependence
  on `c'_Γ`, `γ` and `𝗆` enters through `C_V` and the operators.
* **The threshold.**  The Core asks `e^{-(ε^f/g)²/C₁₁} ≤ ε^f` with `t = ε^f/g`; for data the
  condition is `e^{-t²/C₁₁} ≤ ε^f` in the threshold `t` of the data, which for `t = ε^f/g` is the
  Core's.
* **`M'(κ)`.**  The Core takes the least power of `L` above `4/c_A` with the two conditions; here
  the side `M` is real, and the conditions hold for every `M ≥ K (1 + κ₁)`, with `K` chosen before
  `κ₁`.  The condition `M ≥ 4/c_A` only serves the Core's choice of the least power; it is not
  needed for the conditions on every larger `M`.

## References

* Core, the proof of `thm:fluctuation-integral`, `eq:step-activity-constant`,
  `eq:activity-sum-constant`, `eq:activity-conditions`, `lem:activity-term`, `lem:activity-sum`,
  `thm:polymer-logarithm`.
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

/-! ### The numbers `C_H` and `C₁₁` -/

/-- **`c₇ < 1`** (Core, `thm:polymer-logarithm`: `c₇ = (9 e^{2⁹} c_dom)⁻¹`, `c_dom ≥ 1`). -/
theorem _root_.CoreLean.PolymerGrid.c7_lt_one : c7 < 1 := by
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

/-! ### The conditions of `eq:activity-conditions` -/

/-- `κ ≥ 0` in the setting of `lem:activity-sum`, from `κ ≥ 10κ₂`. -/
theorem IsActivitySumSetting.kappa_nonneg {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁) :
    0 ≤ κ :=
  le_trans (by linarith [kappa2_nonneg]) hA.ten_kappa2_le

/-- `L ≥ 1` in the setting of `lem:activity-sum`, from `L ≥ 49`. -/
theorem IsActivitySumSetting.one_le_ratio {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] {g G : CubeGrid n}
    {K : FluctuationGeometry T ι 𝔊 g.Idx} {κ κ₁ : ℝ} (hA : IsActivitySumSetting g G K κ κ₁) :
    (1 : ℝ) ≤ ((G.side / g.side : ℕ) : ℝ) := by
  exact_mod_cast (by have := hA.le_ratio; omega : 1 ≤ G.side / g.side)

/-- **The number `M'(κ)` grows linearly in `κ`** (Core, the proof of `thm:fluctuation-integral`,
"The numbers": `M'(κ)` is the least power of `L` with `M ≥ 4 / c_A`, `δ_I M ≥ 2¹⁷ (4κ + 1)` and
`C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴`): for `δ_I, c_A > 0` and every `C_A` there is `K ≥ 1`
such that every `M ≥ K (1 + κ₁)`, `κ₁ ≥ 0`, has `M ≥ 1`, `δ_I M ≥ 2¹⁷ (κ₁ + 1)` and
`C_A e^{32 (κ₁ + 1)} e^{-c_A M} ≤ c_A M⁻⁴`, by `Real.exists_mul_pow_mul_exp_neg_le_exp_neg`. -/
theorem exists_activityConditions_side_affine {δI cA : ℝ} (hδI : 0 < δI) (hcA : 0 < cA)
    (CA : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ⦃κ₁ : ℝ⦄, 0 ≤ κ₁ → ∀ ⦃M : ℝ⦄, K * (1 + κ₁) ≤ M →
      1 ≤ M ∧ 2 ^ 17 * (κ₁ + 1) ≤ δI * M ∧
        CA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(cA * M)) ≤ cA / M ^ 4 := by
  obtain ⟨K, hK, h⟩ := Real.exists_mul_pow_mul_exp_neg_le_exp_neg (CA / cA) 4 hcA
  refine ⟨max (max (33 * K) (2 ^ 17 / δI)) 1, le_max_right _ _, fun κ₁ hκ₁ M hM ↦ ?_⟩
  have hle {x : ℝ} (hx : x ≤ max (max (33 * K) (2 ^ 17 / δI)) 1) : x * (1 + κ₁) ≤ M :=
    (mul_le_mul_of_nonneg_right hx (by linarith)).trans hM
  have hM1 : 1 ≤ M := (le_mul_of_one_le_right zero_le_one (by linarith)).trans
    (hle (le_max_right _ _))
  refine ⟨hM1, ?_, ?_⟩
  · have h₁ := hle ((le_max_right _ _).trans (le_max_left _ _))
    rw [div_mul_eq_mul_div, div_le_iff₀ hδI] at h₁
    linarith
  · have h₂ := h (by positivity : (0 : ℝ) ≤ 32 * (κ₁ + 1))
      (by nlinarith [hle ((le_max_left _ _).trans (le_max_left _ _))])
    rw [le_div_iff₀ (by positivity)]
    have e : CA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(cA * M)) * M ^ 4 =
        cA * Real.exp (32 * (κ₁ + 1)) * (CA / cA * M ^ 4 * Real.exp (-(cA * M))) := by
      field_simp
    rw [e]
    calc _ ≤ cA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(32 * (κ₁ + 1))) := by gcongr
      _ = cA := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The number `M'(κ)`, eventually** (Core, the proof of `thm:fluctuation-integral`, "The
numbers": "the first two conditions of `eq:activity-conditions` hold for every `M ≥ M'`"): for
`δ_I, c_A > 0` and any `κ₁`, `C_A`, every large `M` has `M ≥ 1`, `δ_I M ≥ 2¹⁷(κ₁ + 1)` and
`C_A e^{32(κ₁+1)} e^{-c_A M} ≤ c_A M⁻⁴` (`exists_activityConditions_side_affine` at
`max {κ₁, 0}` and `max {C_A, 0}`). -/
theorem eventually_activityConditions_side {δI cA CA κ₁ : ℝ} (hδI : 0 < δI) (hcA : 0 < cA) :
    ∀ᶠ M in atTop, 1 ≤ M ∧ 2 ^ 17 * (κ₁ + 1) ≤ δI * M ∧
      CA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(cA * M)) ≤ cA / M ^ 4 := by
  obtain ⟨K, -, h⟩ := exists_activityConditions_side_affine hδI hcA (max CA 0)
  filter_upwards [eventually_ge_atTop (K * (1 + max κ₁ 0))] with M hM
  obtain ⟨hM1, h₁, h₂⟩ := h (le_max_right κ₁ 0) hM
  have hκ := le_max_left κ₁ 0
  refine ⟨hM1, by linarith, le_trans ?_ h₂⟩
  gcongr
  exact le_max_left CA 0

/-- **The number `M'(κ)`** (Core, the proof of `thm:fluctuation-integral`, "The numbers"): for
`δ_I, c_A > 0` and any `κ₁`, `C_A` there is `M'` such that every `M ≥ M'` has `M ≥ 1` and the
first two conditions of `eq:activity-conditions`. -/
theorem exists_activityConditions_side {δI cA CA κ₁ : ℝ} (hδI : 0 < δI) (hcA : 0 < cA) :
    ∃ M', ∀ M ≥ M', 1 ≤ M ∧ 2 ^ 17 * (κ₁ + 1) ≤ δI * M ∧
      CA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(cA * M)) ≤ cA / M ^ 4 :=
  eventually_atTop.1 (eventually_activityConditions_side hδI hcA)

/-- **The conditions of `lem:activity-term` in the setting of `thm:fluctuation-integral`** (Core,
the proof of the theorem: "the first two conditions of `eq:activity-conditions` hold for every
`M ≥ M'`", and the third follows from the conditions on the threshold): in the setting of
`lem:activity-sum` (which gives `κ ≥ κ₂`, `κ₁ = 4κ ≥ 1` and `L ≥ 1`), for `E₀ ≥ 0`, `c_A > 0` and
the conditions on the threshold, the two conditions on the side `M ≥ 1`
(`exists_activityConditions_side`) give `ActivityConditions`; its field `2 ε_V M⁸ ≤ c_A` is
`IsFluctuationThreshold.two_mul_mul_pow_le`. -/
theorem ActivityConditions.of_isFluctuationThreshold {T ι 𝔊 : Type*} {n : ℕ} [NeZero n]
    {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {κ κ₁ δI M E₀ CV εV t εf cA CA : ℝ} (hA : IsActivitySumSetting g G K κ κ₁)
    (hT : IsFluctuationThreshold ((G.side / g.side : ℕ) : ℝ) M κ E₀ CV cA εV t εf)
    (hE₀ : 0 ≤ E₀) (hcA : 0 < cA) (hM : 1 ≤ M) (hδI : 2 ^ 17 * (κ₁ + 1) ≤ δI * M)
    (hexp : CA * Real.exp (32 * (κ₁ + 1)) * Real.exp (-(cA * M)) ≤ cA / M ^ 4) :
    ActivityConditions κ κ₁ δI M εV cA CA where
  one_le_M := hM
  kappa2_le := le_trans (by linarith [kappa2_nonneg]) hA.ten_kappa2_le
  one_le_κ₁ := by
    rw [hA.κ₁_eq]
    linarith [hA.ten_kappa2_le, PolymerGrid.two_pow_ten_le_kappa2]
  le_δI_mul := hδI
  exp_le := hexp
  εV_le := hT.two_mul_mul_pow_le hA.one_le_ratio hM hcA hA.kappa_nonneg hE₀

end CoreLean.WilsonLoop

namespace CoreLean.WalkFamilies

/-- **The block size `M'(κ)` grows linearly in `κ`**, in the form of upstream's `exists_blockThr`
(Core, the proof of `thm:fluctuation-integral`, "The numbers"): for `c_A, δ > 0` and every `C_A`
there is `K ≥ 1` such that every `M ≥ K (1 + κ)`, `κ ≥ 0`, satisfies `2¹⁷ (4κ + 1) ≤ δ M` and
`C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴`: `WilsonLoop.exists_activityConditions_side_affine` at
`κ₁ = 4κ`. -/
theorem exists_blockThr_affine {cA δ : ℝ} (hcA : 0 < cA) (hδ : 0 < δ) (CA : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ⦃κ : ℝ⦄, 0 ≤ κ → ∀ ⦃M : ℝ⦄, K * (1 + κ) ≤ M →
      2 ^ 17 * (4 * κ + 1) ≤ δ * M ∧
        CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * M) ≤ cA * (M ^ (4 : ℕ))⁻¹ := by
  obtain ⟨K, hK, h⟩ := WilsonLoop.exists_activityConditions_side_affine hδ hcA CA
  refine ⟨4 * K, by linarith, fun κ hκ M hM ↦ ?_⟩
  obtain ⟨-, h₁, h₂⟩ := h (by positivity : 0 ≤ 4 * κ) (by nlinarith)
  exact ⟨h₁, by rwa [neg_mul, ← div_eq_mul_inv]⟩

end CoreLean.WalkFamilies
