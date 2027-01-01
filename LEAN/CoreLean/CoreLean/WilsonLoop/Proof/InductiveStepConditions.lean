module

public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.LocalisationRun

/-!
# The conditions of the inductive step — [WL] `eq:expansion-condition`, `eq:count-conditions`

The proof of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`)
`thm:inductive-step` assumes, at the step `n`, conditions on the constants and on the numbers of
the step which hold "for `γ` small" or by the choice of the constants (`app:conditions`).  This
file names them, one per displayed condition, with the numbers of the step which they read, and
shows that they hold in the order of choices of [WL] `app:constants`: the rate `κ₁` of the
localisation parameters large after the reserve `ν`, the rate `κ` and `L`, and then `γ` small.

## Main definitions

* `ParameterConstants.ChainRunSetting.moveFieldBound`: the bound `b_n = 2 c₀ r_y ϑ_n` of the field
  `B'` of a fluctuation on the support of the step (`sec:localisation-expansion`).
* `ParameterConstants.ChainRunSetting.localisedFieldBound`: the bound `h_n = 5 C_𝐇 b_n` of the five
  numbers of the field `𝐇(s, B')` (`eq:localised-h-size`).
* `ParameterConstants.ChainRunSetting.ExpansionConditionAt`: the inequality
  `c_𝐉 h_n ≤ ½ min(β, 1) 𝖺_n` of [WL] `eq:expansion-condition` with `c_𝐉 = C₂₂ / c_F`, for a real
  parameter `β`.  The condition of [WL] is its case `β = wlCascadeBeta = 3/80`.
* `ParameterConstants.ChainRunSetting.ExpansionCondition`: its case `β = β_d`, the Hölder exponent
  of the class.
* `markedSizeConstant`, `markedPolymerRate`, `componentRate`: the numbers `c_κ`, `r_κ` of
  `eq:marked-size-constants` and the rate `κ' = κ₁ - 3 - c_κ` of the components.
* `CountConditions`: [WL] `eq:count-conditions`.
* `ParameterConstants.ChainRunSetting.StepConditions`: the conditions of the step `n` of a chain
  run.

## Main statements

* `PreCouplingConstants.eventually_expansionConditionAt`: for every fixed `β > 0` the inequality of
  `eq:expansion-condition` holds at every step of every chain run for small `γ`, since `h_n` is of
  the order `ĝ_n (log ĝ_n⁻²)^{p₀}` and `𝖺_n` of the order `ĝ_n (log ĝ_n⁻²)^{q₀}` with `q₀ > p₀`;
  `PreCouplingConstants.eventually_expansionCondition` is the case `β = β_d`.
* `six_mul_mul_unitConstant_le_blockingThreshold`: the second condition of `eq:count-conditions`
  is a term of `L₀(Λ)` (`app:conditions`, stage 1).
* `eventually_countConditions`: `eq:count-conditions` holds for all large `κ₁`
  (`app:conditions`, stage 3).
* `eventually_stepConditions`: the conditions of the step, for all large `κ₁` (a threshold
  depending on `ν`, `Λ_*`, `L` and `κ` only), then every choice of the later numbers, and then all
  small `γ`.

## Implementation notes

* **The numbers of the Core.**  The constant `C_𝐇 = 4 C₁₉ c₁(½, δ₅) e^{112 κ₁}` is that of the
  numbers of the localisation expansion (`LocalisationNumbers.fieldConst`), and the number
  `C₂₂ ≥ 13` of Core `prop:space-stability` (`spaceStabilityC22 N`) and the log radius `r` of
  the group are parameters: the statements hold for every value fixed before `γ`, so that a
  consumer passes the Core's values and nothing is lost by not pinning them here.  The rate `κ`
  of the terms and the rate `κ₁` of the localisation parameters are parameters as well; [WL]
  fixes `κ` at stage 3 with `κ ≥ 2⁹ (2 + 16 log 2)` (`WLConstantConditions.two_pow_nine_mul_le_κ`)
  and `κ₁` after it.
* **The number `β` of `eq:expansion-condition`** is the constant `3/80` of the layer factors in
  [WL] (`app:conventions`(i), `app:constants`, stage 0).  `ExpansionCondition`, and with it
  `StepConditions`, has the Hölder exponent `β_d` of the class instead.  Neither of the two
  conditions implies the other for all values of the constants, as `β_d ∈ (0, 1)` is free; both
  hold for small `γ`.  The condition with `3/80` is joined to `StepConditions` in
  `Proof/LayerExpansionCondition.lean` (`eventually_stepConditions_and_layerExpansion`), and it is
  the one to use for the moved pairs of `lem:word-expansion`.
* **Conditions still to be named.**  `eq:marked-data-conditions`, the condition
  `b_n ≤ ½ min(ε_H, r_α)` of `prop:marked-size` and the conditions of `lem:group-weight`
  (`4 Λ̄ M c'_π 𝔯_{n+1} ≤ ν`) read numbers of the Core which Lean does not have yet (`C₁₀`, `q`,
  `ε_𝐑`, `ε*_V`, `ε_H`, the constant `c_π` of the representations); they are to be joined to
  `ChainRunSetting.StepConditions` with those numbers.

## References

* [WL] `sec:localisation-expansion`, `eq:localised-h-bound`, `eq:localised-h-size`,
  `eq:expansion-condition`, `eq:marked-size-constants`, `prop:rooted-sums`, `eq:count-conditions`,
  `app:constants`, `app:conditions`.
* Core `prop:space-stability`, `prop:unit-linearising`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The expansion condition -/

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc)

omit [NeZero L] in
/-- **The radius of integration of the step `n` is a threshold of the exponent `p₀`**: with
`ε_n = (A₀/A₁) ϑ_n` and `ϑ_n = (A₁/A₀) A₀ ĝ_n (log ĝ_n⁻²)^{p₀}`, the radius `(r_y/2) ϑ_n` of Core
`thm:step-identity` is `(π/2) C₁₂ A₀ ĝ_n (log ĝ_n⁻²)^{p₀}`
(`TubeSetting.IsRunData.stepRadius_eq`). -/
theorem stepRadius_eq_couplingThreshold (n : ℕ) :
    Z.runData.c.historyTests.stepRadius O n =
      couplingThreshold (Real.pi / 2 * O.C₁₂ * PC.A₀) PC.p₀ (Z.setting.ref n) := by
  have hx := Z.setting.couplingThreshold_ref_pos PC.A₀_pos PC.p₀ n
  rw [Z.isRunData.stepRadius_eq, Z.isRunData.ϑ_eq,
    ENNReal.toReal_ofReal (mul_pos (div_pos PC.A₁_pos PC.A₀_pos) hx).le,
    ← mul_assoc (PC.A₀ / PC.A₁),
    div_mul_div_cancel₀ PC.A₁_pos.ne', div_self PC.A₀_pos.ne', one_mul, ← mul_assoc,
    mul_couplingThreshold]

/-- **The bound `b_n` of the field of a fluctuation** ([WL] `sec:localisation-expansion`, "The
domain of the factors"): `|B'|_∞ ≤ b_n = 2 c₀ r_y ϑ_n` on the support of the test functions of
the step `n`, with `c₀ = 1 + 2 L³ C_ul` (Core `prop:unit-linearising`, `unitConst`, for the log
radius `r` of the group) and `r_y ϑ_n` twice the radius `(r_y/2) ϑ_n` of integration of Core
`thm:step-identity` (`TubeSetting.IsRunData.stepRadius_eq`). -/
def moveFieldBound (r : ℝ) (n : ℕ) : ℝ :=
  2 * (1 + 2 * L ^ 3 * unitConst r L) * (2 * Z.runData.c.historyTests.stepRadius O n)

/-- **The bound `h_n = 5 C_𝐇 b_n` of the five numbers of the localised field** ([WL]
`eq:localised-h-size`): for `|s(Δ)| ≤ e^{κ₁}`, the numbers `a_n ‖𝐇(s, B')‖_∞`,
`a_n² ‖∇𝐇(s, B')‖_∞` and the Hölder quotient are at most `h_n`, by `eq:localised-h-bound` with
the constant `C_𝐇`. -/
def localisedFieldBound (CH r : ℝ) (n : ℕ) : ℝ :=
  5 * CH * Z.moveFieldBound r n

/-- **The inequality of [WL] `eq:expansion-condition`** at the step `n`, for a real parameter `β`:
`c_𝐉 h_n ≤ ½ min(β, 1) 𝖺_n`, with `c_𝐉 = C₂₂ / c_F` (the number `C₂₂ ≥ 13` of Core
`prop:space-stability` and the constant `c_F` of `eq:space-of-step`), the bound `h_n` of the
localised field for the constant `C_𝐇` (`localisedFieldBound`) and the radius
`𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` of the space of the step (`eq:step-radius`; the radius of
`TubeSetting.runBounds` at the step `n`).  The condition of [WL] is the case
`β = wlCascadeBeta = 3/80`, the constant of the layer factors (`app:conventions`(i)), from which
[WL] concludes that the moved pairs of the expansion of the words lie in the space of the step `n`
(`lem:word-expansion`); that conclusion is not part of this inequality between numbers. -/
def ExpansionConditionAt (β : ℝ) {Λ : ℝ} (c : DressedLoopConstants Λ) (C₂₂ CH r : ℝ) (n : ℕ) :
    Prop :=
  C₂₂ / c.cF * Z.localisedFieldBound CH r n ≤
    1 / 2 * min β 1 * stepRadius c.cf ((Z.setting.parameterSystem Z.run.x).α₀ n)
      ((Z.setting.parameterSystem Z.run.x).α₁ n)

/-- **The inequality of [WL] `eq:expansion-condition` with the Hölder exponent `β = β_d` of the
class** at the step `n`: `c_𝐉 h_n ≤ ½ min(β_d, 1) 𝖺_n`, the case `β = c.βd` of
`ExpansionConditionAt` (`expansionConditionAt_βd`).  In [WL] the number `β` of this condition is the
constant `3/80` of the layer factors (`app:conventions`(i)), which is
`ExpansionConditionAt wlCascadeBeta`; for a free `β_d` neither condition implies the other. -/
def ExpansionCondition {Λ : ℝ} (c : DressedLoopConstants Λ) (C₂₂ CH r : ℝ) (n : ℕ) : Prop :=
  C₂₂ / c.cF * Z.localisedFieldBound CH r n ≤
    1 / 2 * min c.βd 1 * stepRadius c.cf ((Z.setting.parameterSystem Z.run.x).α₀ n)
      ((Z.setting.parameterSystem Z.run.x).α₁ n)

omit [NeZero L] in
/-- `ExpansionCondition` is the case `β = β_d` of `ExpansionConditionAt`. -/
theorem expansionConditionAt_βd {Λ : ℝ} (c : DressedLoopConstants Λ) (C₂₂ CH r : ℝ) (n : ℕ) :
    Z.ExpansionConditionAt c.βd c C₂₂ CH r n ↔ Z.ExpansionCondition c C₂₂ CH r n :=
  Iff.rfl

end ParameterConstants.ChainRunSetting

/-- **The inequality of [WL] `eq:expansion-condition` holds for small `γ`, for every fixed `β > 0`**
([WL] `sec:localisation-expansion`: "which holds for `γ` small, since `h_k = 10 C_𝐇 c₀ r_y ϑ_k` is a
constant times `ĝ_k (log ĝ_k⁻²)^{p₀}`, while `𝖺_k` is … of the order of `ĝ_k (log ĝ_k⁻²)^{q₀}`, and
`q₀ = q₁ > p₀`"): for the constants `C` with the exponents of stage 0 (`p₀ + 3r < q₀ ≤ q₁`), every
choice of `β`, of the constants of the class, of `C₂₂`, `C_𝐇` and the log radius `r` before `γ`,
for all small `γ`, the inequality holds at every step of every chain run of the constants `C` at
`γ`.  No relation between `β` and the Hölder exponent of the class is assumed. -/
theorem PreCouplingConstants.eventually_expansionConditionAt {L : ℕ} [NeZero L]
    (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) {β : ℝ} (hβ : 0 < β) {Λ : ℝ} (c : DressedLoopConstants Λ)
    (C₂₂ CH r : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
        Z.ExpansionConditionAt β c C₂₂ CH r n := by
  have hr : (0 : ℝ) ≤ C.r := Nat.cast_nonneg _
  have hq₀ : C.p₀ < C.q₀ := by linarith [hC.p₀_add_three_mul_r_lt]
  have hcf : 0 < 1 / 2 * min β 1 * c.cf :=
    mul_pos (mul_pos one_half_pos (lt_min hβ one_pos)) c.cf_pos
  filter_upwards [C.eventually_forall_chainRunSetting_ref P eMc O Hc
    (eventually_couplingThreshold_lt_stepRadius
      (C₂₂ / c.cF * (5 * CH) * (2 * (1 + 2 * L ^ 3 * unitConst r L)) * 2 *
        (Real.pi / 2 * O.C₁₂ * C.A₀)) hcf C.Cα₀_pos C.Cα₁_pos hq₀
      (hq₀.trans_le hC.q₀_le_q₁))] with γ h hγ Z n
  refine (Eq.trans_lt ?_ (h hγ Z n)).le.trans_eq (mul_stepRadius _ _ _ _).symm
  rw [ParameterConstants.ChainRunSetting.localisedFieldBound,
    ParameterConstants.ChainRunSetting.moveFieldBound, Z.stepRadius_eq_couplingThreshold,
    mul_couplingThreshold, mul_couplingThreshold, mul_couplingThreshold, mul_couplingThreshold]
  simp only [toParameterConstants_toPreCouplingConstants]
  congr 1
  ring

/-- **The inequality of [WL] `eq:expansion-condition` with the Hölder exponent `β_d` of the class
holds for small `γ`**: the case `β = β_d` of `eventually_expansionConditionAt`. -/
theorem PreCouplingConstants.eventually_expansionCondition {L : ℕ} [NeZero L]
    (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) {Λ : ℝ} (c : DressedLoopConstants Λ) (C₂₂ CH r : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
        Z.ExpansionCondition c C₂₂ CH r n := by
  filter_upwards [C.eventually_expansionConditionAt hC P eMc O Hc c.βd_pos c C₂₂ CH r]
    with γ h hγ Z n
  exact (Z.expansionConditionAt_βd c C₂₂ CH r n).1 (h hγ Z n)

/-! ### The count conditions -/

/-- **The constant `c_κ`** of [WL] `eq:marked-size-constants`:
`c_κ = 194481 (3 L⁴ + 1 + κ/4) + 15 κ`, which the decay of a marked activity in the cubes of its
groups loses (`prop:marked-size`). -/
def markedSizeConstant (L : ℕ) (κ : ℝ) : ℝ := 194481 * (3 * L ^ 4 + 1 + κ / 4) + 15 * κ

/-- **The rate `r_κ = κ/360`** of [WL] `eq:marked-size-constants`, with which a marked activity
decays in the number of the cubes of its polymer (`prop:marked-size`). -/
def markedPolymerRate (κ : ℝ) : ℝ := κ / 360

/-- **The rate `κ' = κ₁ - 3 - c_κ` of the components** ([WL] `eq:marked-size`,
`eq:polymer-activity`): a marked activity decays as `e^{-κ' #(G_M)}` in the number of the cubes of
the components of its groups. -/
def componentRate (L : ℕ) (κ κ₁ : ℝ) : ℝ := κ₁ - 3 - markedSizeConstant L κ

/-- **[WL] `eq:count-conditions`** (`prop:rooted-sums`), for the reserve `ν`, the bound `Λ` of the
chord–arc constants (`Λ̄ = Λ_* = Λ`, as in `Proof/RootedSums.lean`), the blocking factor `L`, the
rate `κ` of the terms and the rate `κ₁` of the localisation parameters:
`ν ≤ 1/(1.2 · 10⁶ Λ̄)`, `L ≥ 6 · 10⁶ Λ̄ u_⋆`, `r_κ ≥ 10` and `L⁴ e^{-κ'} ≤ ν/(1.6 · 10⁵ u_⋆)`,
with the unit constant `u_⋆ = unitConstant Λ`.  The first two are the hypotheses `hν`, `hL` of
`DressedLoopForm.IsDressed.tsum_memberWeight_cubeSet_le`. -/
structure CountConditions (ν Λ : ℝ) (L : ℕ) (κ κ₁ : ℝ) : Prop where
  /-- `ν ≤ 1/(1.2 · 10⁶ Λ̄)`. -/
  ν_le : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)
  /-- `L ≥ 6 · 10⁶ Λ̄ u_⋆`. -/
  le_L : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ L
  /-- `r_κ ≥ 10`. -/
  ten_le_markedPolymerRate : 10 ≤ markedPolymerRate κ
  /-- `L⁴ e^{-κ'} ≤ ν/(1.6 · 10⁵ u_⋆)`. -/
  pow_mul_exp_le : (L : ℝ) ^ 4 * Real.exp (-componentRate L κ κ₁) ≤
    ν / (1.6 * 10 ^ 5 * unitConstant Λ)

/-- **The second condition of `eq:count-conditions` is a term of `L₀(Λ)`** ([WL]
`eq:blocking-factor-condition`: "`6 · 10⁶ Λ u_⋆ = 4 Λ² L₀^×`"). -/
theorem six_mul_mul_unitConstant_le_blockingThreshold (Λ : ℝ) :
    6 * 10 ^ 6 * Λ * unitConstant Λ ≤ blockingThreshold Λ := by
  refine le_of_eq_of_le ?_ (le_max_right _ _)
  rw [unitConstant, blockingConstant]
  ring

/-- **`r_κ ≥ 10` from the rate of `lem:group-weight`**: `κ ≥ 2⁹ (2 + 16 log 2) ≥ 3600` ([WL]
`app:conditions`, stage 3). -/
theorem ten_le_markedPolymerRate {κ : ℝ} (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ) :
    10 ≤ markedPolymerRate κ := by
  have := Real.log_two_gt_d9
  rw [markedPolymerRate, le_div_iff₀ (by norm_num)]
  linarith

/-- **[WL] `eq:count-conditions` holds for all large `κ₁`** ([WL] `app:conditions`, stage 3: "the
rate `κ₁` … satisfies the last condition of `eq:count-conditions`"): for `0 < ν ≤ 1/(1.2 · 10⁶ Λ)`,
`L ≥ L₀(Λ)` and `κ ≥ 2⁹ (2 + 16 log 2)`, the conditions hold for every large enough rate `κ₁`. -/
theorem eventually_countConditions {ν Λ : ℝ} {L : ℕ} {κ : ℝ} (hΛ : 0 < Λ) (hν₀ : 0 < ν)
    (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : blockingThreshold Λ ≤ L)
    (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ) :
    ∀ᶠ κ₁ in atTop, CountConditions ν Λ L κ κ₁ := by
  have hu := unitConstant_pos hΛ
  have hlim : Tendsto (fun κ₁ ↦ (L : ℝ) ^ 4 * Real.exp (-componentRate L κ κ₁)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ (-(3 + markedSizeConstant L κ)) tendsto_id)).const_mul
        ((L : ℝ) ^ 4)
    rw [mul_zero] at h
    refine h.congr fun κ₁ ↦ ?_
    simp only [Function.comp, id, componentRate]
    congr 2
    ring
  filter_upwards [hlim.eventually (ge_mem_nhds (by positivity :
    (0 : ℝ) < ν / (1.6 * 10 ^ 5 * unitConstant Λ)))] with κ₁ h
  exact ⟨hν, (six_mul_mul_unitConstant_le_blockingThreshold Λ).trans hL,
    ten_le_markedPolymerRate hκ, h⟩

/-! ### The conditions of the step -/

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **The conditions of the inductive step** ([WL] `thm:inductive-step`, `app:conditions`) at the
step `n` of the chain run `Z`, for the constants `c` of the class, the numbers `LP` of the
localisation expansion with the rate `κ₁` (the constant `C_𝐇 = LP.fieldConst κ₁`), the number
`C₂₂` of Core `prop:space-stability` and the rate `κ` of the terms: `eq:expansion-condition` at
the step `n`, with the Hölder exponent `β_d` for its number `β` (`ExpansionCondition`), and
`eq:count-conditions` with the reserve `ν` of the class.  They read the step and the constants, not
the term of the step.  The Core's values are `C₂₂ = spaceStabilityC22 N` and the log radius `r` of
the group; the statements hold for every value.  The other conditions of the
step are listed in the module docstring. -/
structure StepConditions (Z : PC.ChainRunSetting G P eMc O Hc) {Λstar : ℝ}
    (c : DressedRunConstants Λstar PC.A₁ PC.p₀) (n : ℕ) {r : ℝ} (LP : LocalisationNumbers G r L)
    (κ₁ C₂₂ κ : ℝ) : Prop where
  /-- The inequality of [WL] `eq:expansion-condition` at the step `n`, with `β = β_d`. -/
  expansionCondition :
    Z.ExpansionCondition c.toDressedLoopConstants C₂₂ (LP.fieldConst κ₁) r n
  /-- [WL] `eq:count-conditions`. -/
  countConditions : CountConditions c.ν Λstar L κ κ₁

end ParameterConstants.ChainRunSetting

/-- **The conditions of the inductive step hold in the order of [WL] `app:constants`** (step 1 of
the outline of `TubeSetting.exists_isFullyDressedLoop_newLoop`): for `Λ_* > 0` with
`L ≥ L₀(Λ_*)`, a rate `κ ≥ 2⁹ (2 + 16 log 2)` and a reserve `0 < ν ≤ 1/(1.2 · 10⁶ Λ_*)` (stage 3),
for every large enough rate `κ₁`, and then for all constants `C` with the exponents of stage 0
(the block size among them), the numbers of the run, the constants `c` of the class with the
reserve `ν` (`c_𝖿` among them), the numbers `LP` of the localisation expansion and the number
`C₂₂`, for every small enough `γ`, the conditions of the step hold at every step of every chain
run of the constants `C` at `γ`.  So the threshold of `κ₁` depends on `ν`, `Λ_*`, `L` and `κ`
only, and every number which [WL] fixes after `κ₁` is chosen after it here. -/
theorem eventually_stepConditions {L : ℕ} [NeZero L] {Λstar : ℝ} (hΛ : 0 < Λstar)
    (hL : blockingThreshold Λstar ≤ L) {κ : ℝ} (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λstar)) :
    ∀ᶠ κ₁ in atTop, ∀ (C : PreCouplingConstants L) (_ : C.toConstructionExponents.IsStageZero)
      (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
      (Hc : HistoryPlaquetteConstants) (c : DressedRunConstants Λstar C.A₁ C.p₀) (_ : c.ν = ν)
      {r : ℝ} (LP : LocalisationNumbers G r L) (C₂₂ : ℝ),
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
          Z.StepConditions c n LP κ₁ C₂₂ κ := by
  filter_upwards [eventually_countConditions hΛ hν₀ hν hL hκ] with κ₁ hcount C hC P eMc O Hc c hc
    r LP C₂₂
  filter_upwards [C.eventually_expansionCondition hC P eMc O Hc c.toDressedLoopConstants C₂₂
    (LP.fieldConst κ₁) r] with γ hexp hγ Z n
  exact ⟨hexp hγ Z n, hc ▸ hcount⟩

end WilsonLoop

end CoreLean
