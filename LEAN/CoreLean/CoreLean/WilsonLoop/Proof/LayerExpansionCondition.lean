module

public import CoreLean.WilsonLoop.Proof.InductiveStepConditions

/-!
# The expansion condition with the constant of the layer factors — [WL] `eq:expansion-condition`

The number `β` of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`)
`eq:expansion-condition`, `c_𝐉 h_n ≤ ½ min(β, 1) 𝖺_n`, is the constant `3/80` of the layer factors
`1 - β(1 - 2^{-(j-n)})` (`app:conventions`(i), `app:constants`, stage 0; `wlCascadeBeta`), and not
the Hölder exponent `β_d` of the class, which `ChainRunSetting.StepConditions` reads.  This file
gives the condition with `3/80` (`ExpansionConditionAt wlCascadeBeta`) together with the conditions
of the step, in the order of choices of [WL] `app:constants`.

## Main statements

* `ParameterConstants.ChainRunSetting.expansionConditionAt_iff_moveFieldBound_le`: the condition as
  a bound of `b_n`, `b_n ≤ min(β, 1) 𝖺_n / (10 c_𝐉 C_𝐇)`.
* `ParameterConstants.ChainRunSetting.expansionConditionAt_of_moveFieldBound_le`: it holds if
  `b_n ≤ r_α`, the radius of `eq:member-radius`.
* `CountConditions.eventually_stepConditions_and_layerExpansion`: at a fixed rate `κ₁` with
  `eq:count-conditions`, all conditions hold for small `γ`.
* `eventually_stepConditions_and_layerExpansion`: they hold for all large `κ₁`, then every choice of
  the later numbers, and then all small `γ`.

## Implementation notes

The two inequalities, with `β_d` and with `3/80`, are proved side by side from
`PreCouplingConstants.eventually_expansionConditionAt`: no comparison of `β_d` with `3/80` is
assumed, and none is available.  The statements are about numbers.  That the moved pairs lie in the
space of the step under the condition (`lem:word-expansion`) is not proved here.

## References

* [WL] `eq:step-radius`, `eq:localised-h-size`, `eq:expansion-condition`, `lem:word-expansion`,
  `eq:member-radius`, `eq:count-conditions`, `app:constants`, `app:conventions`.
-/

public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The condition as a bound of the field of a fluctuation -/

namespace ParameterConstants.ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc)

/-- **[WL] `eq:expansion-condition` as a bound of `b_n`**: as `h_n = 5 C_𝐇 b_n`
(`eq:localised-h-size`), for `C₂₂, C_𝐇 > 0` the condition `c_𝐉 h_n ≤ ½ min(β, 1) 𝖺_n` says that
`b_n ≤ min(β, 1) 𝖺_n / (10 c_𝐉 C_𝐇)`, which is `2 √N` times the radius `r_α` of `eq:member-radius`
with the same `β`. -/
theorem expansionConditionAt_iff_moveFieldBound_le {β Λ : ℝ} (c : DressedLoopConstants Λ)
    {C₂₂ CH : ℝ} (hC₂₂ : 0 < C₂₂) (hCH : 0 < CH) (r : ℝ) (n : ℕ) :
    Z.ExpansionConditionAt β c C₂₂ CH r n ↔ Z.moveFieldBound r n ≤
      min β 1 * stepRadius c.cf ((Z.setting.parameterSystem Z.run.x).α₀ n)
        ((Z.setting.parameterSystem Z.run.x).α₁ n) / (10 * (C₂₂ / c.cF) * CH) := by
  have hcJ : 0 < C₂₂ / c.cF := div_pos hC₂₂ c.cF_pos
  rw [ExpansionConditionAt, localisedFieldBound, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- **[WL] `eq:expansion-condition` holds if `b_n ≤ r_α`** (`sec:localisation-expansion`, after
`eq:member-radius`), with `r_α = min(β, 1) 𝖺_n / (20 √N c_𝐉 C_𝐇)`. -/
theorem expansionConditionAt_of_moveFieldBound_le {β Λ : ℝ} (hβ : 0 ≤ β)
    (c : DressedLoopConstants Λ) {C₂₂ CH : ℝ} (hC₂₂ : 0 < C₂₂) (hCH : 0 < CH) {r : ℝ} {n : ℕ}
    (h : Z.moveFieldBound r n ≤
      min β 1 * stepRadius c.cf ((Z.setting.parameterSystem Z.run.x).α₀ n)
        ((Z.setting.parameterSystem Z.run.x).α₁ n) / (20 * √N * (C₂₂ / c.cF) * CH)) :
    Z.ExpansionConditionAt β c C₂₂ CH r n := by
  have hcJ : 0 < C₂₂ / c.cF := div_pos hC₂₂ c.cF_pos
  have hN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (Nat.one_le_cast.2 NeZero.one_le)
  have ha : 0 ≤ stepRadius c.cf ((Z.setting.parameterSystem Z.run.x).α₀ n)
      ((Z.setting.parameterSystem Z.run.x).α₁ n) :=
    stepRadius_nonneg c.cf_pos.le (Z.setting.couplingThreshold_ref_pos PC.Cα₀_pos PC.q₀ n).le
      (Z.setting.couplingThreshold_ref_pos PC.Cα₁_pos PC.q₁ n).le
  refine (Z.expansionConditionAt_iff_moveFieldBound_le c hC₂₂ hCH r n).2 (h.trans ?_)
  have hβ' : 0 ≤ min β 1 := le_min hβ zero_le_one
  gcongr
  linarith

end ParameterConstants.ChainRunSetting

/-! ### The conditions of the step with the constant of the layer factors -/

variable [NeZero L]

/-- **The conditions of the inductive step at a fixed rate `κ₁`**: if `κ₁` satisfies [WL]
`eq:count-conditions` with the reserve `ν` of the class, then for all small `γ` the conditions
`StepConditions` and [WL] `eq:expansion-condition` with its constant `β = 3/80` hold at every step
of every chain run of the constants `C` at `γ`.  This is the form for a run whose rate `κ₁` is
fixed before the block. -/
theorem CountConditions.eventually_stepConditions_and_layerExpansion {Λ κ κ₁ : ℝ}
    {C : PreCouplingConstants L} {c : DressedRunConstants Λ C.A₁ C.p₀}
    (hcount : CountConditions c.ν Λ L κ κ₁) (hC : C.toConstructionExponents.IsStageZero)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) {r : ℝ} (LP : LocalisationNumbers G r L) (C₂₂ : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
        Z.StepConditions c n LP κ₁ C₂₂ κ ∧
        Z.ExpansionConditionAt wlCascadeBeta c.toDressedLoopConstants C₂₂
          (LP.fieldConst κ₁) r n := by
  filter_upwards [C.eventually_expansionCondition hC P eMc O Hc c.toDressedLoopConstants C₂₂
      (LP.fieldConst κ₁) r,
    C.eventually_expansionConditionAt hC P eMc O Hc wlCascadeBeta_pos c.toDressedLoopConstants C₂₂
      (LP.fieldConst κ₁) r] with γ hHolder hLayer hγ Z n
  exact ⟨⟨hHolder hγ Z n, hcount⟩, hLayer hγ Z n⟩

/-- **The conditions of the inductive step, with [WL] `eq:expansion-condition` at its constant
`β = 3/80`, hold in the order of [WL] `app:constants`**: for `Λ > 0` with `L ≥ L₀(Λ)`, a rate
`κ ≥ 2⁹ (2 + 16 log 2)` and a reserve `0 < ν ≤ 1/(1.2 · 10⁶ Λ)`, for every large enough rate `κ₁`,
and then for all constants `C` with the exponents of stage 0, the numbers of the run, the constants
`c` of the class with the reserve `ν`, the numbers `LP` of the localisation expansion and the number
`C₂₂`, for every small enough `γ`, at every step of every chain run of the constants `C` at `γ`,
both `StepConditions` and `c_𝐉 h_n ≤ ½ min(3/80, 1) 𝖺_n` hold.  The Hölder exponent of `c` is
arbitrary in `(0, 1)`. -/
theorem eventually_stepConditions_and_layerExpansion {Λ κ ν : ℝ} (hΛ : 0 < Λ)
    (hL : blockingThreshold Λ ≤ L) (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ) (hν₀ : 0 < ν)
    (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) :
    ∀ᶠ κ₁ in atTop, ∀ (C : PreCouplingConstants L) (_ : C.toConstructionExponents.IsStageZero)
      (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
      (Hc : HistoryPlaquetteConstants) (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.ν = ν)
      {r : ℝ} (LP : LocalisationNumbers G r L) (C₂₂ : ℝ),
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
          Z.StepConditions c n LP κ₁ C₂₂ κ ∧
          Z.ExpansionConditionAt wlCascadeBeta c.toDressedLoopConstants C₂₂
            (LP.fieldConst κ₁) r n := by
  filter_upwards [eventually_countConditions hΛ hν₀ hν hL hκ] with κ₁ hcount C hC P eMc O Hc c hc
    r LP C₂₂
  subst hc
  exact hcount.eventually_stepConditions_and_layerExpansion hC P eMc O Hc LP C₂₂

end WilsonLoop

end CoreLean
