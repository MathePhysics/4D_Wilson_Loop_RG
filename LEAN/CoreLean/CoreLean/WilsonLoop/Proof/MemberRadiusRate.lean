module

public import CoreLean.WilsonLoop.Proof.InductiveStepConditions

/-!
# The fluctuation against the member radius — [WL] `eq:member-radius`

A group which touches members gains, for each component, the ratio of the fluctuation field to
`min(ε_H, r_α)`. The field is a threshold of the exponent `p₀` and `r_α` one of the exponents
`q₀, q₁ > p₀`, so the ratio is at most a constant times `(log ĝ⁻²)^{-d}` with
`d = min(q₀, q₁) - p₀`. This rate is the smallness of `ϖ_k` in `cor:production-bound`.

## Main definition

* `ParameterConstants.ChainRunSetting.memberRadius`: the radius `r_α` of `eq:member-radius`.

## Main statements

* `eventually_div_min_stepRadius_le`: for small couplings a threshold of the exponent `p` is at most
  half of `R = min(ε, 𝖺)`, and its ratio to `R` is at most `C / (log g⁻²)^d`.
* `PreCouplingConstants.eventually_moveFieldBound_div_min_memberRadius_le`: the same for `b_n` and
  `min(ε_H, r_α)` at every step of every chain run, for small `γ`.

## Implementation notes

The exponent `d` may equal `min(q₀, q₁) - p`: the power is moved exactly, by
`couplingThreshold_mul_cutoffRadius`, and the constant `C` absorbs the coefficients. All constants,
`ε_H` among them, are fixed before the coupling. The bound `b_n ≤ ½ min(ε_H, r_α)` is a hypothesis
of `prop:marked-size` of its own: `eq:expansion-condition`, with the same `β` as in `r_α`, gives
only `b_n ≤ 2 √N r_α`.

The number `β` of `eq:member-radius` is the constant `3/80` of the layer factors (`wlCascadeBeta`;
`app:conventions`, "Letters with several meanings"), not the Hölder exponent `β_d` of the class
(`DressedLoopConstants.βd`), which is unrestricted here. For a radius with another positive
coefficient use `eventually_div_min_stepRadius_le`, whose constant `c_𝖿` is arbitrary.

## References

[WL] `sec:localisation-expansion`, `eq:expansion-condition`, `eq:member-radius`,
`lem:tensor-members`, `prop:marked-size`, `cor:production-bound`, `app:constants`,
`app:conventions`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Thresholds of different exponents -/

/-- **A power of the logarithm raises the exponent of a threshold**:
`c g (log g⁻²)^p · A (log g⁻²)^d = c A g (log g⁻²)^{p + d}` at a coupling in `(0, 1)`. -/
theorem couplingThreshold_mul_cutoffRadius (c p A d : ℝ) {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    couplingThreshold c p g * cutoffRadius A d g = couplingThreshold (c * A) (p + d) g := by
  have hy : 0 < Real.log (g ^ (-2 : ℤ)) := Real.log_zpow_neg_two_pos hg hg1
  rw [cutoffRadius, ← zpow_ofNat, ← zpow_neg, couplingThreshold, couplingThreshold,
    Real.rpow_add hy]
  ring

/-- **A threshold increases with its constant and its exponent** once `log g⁻² ≥ 1`. -/
theorem couplingThreshold_mono {c c' p q g : ℝ} (hc' : 0 ≤ c') (hc : c ≤ c') (hpq : p ≤ q)
    (hg : 0 ≤ g) (hy : 1 ≤ Real.log (g ^ (-2 : ℤ))) :
    couplingThreshold c p g ≤ couplingThreshold c' q g := by
  unfold couplingThreshold
  gcongr

/-! ### The ratio to the radius -/

/-- **A threshold against the radius `min(ε, 𝖺)`** ([WL] `prop:marked-size`,
`cor:production-bound`): let `t = b g (log g⁻²)^p` and
`R = min(ε, ½ c_𝖿 min(c₀ g (log g⁻²)^{q₀}, c₁ g (log g⁻²)^{q₁}))`, with `0 < d ≤ q_i - p`. For all
small `g`, `t ≤ R / 2` and `t / R ≤ C / (log g⁻²)^d`, with `C` independent of `g`. -/
theorem eventually_div_min_stepRadius_le {p q₀ q₁ d cf c₀ c₁ b ε : ℝ} (hd : 0 < d)
    (h₀ : d ≤ q₀ - p) (h₁ : d ≤ q₁ - p) (hcf : 0 < cf) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ g : ℝ, 0 < g → g ≤ γ →
      ∀ R : ℝ, R = min ε (stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g)) →
        0 < R ∧ couplingThreshold b p g ≤ R / 2 ∧
          couplingThreshold b p g / R ≤ C / cutoffRadius 1 d g := by
  have hcf' : 0 < cf / 2 := half_pos hcf
  -- `C` absorbs `b` and the smaller of the two coefficients of the radius
  have hm : 0 < cf / 2 * min c₀ c₁ := mul_pos hcf' (lt_min hc₀ hc₁)
  obtain ⟨C, hC, hbC⟩ : ∃ C : ℝ, 0 < C ∧ b ≤ C * (cf / 2 * min c₀ c₁) :=
    ⟨b / (cf / 2 * min c₀ c₁) + 1, by positivity, by
      rw [add_mul, div_mul_cancel₀ _ hm.ne', one_mul]
      exact le_add_of_nonneg_right hm.le⟩
  have hbC₀ : b ≤ C * (cf / 2 * c₀) := hbC.trans (by gcongr; exact min_le_left _ _)
  have hbC₁ : b ≤ C * (cf / 2 * c₁) := hbC.trans (by gcongr; exact min_le_right _ _)
  refine ⟨C, hC, eventually_nhdsGT_forall_le.2 ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually_ge_atTop 1,
    (tendsto_couplingThreshold b (p + d)).eventually_le_const (mul_pos hC hε),
    (tendsto_cutoffRadius_atTop one_pos hd).eventually_ge_atTop (2 * C)] with g hg hy hsmall hlarge
  rintro R rfl
  set R := min ε (stepRadius cf (couplingThreshold c₀ q₀ g) (couplingThreshold c₁ q₁ g))
  have hR : 0 < R := lt_min hε (stepRadius_pos hcf (couplingThreshold_pos hc₀ hg.1 hg.2)
    (couplingThreshold_pos hc₁ hg.1 hg.2))
  have hr : 0 < cutoffRadius 1 d g := (by positivity : 0 < 2 * C).trans_le hlarge
  have hmain : couplingThreshold b p g * cutoffRadius 1 d g ≤ C * R := by
    rw [couplingThreshold_mul_cutoffRadius _ _ _ _ hg.1 hg.2, mul_one, mul_min_of_nonneg _ _ hC.le,
      stepRadius, mul_min_of_nonneg _ _ hcf'.le, mul_min_of_nonneg _ _ hC.le]
    simp only [mul_couplingThreshold]
    exact le_min hsmall (le_min
      (couplingThreshold_mono (by positivity) hbC₀ (by linarith) hg.1.le hy)
      (couplingThreshold_mono (by positivity) hbC₁ (by linarith) hg.1.le hy))
  have hratio : couplingThreshold b p g / R ≤ C / cutoffRadius 1 d g :=
    (div_le_div_iff₀ hR hr).2 hmain
  refine ⟨hR, ?_, hratio⟩
  have hhalf : couplingThreshold b p g / R ≤ 1 / 2 :=
    hratio.trans ((div_le_div_iff₀ hr two_pos).2 (by linarith))
  linarith [(div_le_iff₀ hR).1 hhalf]

/-! ### The member radius of a chain run -/

/-- The constant in place of `c_𝖿` in the second form of [WL] `eq:member-radius`
(`ParameterConstants.ChainRunSetting.memberRadius_eq_stepRadius`) is positive. -/
theorem DressedLoopConstants.memberRadius_coeff_pos (N : ℕ) [NeZero N] {Λ : ℝ}
    (c : DressedLoopConstants Λ) {C₂₂ CH : ℝ} (hC₂₂ : 0 < C₂₂) (hCH : 0 < CH) :
    0 < min wlCascadeBeta 1 / (20 * √N * (C₂₂ / c.cF) * CH) * c.cf := by
  have hN : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have := wlCascadeBeta_pos
  have := c.cF_pos
  have := c.cf_pos
  positivity

/-- The constant of the threshold `b_n`
(`ParameterConstants.ChainRunSetting.moveFieldBound_eq_couplingThreshold`) is nonnegative. -/
theorem OldTestsConstants.moveFieldBound_coeff_nonneg (O : OldTestsConstants) (L : ℕ) [NeZero L]
    {r A₀ : ℝ} (hr : 0 < r) (hA₀ : 0 ≤ A₀) :
    0 ≤ 2 * (1 + 2 * L ^ 3 * unitConst r L) * (2 * (Real.pi / 2 * O.C₁₂ * A₀)) := by
  have := unitConst_pos hr (NeZero.pos L)
  have := O.C₁₂_nonneg
  positivity

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc)

/-- **The radius `r_α = min(β, 1) 𝖺_n / (20 √N c_𝐉 C_𝐇)`** ([WL] `eq:member-radius`) at the step
`n`, up to which the field on a component may be scaled inside the domain of analyticity of the
touched members, with `c_𝐉 = C₂₂ / c_F` and the constant `β = 3/80` of the layer factors
(`wlCascadeBeta`, `app:conventions`). -/
def memberRadius {Λ : ℝ} (c : DressedLoopConstants Λ) (C₂₂ CH : ℝ) (n : ℕ) : ℝ :=
  min wlCascadeBeta 1 * stepRadius c.cf ((Z.setting.parameterSystem Z.run.x).α₀ n)
    ((Z.setting.parameterSystem Z.run.x).α₁ n) / (20 * √N * (C₂₂ / c.cF) * CH)

/-- The member radius is the radius of the step for another constant `c_𝖿`, at the thresholds
`α_{0,n}`, `α_{1,n}` of the reference coupling ([WL] `eq:member-radius`, second form). -/
theorem memberRadius_eq_stepRadius {Λ : ℝ} (c : DressedLoopConstants Λ) (C₂₂ CH : ℝ) (n : ℕ) :
    Z.memberRadius c C₂₂ CH n =
      stepRadius (min wlCascadeBeta 1 / (20 * √N * (C₂₂ / c.cF) * CH) * c.cf)
        (couplingThreshold PC.Cα₀ PC.q₀ (Z.setting.ref n))
        (couplingThreshold PC.Cα₁ PC.q₁ (Z.setting.ref n)) := by
  rw [← mul_stepRadius, div_mul_eq_mul_div]
  rfl

/-- The bound `b_n` of the fluctuation field is a threshold of the exponent `p₀` of the reference
coupling ([WL] `sec:localisation-expansion`). -/
theorem moveFieldBound_eq_couplingThreshold (r : ℝ) (n : ℕ) :
    Z.moveFieldBound r n =
      couplingThreshold (2 * (1 + 2 * L ^ 3 * unitConst r L) * (2 * (Real.pi / 2 * O.C₁₂ * PC.A₀)))
        PC.p₀ (Z.setting.ref n) := by
  rw [moveFieldBound, Z.stepRadius_eq_couplingThreshold, mul_couplingThreshold,
    mul_couplingThreshold]

end ParameterConstants.ChainRunSetting

/-- **[WL] `b_n ≤ ½ min(ε_H, r_α)` and the rate of `b_n / min(ε_H, r_α)` for small `γ`**
(`prop:marked-size`, `cor:production-bound`): with the constants of stage 0, for every `ε_H > 0`,
log radius `r` and constants `C₂₂`, `C_𝐇` fixed before `γ`, and every `0 < d ≤ q₀ - p₀`, the ratio
is at most `C_ϖ / (log ĝ_n⁻²)^d` at every step of every chain run of the constants at `γ`. -/
theorem PreCouplingConstants.eventually_moveFieldBound_div_min_memberRadius_le {N : ℕ}
    {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L]
    (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) {Λ : ℝ} (c : DressedLoopConstants Λ) {C₂₂ CH r εH d : ℝ}
    (hC₂₂ : 0 < C₂₂) (hCH : 0 < CH) (hr : 0 < r) (hεH : 0 < εH) (hd : 0 < d)
    (hdq : d ≤ C.q₀ - C.p₀) :
    ∃ Cϖ : ℝ, 0 < Cϖ ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
        0 < min εH (Z.memberRadius c C₂₂ CH n) ∧
          Z.moveFieldBound r n ≤ min εH (Z.memberRadius c C₂₂ CH n) / 2 ∧
          Z.moveFieldBound r n / min εH (Z.memberRadius c C₂₂ CH n) ≤
            Cϖ / cutoffRadius 1 d (Z.setting.ref n) := by
  obtain ⟨Cϖ, hCϖ, h⟩ := eventually_div_min_stepRadius_le hd hdq
    (hdq.trans (sub_le_sub_right hC.q₀_le_q₁ _)) (c.memberRadius_coeff_pos N hC₂₂ hCH)
    C.Cα₀_pos C.Cα₁_pos (O.moveFieldBound_coeff_nonneg L hr C.A₀_pos.le) hεH
  refine ⟨Cϖ, hCϖ, ?_⟩
  filter_upwards [C.eventually_forall_chainRunSetting_ref P eMc O Hc
    (eventually_nhdsGT_forall_le.1 h)] with γ h hγ Z n
  rw [Z.moveFieldBound_eq_couplingThreshold, Z.memberRadius_eq_stepRadius]
  exact h hγ Z n _ rfl

end CoreLean.WilsonLoop
