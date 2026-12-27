module

public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.ActionFluctuationChart
public import CoreLean.WilsonLoop.Core.UnitFormCurrentPairing
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.TaylorTwo

/-!
# The expansion of the action in the fluctuation — `eq:action-fluctuation`

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
let `B'` be a function on the bonds `𝖻(𝒪)` of the unit lattice with values in `𝔤`, and
`V_n = e^{iB'}V^{(n)}` the moved field of the layer `n`.  `prop:action-fluctuation` expands the
action of the minimal configuration `U_n(V_n)` of the old sequence in the constraint field
`𝔟 = a_n⁻¹ B'`:

`A(U_n(V_n)) = A(U_{n+1}) + ⟨H₁𝔟, J(U_{n+1})⟩ + ½ ⟨H₁𝔟, (Δ(U_{n+1}) - Δ'_π - Δ^{(2)}_π) H₁𝔟⟩ + 𝖶(𝔟)`

(`eq:action-fluctuation`), with `𝖶` holomorphic and vanishing to the third order at `𝔟 = 0`.  At
the background `RD^*H₁ = 0`, and `eq:unit-first-term` writes the quadratic term as
`½ ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩`, the first term of the form of the unit lattice (`unitFormBlock`).

`prop:action-fluctuation` has two identities: the minimal configuration of the old sequence for
the moved data has the action of `e^{ia₀𝓗(𝔟)}U_{n+1}`, `𝓗` the field of the moves
(`IsStepMoveField.action_orderBackground_eq`, with `exists_isStepMoveField`,
`Core/ActionFluctuation.lean`), and this action has the expansion above.  This file proves the
second identity, for every field of the moves (`exists_action_expMul_moveField_expansion`), from
the expansion at a chart and its three identifications (`Core/ActionFluctuationChart.lean`),
derives from the two the expansion of the moved action
(`exists_stepMovedAction_expansion`), and reads off the derivatives of the first and the second
order of the action at `B' = 0`, the inputs of the proof of `lem:remainder-local`(i).

## Main definitions

* `DomainSeq.stepMovedAction`: `A(U_n(e^{iB'}V^{(n)}))`, the action of the minimal configuration
  of the old sequence for the moved data.

## Main statements

* `DomainSeq.stepActionChange_eq_stepMovedAction`: `E(g; A)` is the moved action at the move
  `B'_W(gA)` of the coordinates (`stepMove`), less `A(U_{n+1})`, plus the gauge fixing.
* `DomainSeq.exists_action_expMul_moveField_expansion`: **`eq:action-fluctuation`** for
  `A(e^{ia₀𝓗(B')}U_{n+1})`.
* `DomainSeq.exists_stepMovedAction_expansion`: the expansion of `A(U_n(e^{iB'}V^{(n)}))`.
* `DomainSeq.exists_stepMovedAction_taylor`: the moved action is of class `C²` at `0`, with the
  derivative `Re ⟨H₁𝔟, J⟩` and the second derivative `Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩` on the diagonal.

## Implementation notes

* **The statement.**  `eq:action-fluctuation` is stated for real `B'` near `0`, with the remainder
  `𝖶` read on the real moves: a real analytic function which is `O(‖B'‖³)`, as the restriction of a
  holomorphic function vanishing to the third order.  The quadratic term is written with
  `eq:unit-first-term` and `RD^*H₁ = 0` at the background (`thm:landau-operators`(iv)), the form
  in which `lem:remainder-local`(i) reads it.  The operators are those of upstream's model of the
  old sequence at the pair `(U_{n+1}, J(U_{n+1}))` (`DomainSeq.stepBackgroundData`).
* **The rule.**  The Core fixes the mean rule `𝔱 = m` in `sec:fluctuation-field`, and so do the
  statements here.
* **Upstream.**  Upstream proves the expansion at one chart of the old sequence, with its own
  operators (`RetainedUnit.action_fluctuation_step_abc`, `prop:action-fluctuation` (a)–(c)).  The
  proof of `exists_action_expMul_moveField_expansion` uses its ingredient, the expansion at a chart
  (`RetainedUnit.ChartFacts.action_moveC_eq`), at the uniform chart of the old sequence
  (`CriticalChartNumbers.IsUniform`).

## References

* Core, `prop:action-fluctuation`, `eq:action-fluctuation`, `eq:fluctuation-potential`,
  `def:unit-form`, `eq:unit-form`, `eq:unit-first-term`, `thm:landau-operators`(iv),
  `lem:remainder-local`(i).
-/

@[expose] public section

open Finset Asymptotics Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

section MovedAction

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The action `A(U_n(e^{iB'}V^{(n)}))` of a move on `𝖻(𝒪)`** (Core, `prop:action-fluctuation`):
the real part of the action of the minimal configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`, in
the axial gauge of the rule `𝔱` (`orderBackground`), for the data `oldMovedData` with the field
`e^{iB'}M^n(U_{n+1})` on the layer `n`, `B'` the move `stepFineMove Y` of a function `Y` on
`𝖻(𝒪)`. -/
def stepMovedAction (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) : ℝ :=
  (CoreLean.action (D.orderBackground hr hG 𝔱 a₀v a₁v n (oldMovedData hr hG n (by omega) V
    (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) (D.stepFineMove hG n hn Y))).toConfig).re

/-- **`E(g; A)` is the moved action at `B'_W(gA)`**, less `A(U_{n+1})`, plus the gauge fixing
(`stepActionChange`, `stepOldBackground_eq_orderBackground`). -/
theorem stepActionChange_eq_stepMovedAction (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V
          (linearisedField hG r S.L (D.stepCoordinateSets n hn)
            (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A)) -
        (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re +
        D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A := by
  rw [stepActionChange, stepOldBackground_eq_orderBackground]
  rfl

end MovedAction

/-! ### `eq:action-fluctuation` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The expansion of the action in the fluctuation** (Core, `prop:action-fluctuation`,
`eq:action-fluctuation` and `eq:fluctuation-potential`, with `eq:unit-first-term` and
`RD^*H₁ = 0` at the background, `thm:landau-operators`(iv)): for a connected `G` and `L ≥ 28`
there is a block size `M_c` such that for the logarithm radius `r_G` and the numbers
`a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the following
property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser`
holds for the old sequence, let `𝓗` be a field of the moves (`IsStepMoveField`) at the background
`U_{n+1}` of the mean rule, on a polydisc of radius `a₈ > 0`.  Then there is a real analytic
function `𝖶` of the functions `B'` on `𝖻(𝒪)` with values in `𝔤`, `𝖶(B') = O(‖B'‖³)`, such that
for `B'` near `0`

`A(e^{ia₀𝓗(B')}U_{n+1}) = A(U_{n+1}) + Re ⟨H₁𝔟, J(U_{n+1})⟩ + ½ Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩ + 𝖶(B')`,

`𝔟 = a_n⁻¹ B'` the constraint field on the bonds of the layers (`UnitFormData.embed`), the operators
and the pairings being those of the old sequence at the pair `(U_{n+1}, J(U_{n+1}))`
(`stepBackgroundData`, `UnitFormData.currentPairing`, `unitFormBlock`); the action is read through
its real part.

This is the second identity of `prop:action-fluctuation`; its first identity,
`A(U_n(V_n)) = A(e^{ia₀𝓗(B')}U_{n+1})`, is `IsStepMoveField.action_orderBackground_eq`, and the
field `𝓗` is given by `exists_isStepMoveField`; together they give the expansion of the moved
action (`exists_stepMovedAction_expansion`).  The Core's `𝖶 = ½ ⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + H₁𝔟)` is
holomorphic in `𝔟` and vanishes to the third order; its restriction to the real moves is the `𝖶`
here.  By `eq:unit-first-term`,
`⟨H₁𝔟, (Δ(U_{n+1}) - Δ'_π - Δ^{(2)}_π) H₁𝔟⟩ = ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩ - ⟨RD^*H₁𝔟, RD^*H₁𝔟⟩`,
and the last term vanishes at the background.  The left side at real `B'` is the action of the
minimal configuration of the old sequence for the moved data, which does not depend on the choice
of `𝓗`.

The proof: at the uniform chart `d` of the old sequence at `U_{n+1}`
(`CriticalChartNumbers.IsUniform.exists_chartAt_stepBackground`), with `ε₀` small enough for the
conditions of `lem:nearby-critical`, the moved configuration has the action of the moved
configuration of the chart (`eventually_action_expMul_eq_action_moveC`), which is expanded at the
chart (`RetainedUnit.ChartFacts.action_moveC_eq`); its linear and quadratic terms are those of the
unit lattice (`exists_linPart_stepChartRows_eq`, `exists_quadPart_stepChartRows_eq`), and `𝖶` is
upstream's remainder of the chart at the constraint field `stepChartRows`, which is `O(‖𝔟‖³)`
(`RetainedUnit.ChartFacts.Wfun_isBigO`). -/
theorem exists_action_expMul_moveField_expansion [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {a₈ B₆ δ : ℝ} {𝓗}, 0 < a₈ → D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
          (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗 →
          ∃ W : ((D.stepCoordinateSets n hn).fine → LieSpace hG) → ℝ,
            AnalyticAt ℝ W 0 ∧ W =O[𝓝 0] (fun Y ↦ ‖Y‖ ^ 3) ∧
            ∀ᶠ Y in 𝓝 0,
              (CoreLean.action (CoreLean.expMul (S.spacing 0 : ℂ)
                  (𝓗 fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c))
                  (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V))).re =
                (CoreLean.action
                    (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)).re +
                  ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn
                    V).currentPairing hG (lieForm hG _ Y)).re +
                  (unitFormBlock hG
                    (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
                    (lieForm hG _ Y) (lieForm hG _ Y)).re / 2 +
                  W Y := by
  -- the uniform chart, and the identifications of the linear and the quadratic terms
  obtain ⟨K, -, hK⟩ := CriticalChartNumbers.exists_isUniform hG L 0
  obtain ⟨Mc₁, hlin⟩ := exists_linPart_stepChartRows_eq hG L
  obtain ⟨Mc₂, hquad⟩ := exists_quadPart_stepChartRows_eq hG L
  refine ⟨max (K.stepBlockSize L) (max Mc₁ Mc₂), fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₁', hε₁', hlin⟩ := hlin hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₂', hε₂', hquad⟩ := hquad hr a₀v a₁v B₃ ha₀ ha₁
  -- the bound `ε₀`: the conditions of `lem:nearby-critical` at `α = max(B₃, 0) ε₀`, strictly
  have hc₂ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos (by omega)
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (L : ℝ) * K.B₅ * (K.Cpf * (max B₃ 0 * ε)) < K.c₄ ∧
      (1 + 10 * K.B₅) * (K.Cpf * (max B₃ 0 * ε)) < K.cb ∧
      512 * (K.B₅ + Real.sqrt N * K.Cpf) * (K.Cpf * (max B₃ 0 * ε)) < 1 ∧
      (1 + K.CJ) * (1 + 10 * K.B₅) * (K.Cpf * (max B₃ 0 * ε)) < a₀v ∧
      (1 + K.CJ) * (1 + 10 * K.B₅) * (K.Cpf * (max B₃ 0 * ε)) < regAvgSmallConst G r L ∧
      max B₃ 0 * ε < K.a ∧ ε < a₁v ∧ ε < ε₁' ∧ ε < ε₂' := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    simp only [eventually_and]
    repeat' apply And.intro
    all_goals
      apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
      simp [K.c₄_pos, K.cb_pos, ha₀, hc₂, K.a_pos, ha₁, hε₁', hε₂']
  obtain ⟨ε₀, hε₀, hs₁, hs₂, hs₃, hs₄, hs₅, hsa, hsa₁, hs₁', hs₂'⟩ :=
    (eventually_mem_nhdsWithin.and small).exists
  refine ⟨ε₀, hε₀, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε {a₈ B₆ δ 𝓗} ha₈ h𝓗 ↦ ?_⟩
  have hβ : 0 ≤ max B₃ 0 := le_max_right _ _
  have hαε : max B₃ 0 * ε₁ ≤ max B₃ 0 * ε₀ := mul_le_mul_of_nonneg_left hε hβ
  have hs : K.Cpf * (max B₃ 0 * ε₁) ≤ K.Cpf * (max B₃ 0 * ε₀) :=
    mul_le_mul_of_nonneg_left hαε (zero_le_one.trans K.one_le_Cpf)
  have hL : (S.L : ℝ) = L := by exact_mod_cast hSL
  have hB₅ := K.B₅_nonneg
  have hCJ := K.CJ_nonneg
  -- the chart at the background
  have hset₀ := hset.mono_blockSize (le_max_left _ _)
  have hLMc : S.L ≤ K.stepBlockSize L := hSL ▸ K.le_stepBlockSize L
  have hε₁a : ε₁ ≤ a₁v := hε.trans hsa₁.le
  obtain ⟨hm, d, hd, hV⟩ := hK.exists_chartAt_stepBackground hSL hset₀ hn hε₁a
    (hαε.trans hsa.le) (TransportRule.mean S hr hG)
  -- the minimiser, and the linear and the quadratic terms
  have hmin := eventually_action_expMul_eq_action_moveC hG D hn hr hset₀ hLMc hε₁a hold ha₈ h𝓗
    hm hV (by rw [hL]; exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hs₁)
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hs₂)
    ((mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (add_nonneg hB₅
      (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans K.one_le_Cpf))))).trans_lt hs₃)
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hs₄)
    (by rw [hSL]; exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hs₅)
  have hl := hlin hSL hn (hset.mono_blockSize ((le_max_left _ _).trans (le_max_right _ _)))
    (hε.trans hs₁'.le) hm
  have hq := hquad hSL hn (hset.mono_blockSize ((le_max_right _ _).trans (le_max_right _ _)))
    (hε.trans hs₂'.le) hm
  -- the remainder `𝖶(𝔟)`
  set ρ := (D.stepChartRows hG hn hm).toContinuousLinearMap
  have hρ0 : Tendsto ρ (𝓝 0) (𝓝 0) := ρ.continuous.tendsto' 0 0 (map_zero ρ)
  refine ⟨fun Y ↦ (WalkLocal.Wfun hG d (ρ Y)).re, ?_, ?_, ?_⟩
  · -- `𝖶 ∘ ρ` is real analytic
    have hW : AnalyticAt ℝ (WalkLocal.Wfun hG d) (ρ 0) := by
      rw [map_zero]; exact (hd.analyticAt_Wfun K.a₄_pos).restrictScalars
    exact Complex.reCLM.analyticAt _ |>.comp (hW.comp (ρ.analyticAt 0))
  · -- `𝖶(𝔟) = O(‖B'‖³)`
    have h1 := ((hd.Wfun_isBigO K.a₄_pos).comp_tendsto hρ0)
    have h2 : (fun Y ↦ ‖ρ Y‖ ^ 3) =O[𝓝 0] fun Y ↦ ‖Y‖ ^ 3 :=
      (ρ.isBigO_id _).norm_norm.pow 3
    refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun Y ↦ ?_)) (h1.trans h2)
    rw [one_mul, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  · -- the expansion
    have hsmall : ∀ᶠ Y in 𝓝 0, ‖D.stepLayerForm hG hn Y‖ < min K.a₅ (K.a₄ / K.B_H) := by
      have : Tendsto (fun Y ↦ ‖D.stepLayerForm hG hn Y‖) (𝓝 0) (𝓝 0) := by
        have := ((D.stepLayerForm hG hn).toContinuousLinearMap.continuous.tendsto'
          0 0 (map_zero _)).norm
        rwa [norm_zero] at this
      exact this.eventually (gt_mem_nhds (lt_min K.a₅_pos (div_pos K.a₄_pos K.B_H_pos)))
    filter_upwards [hmin, hsmall] with Y hY hY'
    have hb := RetainedUnit.layerNorm_constraintRow_le (RetainedUnit.reblockOf D.toSeqDom K.m hm) n
      (D.stepLayerForm hG hn Y)
    have hb₄ := hb.trans (hY'.le.trans (min_le_right _ _))
    rw [le_div_iff₀' K.B_H_pos] at hb₄
    refine hY.trans <| (congrArg Complex.re (hd.action_moveC_eq (b := D.stepChartRows hG hn hm Y)
      (fun c ↦ RetainedUnit.constraintRow_mem_lie _ _
        (Form1.cast_apply_mem _ fun μ x ↦ lieForm_apply_mem _ μ x) c)
      (hb.trans (hY'.le.trans (min_le_left _ _))) hb₄)).trans ?_
    rw [hl, hq]
    have key : ∀ a a' b c w : ℂ, a = a' →
        (a + b + c / 2 + w).re = a'.re + b.re + c.re / 2 + w.re := by
      rintro a a' b c w rfl
      simp [Complex.div_ofNat_re]
    exact key _ _ _ _ _ (CoreLean.action_cast _ _)

/-- **The expansion of the moved action** (Core, `prop:action-fluctuation`,
`eq:action-fluctuation`): for a connected `G` and `L ≥ 28` there is a block size `M_c` such that
for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser`
there is a bound `ε₀ > 0` on `ε₁` with the following property.  In the setting of a step of the
order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, for the mean rule
there is a real analytic function `𝖶` of the functions `B'` on `𝖻(𝒪)` with values in `𝔤`,
`𝖶(B') = O(‖B'‖³)`, such that for `B'` near `0`

`A(U_n(e^{iB'}V^{(n)})) = A(U_{n+1}) + Re ⟨H₁𝔟, J(U_{n+1})⟩ + ½ Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩ + 𝖶(B')`.

The two identities of `prop:action-fluctuation`: the minimal configuration of the old sequence for
the moved data has the action of `e^{ia₀𝓗(B')}U_{n+1}` (`exists_isStepMoveField`,
`IsStepMoveField.action_orderBackground_eq`), whose expansion is
`exists_action_expMul_moveField_expansion`.  The Core fixes the mean rule in
`sec:fluctuation-field`. -/
theorem exists_stepMovedAction_expansion [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
          ∃ W : ((D.stepCoordinateSets n hn).fine → LieSpace hG) → ℝ,
            AnalyticAt ℝ W 0 ∧ W =O[𝓝 0] (fun Y ↦ ‖Y‖ ^ 3) ∧
            ∀ᶠ Y in 𝓝 0,
              D.stepMovedAction hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V Y =
                (CoreLean.action
                    (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)).re +
                  ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn
                    V).currentPairing hG (lieForm hG _ Y)).re +
                  (unitFormBlock hG
                    (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
                    (lieForm hG _ Y) (lieForm hG _ Y)).re / 2 +
                  W Y := by
  obtain ⟨M₁, B₆, -, δ, -, h₁⟩ := exists_isStepMoveField hG hL
  obtain ⟨M₂, h₂⟩ := exists_action_expMul_moveField_expansion hG hL
  refine ⟨max (max M₁ M₂) L, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨a₈, ha₈, ε₁', hε₁', h₁⟩ := h₁ hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₂, hε₂, h₂⟩ := h₂ hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨min (min ε₁' ε₂) a₁v, lt_min (lt_min hε₁' hε₂) ha₁,
    fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  have hLMc : S.L ≤ max (max M₁ M₂) L := hSL ▸ le_max_right _ _
  obtain ⟨𝓗, h𝓗⟩ := h₁ hSL hn (hset.mono_blockSize ((le_max_left _ _).trans (le_max_left _ _)))
    hold (hε.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hset.isMinimal_stepBackgroundField hLMc (hε.trans (min_le_right _ _))
      (TransportRule.mean S hr hG))
  obtain ⟨W, hWa, hWO, hexp⟩ := h₂ hSL hn
    (hset.mono_blockSize ((le_max_right _ _).trans (le_max_left _ _))) hold
    (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) ha₈ h𝓗
  refine ⟨W, hWa, hWO, ?_⟩
  -- the real moves near `0` are in the polydisc of `𝓗`
  have hball : ∀ᶠ Y in 𝓝 (0 : (D.stepCoordinateSets n hn).fine → LieSpace hG),
      (fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c)) ∈ Metric.ball 0 a₈ := by
    have hc : Continuous fun Y : (D.stepCoordinateSets n hn).fine → LieSpace hG ↦
        fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c) :=
      continuous_pi fun c ↦ (LieSpace.toLieC hG).continuous.comp
        ((continuous_apply c).comp (D.stepFineMove hG n hn).continuous_of_finiteDimensional)
    exact hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using ha₈))
  filter_upwards [hexp, hball] with Y hY hYb
  rw [stepMovedAction,
    h𝓗.action_orderBackground_eq (hset.two_mul_L_le hLMc) hold (TransportRule.mean S hr hG) hYb]
  exact hY

/-- **The derivatives of the moved action at `0`** (Core, `eq:action-fluctuation` read at
`B' = 0`): for a connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm
radius `r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound
`ε₀ > 0` on `ε₁` with the following property.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, for the mean rule the action
`B' ↦ A(U_n(e^{iB'}V^{(n)}))` of the moves on `𝖻(𝒪)` is of class `C²` at `0`, its derivative is
`B' ↦ Re ⟨H₁𝔟, J(U_{n+1})⟩` and its second derivative on the diagonal is
`B' ↦ Re ⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩`, `𝔟 = a_n⁻¹ B'` (`exists_stepMovedAction_expansion`,
`fderiv_eq_of_eventuallyEq_taylor_two`, `fderiv_fderiv_apply_eq_of_eventuallyEq_taylor_two`). -/
theorem exists_stepMovedAction_taylor [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
          ContDiffAt ℝ 2
            (D.stepMovedAction hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V) 0 ∧
          (∀ Y, fderiv ℝ (D.stepMovedAction hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V) 0 Y =
            ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).currentPairing
              hG (lieForm hG _ Y)).re) ∧
          ∀ Y, fderiv ℝ (fderiv ℝ
              (D.stepMovedAction hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)) 0 Y Y =
            (unitFormBlock hG
              (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
              (lieForm hG _ Y) (lieForm hG _ Y)).re := by
  obtain ⟨Mc, h⟩ := exists_stepMovedAction_expansion hG hL
  refine ⟨Mc, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨ε₀, hε₀, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  obtain ⟨W, hWa, hWO, hexp⟩ := h hSL hn hset hold hε
  set 𝔱 := TransportRule.mean S hr hG
  set d := D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V
  set ℓ : ((D.stepCoordinateSets n hn).fine → LieSpace hG) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      (Complex.reLm ∘ₗ (d.currentPairing hG).restrictScalars ℝ ∘ₗ lieForm hG _)
  set b : ((D.stepCoordinateSets n hn).fine → LieSpace hG) →L[ℝ]
      ((D.stepCoordinateSets n hn).fine → LieSpace hG) →L[ℝ] ℝ :=
    LinearMap.toContinuousBilinearMap
      ((unitFormBlock hG d).re.compl₁₂ (lieForm hG _) (lieForm hG _))
  have hWO' : W =O[𝓝 0] fun Y ↦ ‖Y - 0‖ ^ 3 := by simpa using hWO
  have hf : D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V =ᶠ[𝓝 0] fun Y ↦
      (CoreLean.action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re + ℓ (Y - 0) +
        (2 : ℝ)⁻¹ • b (Y - 0) (Y - 0) + W Y := hexp.mono fun Y hY ↦ by
    rw [hY]
    simp only [sub_zero, ℓ, b, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      Function.comp_apply, LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
      LinearMap.BilinForm.re_apply, LinearMap.restrictScalars_apply, Complex.reLm_coe,
      smul_eq_mul]
    ring
  refine ⟨contDiffAt_of_eventuallyEq_taylor_two hWa.contDiffAt hf,
    fun Y ↦ by rw [fderiv_eq_of_eventuallyEq_taylor_two hWO' hf]; rfl, fun Y ↦ ?_⟩
  rw [fderiv_fderiv_apply_eq_of_eventuallyEq_taylor_two hWa.contDiffAt hWO' hf,
    ← two_smul ℝ (b Y Y), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
