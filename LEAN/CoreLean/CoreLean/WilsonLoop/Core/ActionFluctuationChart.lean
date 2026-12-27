module

public import CoreLean.RAF32
public import CoreLean.RemRows
public import CoreLean.WilsonLoop.Core.ActionFluctuation
public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.StepChart
public import CoreLean.WilsonLoop.Core.UnitFormCurrentPairing
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.TaylorBigO

/-!
# The expansion of the action at a chart of the old sequence of a step

In the proof of `prop:action-fluctuation` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) the
action of the moved configuration `e^{ia₀𝓗(B')}U_{n+1}` is expanded at the chart of
`thm:critical` of the old sequence at the pair `(U_{n+1}, J(U_{n+1}))`, in the constraint field
`𝔟 = a_n⁻¹ B'` of the move:

`A(e^{ia₀𝓗(𝔟)}U) = A(U) + ⟨H₁𝔟, J⟩ + ½ ⟨H₁𝔟, ΓH₁𝔟⟩ + 𝖶(𝔟)`, `Γ = Δ(U) - Δ'_π - Δ^{(2)}_π`,

with `𝖶 = ½ ⟨𝒜₁, Γ𝒜₁⟩ + 𝖵_π(𝒜₁ + H₁𝔟)` holomorphic and vanishing to the third order
(`eq:action-fluctuation`, `eq:fluctuation-potential`).  This file proves the expansion at a chart
of upstream (`RetainedUnit.ChartFacts`), and states the three identifications which carry it to
the step: the moved configuration of the chart is the minimal configuration of the moved data,
and the linear and the quadratic terms are those of the form of the unit lattice at the
background.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.stepLayerForm`: the function `B'` of the fine bonds `𝖻(𝒪)` of a
  step as a `1`-form of the lattice `T^{(n)}` of upstream's sequence.
* `CoreLean.WilsonLoop.DomainSeq.stepChartRows`: its constraint field `𝔟 = a_n⁻¹ B'` on the
  bonds of the layers of the old sequence regarded with the block size `L^m`
  (`RetainedUnit.constraintRowL`).

Their API: `stepLayerForm_apply`, `cast_stepLayerForm` (read on the unit lattice it is
`lieForm B'`), `stepLayerForm_eq_cast_stepFineMove` (it is the move `stepFineMove` of the field of
the layer `n`), `stepLayerForm_apply_of_notMem`, `stepLayerForm_apply_mem`, `stepChartRows_apply`.

## Main statements

* `CoreLean.RetainedUnit.ChartFacts.action_moveC_eq`: **`eq:action-fluctuation` at a chart**, from
  upstream's `WalkLocal.action_fluctuation_at`.
* `CoreLean.RetainedUnit.ChartFacts.analyticAt_Wfun`,
  `CoreLean.RetainedUnit.ChartFacts.isBigO_Wfun`: `𝖶` is holomorphic and `O(‖𝔟‖³)`
  (`eq:fluctuation-potential`).
* `CoreLean.WilsonLoop.DomainSeq.eventually_action_expMul_eq_action_moveC` (stated, not proved):
  the moved configuration of a field of the moves has the action of the moved configuration of the
  chart (`lem:nearby-critical`, `thm:minimiser`(ii)).
* `CoreLean.WilsonLoop.DomainSeq.exists_linPart_stepChartRows_eq` (stated, not proved): the linear
  term is the pairing with the current of the unit lattice (`def:unit-form`).
* `CoreLean.WilsonLoop.DomainSeq.exists_quadPart_stepChartRows_eq` (stated, not proved): the
  quadratic term is half the first term of the form of the unit lattice (`eq:unit-first-term`,
  `thm:landau-operators`(iv)).

## Implementation notes

* **The chart.**  The chart is that of `CriticalChartNumbers.IsUniform` (`Core/StepChart.lean`),
  on the old sequence regarded with the block size `L^m`.  The linear and the quadratic terms do
  not depend on the chart, only on the configuration `U_{n+1}`; the remainder `𝖶` does.
* **The rows.**  The constraint field of the move is upstream's `constraintRowL`, so that
  upstream's bounds of the rows (`RetainedUnit.layerNorm_constraintRow_le`,
  `RetainedUnit.constraintRow_mem_lie`) and its identification with the constraint field of the
  moved data (`RetainedUnit.row_moved`) apply.

## References

* Core, `prop:action-fluctuation` and its proof, `eq:action-fluctuation`,
  `eq:fluctuation-potential`, `thm:critical`, `lem:nearby-critical`, `thm:minimiser`(ii),
  `def:unit-form`, `eq:unit-first-term`, `thm:landau-operators`(iv).
-/

@[expose] public section

open Filter Asymptotics Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  MultiscaleAverages WalkLocal BlockFormDirichlet PairConcrete

/-! ### The expansion at a chart -/

namespace RetainedUnit.ChartFacts

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
  {d : RetainedCriticalSolutionData (S := S) hG U α₀ a₄ B_H C₆}

/-- **`eq:action-fluctuation` at a chart** (Core, `prop:action-fluctuation`): at a chart `d` of
`thm:critical` with its facts (`ChartFacts`), for a real constraint field `𝔟` with
`n_b(𝔟) ≤ a₅` and `B_H n_b(𝔟) ≤ a₄`,
`A(e^{ia₀𝓗(𝔟)}U) = A(U) + ⟨H₁𝔟, J⟩ + ½ ⟨H₁𝔟, ΓH₁𝔟⟩ + 𝖶(𝔟)` (upstream's
`WalkLocal.action_fluctuation_at`, with `linPart`, `quadPart`, `Wfun`). -/
theorem action_moveC_eq (hd : ChartFacts d a₅ B₅)
    {b : retainedLayerBonds S Set.univ → Matrix (Fin N) (Fin N) ℂ} (hb : ∀ c, b c ∈ G.lie)
    (hb5 : retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1) b ≤ a₅)
    (hb4 : B_H * retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1) b ≤ a₄) :
    action (AverageHolo.moveC U (aC S • retainedCriticalSolution d b)) =
      action U + linPart hG U b + quadPart hG U b + Wfun hG d b := by
  obtain ⟨B₁, δ₁, hFl⟩ := hd.fluct
  rw [action_fluctuation_at hG d hd.conf hd.crit hd.func hd.cur hd.inv hd.fine hd.layer hFl hd.qlie
    hd.symm b hb hb5 hb4, linPart_apply, quadPart, Wfun, GammaOp]

/-- **`𝖶` is holomorphic at `0`** (Core, `eq:fluctuation-potential`; upstream's
`potential_order_chart`). -/
theorem analyticAt_Wfun (hd : ChartFacts d a₅ B₅) (ha₄ : 0 < a₄) : AnalyticAt ℂ (Wfun hG d) 0 :=
  (potential_order_chart hG d hd.conf hd.crit hd.pot hd.one ha₄).1

/-- **`𝖶` vanishes to the third order at `0`** (Core, `eq:fluctuation-potential`; upstream's
`potential_order_chart`). -/
theorem vanishesToOrder_Wfun (hd : ChartFacts d a₅ B₅) (ha₄ : 0 < a₄) :
    VanishesToOrder ℂ (Wfun hG d) 0 3 := by
  obtain ⟨h₀, h₁, h₂⟩ := (potential_order_chart hG d hd.conf hd.crit hd.pot hd.one ha₄).2
  intro j hj
  obtain hj | rfl : j < 2 ∨ j = 2 := by omega
  · exact vanishesToOrder_two_iff.2 ⟨h₀, h₁⟩ j hj
  · rw [← norm_eq_zero, norm_iteratedFDeriv_two, h₂, norm_zero]

/-- **`𝖶(𝔟) = O(‖𝔟‖³)`** (Core, `eq:fluctuation-potential`): a holomorphic function vanishing to
the third order (`AnalyticAt.isBigO_norm_sub_pow`). -/
theorem isBigO_Wfun (hd : ChartFacts d a₅ B₅) (ha₄ : 0 < a₄) :
    Wfun hG d =O[𝓝 0] fun b ↦ ‖b‖ ^ 3 := by
  simpa using (hd.analyticAt_Wfun ha₄).isBigO_norm_sub_pow (hd.vanishesToOrder_Wfun ha₄)

end RetainedUnit.ChartFacts

/-! ### The rows of a move -/

namespace WilsonLoop.DomainSeq

open RetainedUnit _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

section Rows

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
  {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The move `B'` of a step as a `1`-form of `T^{(n)}`**: the function `B'` on the fine bonds
`𝖻(𝒪)` of the unit lattice (`lieForm`), read on the lattice `T^{(n)}` of upstream's sequence
(`nn_toSeqDom_eq_L_mul_cellNum`). -/
def stepLayerForm :
    ((D.stepCoordinateSets n hn).fine → LieSpace hG) →ₗ[ℝ]
      Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n) :=
  (Form1.castₗ (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm).toLinearMap.restrictScalars ℝ ∘ₗ
    lieForm hG _

/-- **The constraint field `𝔟 = a_n⁻¹ B'` of a move** (Core, `prop:action-fluctuation`): the rows
of upstream's constraint field of the move `stepLayerForm` (`RetainedUnit.constraintRowL`) on the
bonds of the layers of the old sequence regarded with the block size `L^m`. -/
def stepChartRows {m : ℕ} (hm : m ≤ D.toSeqDom.mM) :
    ((D.stepCoordinateSets n hn).fine → LieSpace hG) →ₗ[ℝ]
      (retainedLayerBonds (oldSeq (reblockOf D.toSeqDom m hm) n) Set.univ →
        Matrix (Fin N) (Fin N) ℂ) :=
  (constraintRowL (reblockOf D.toSeqDom m hm) n).toLinearMap.restrictScalars ℝ ∘ₗ
    D.stepLayerForm hG hn

omit [NeZero N] in
/-- The move `B'` as a form of `T^{(n)}` at a bond is `B'` at the bond read on the unit lattice of
`T^{(n+1)}`. -/
theorem stepLayerForm_apply (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) (μ : Fin 4)
    (x : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)) :
    D.stepLayerForm hG hn Y μ x =
      lieForm hG _ Y μ (x.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn)) := by
  conv_lhs => rw [← Site.cast_symm_cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) x]
  exact Form1.cast_apply_cast _ _ _ _

omit [NeZero N] in
/-- The move `B'` as a form of `T^{(n)}`, read on the unit lattice of `T^{(n+1)}`, is `B'`. -/
theorem cast_stepLayerForm (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) (D.stepLayerForm hG hn Y) =
      lieForm hG _ Y := by
  rw [stepLayerForm, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_coe, Form1.castₗ_apply, Form1.cast_cast, Form1.cast_rfl]

omit [NeZero N] in
/-- The move `B'` as a form of `T^{(n)}` vanishes off `𝖻(𝒪)`
(`cast_mem_fine_stepCoordinateSets_iff`). -/
theorem stepLayerForm_apply_of_notMem (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG)
    {μ : Fin 4} {x : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)}
    (hb : (μ, x) ∉ bO D.toSeqDom n) : D.stepLayerForm hG hn Y μ x = 0 := by
  rw [stepLayerForm_apply]
  exact lieForm_apply_of_notMem Y ((D.cast_mem_fine_stepCoordinateSets_iff hn (μ, x)).not.2 hb)

omit [NeZero N] in
/-- The move `B'` as a form of `T^{(n)}` takes values in `𝔤`. -/
theorem stepLayerForm_apply_mem (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) (μ : Fin 4)
    (x : Site (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)) :
    D.stepLayerForm hG hn Y μ x ∈ G.lie := by
  rw [stepLayerForm_apply]
  exact lieForm_apply_mem _ μ _

omit [NeZero N] in
/-- **The move `B'` as a form of `T^{(n)}` is the move `stepFineMove` of the field of the layer
`n`**, read on the lattice `T^{(n)}` of upstream's sequence: both extend `B'` by `0` off `𝖻(𝒪)`. -/
theorem stepLayerForm_eq_cast_stepFineMove (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    D.stepLayerForm hG hn Y =
      Form1.cast ((D.nn_toSeqDom_eq_L_mul_cellNum hn).trans (S.L_mul_cellNum_succ (by omega))).symm
        fun μ x ↦ LieSpace.val (D.stepFineMove hG n hn Y (μ, x)) := by
  funext μ x
  conv_rhs => rw [← Site.cast_symm_cast
    ((D.nn_toSeqDom_eq_L_mul_cellNum hn).trans (S.L_mul_cellNum_succ (by omega))) x]
  rw [Form1.cast_apply_cast, stepLayerForm_apply, stepFineMove_apply, Site.cast_cast]
  split_ifs with h
  · exact lieForm_apply_of_mem Y h
  · rw [lieForm_apply_of_notMem Y h]
    rfl

omit [NeZero N] in
/-- The rows of the constraint field `𝔟 = a_n⁻¹ B'` of a move: `a_c⁻¹ B'` at the bonds of the
layer `n` (upstream's `constraintRowL_apply`). -/
theorem stepChartRows_apply {m : ℕ} (hm : m ≤ D.toSeqDom.mM)
    (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG)
    (c : retainedLayerBonds (oldSeq (reblockOf D.toSeqDom m hm) n) Set.univ) :
    D.stepChartRows hG hn hm Y c =
      if c.val.scale = n then
        (((c.val.ac : ℝ) : ℂ))⁻¹ • D.stepLayerForm hG hn Y c.val.val.2.2
          (crd (reblockOf D.toSeqDom m hm) n c.val.val.2.1)
      else 0 :=
  constraintRowL_apply _ n _ c

/-! ### The three identifications -/

variable [CompactSpace G.carrier]

/-- **The moved configuration of a field of the moves has the action of the moved configuration
of the chart** (Core, `prop:action-fluctuation`, "The minimiser": `lem:nearby-critical` at the old
sequence with `U₀ = U_{n+1}` and `α₀ = B₃ε₁`, and `thm:minimiser`(ii)): in the setting of a step of
the order `n` with `L ≤ M_c` and `ε₁ ≤ a^v_1`, where `thm:minimiser` holds for the old sequence,
let `𝓗` be a field of the moves at the background `U_{n+1}` of the mean rule
(`IsStepMoveField`), and `d` a chart of the old sequence regarded with the block size `L^m` at
`U_{n+1}` with the constant `α = max(B₃, 0) ε₁` of the base, with the conclusion of
`lem:nearby-critical` for its numbers (`NearbyClause`).  If `s = C_pf α` satisfies the conditions
of `lem:nearby-critical` strictly, and the constant `(1 + C_J)(1 + 10B₅) s` of the regularity of
the critical configurations it gives is below `a^v_0` and the threshold `regAvgSmallConst` of the
classes, then for real `B'` near `0`

`A(e^{ia₀𝓗(B')}U_{n+1}) = A(e^{ia₀𝓗_d(𝔟)}U_{n+1})`,

`𝔟 = a_n⁻¹ B'` the constraint field of the move (`stepChartRows`) and `𝓗_d` the critical solution
of the chart (`retainedCriticalSolution`): both configurations are minimal for the moved data, up
to a gauge transformation.  The action is read through its real part.  The constant `a₅` of the
chart is positive, as the Core's constants are: `NearbyClause` assumes `n_b(𝔟) ≤ a₅` and is
vacuous for `a₅ < 0`, and then nothing pins down the chart.  Upstream's
`RetainedUnit.action_fluctuation` (with `step_min_at` and `row_moved`) carries out this argument
with its own numbers. -/
theorem eventually_action_expMul_eq_action_moveC [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) {a₀v a₁v B₃ ε₁ : ℝ} {Mc : ℕ} {V : Data G S}
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hold : MinimalOrbit hr (D.truncate n) Finset.univ hG a₀v a₁v B₃) {a₈ B₆ δ : ℝ}
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size} (ha₈ : 0 < a₈)
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D Finset.univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗)
    {m : ℕ} (hm : m ≤ D.toSeqDom.mM) {Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
      ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
      (Cpf * (max B₃ 0 * ε₁)) a₄ B_H C₆}
    (hV : NearbyClause hG _ d (max B₃ 0 * ε₁) Cpf a₅ B₅ c₄ cb CJ) (ha₅ : 0 < a₅)
    (hs₁ : (S.L : ℝ) * B₅ * (Cpf * (max B₃ 0 * ε₁)) < c₄)
    (hs₂ : (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁)) < cb)
    (hs₃ : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * (max B₃ 0 * ε₁)) < 1)
    (hs₄ : (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁)) < a₀v)
    (hs₅ : (1 + CJ) * (1 + 10 * B₅) * (Cpf * (max B₃ 0 * ε₁)) < regAvgSmallConst G r S.L) :
    ∀ᶠ Y in 𝓝 0,
      (CoreLean.action (CoreLean.expMul (S.spacing 0 : ℂ)
          (𝓗 fun c ↦ LieSpace.toLieC hG (D.stepFineMove hG n hn Y c))
          (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V))).re =
        (CoreLean.action (AverageHolo.moveC
          ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
          (aC (oldSeq (reblockOf D.toSeqDom m hm) n) •
            retainedCriticalSolution d (D.stepChartRows hG hn hm Y)))).re := by
  sorry

end Rows

variable [CompactSpace G.carrier]

/-- **The linear term is the pairing with the current of the unit lattice** (Core,
`prop:action-fluctuation`, `def:unit-form`, `eq:unit-form`): for a compact connected `G` and every
`L` there is a block size `M_c` such that for the numbers of `thm:minimiser` there is a bound
`ε₀ > 0` with the following property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`,
for every block exponent `m ≤ e` and every function `B'` on the fine bonds `𝖻(𝒪)`,

`⟨H₁𝔟, J(U_{n+1})⟩ = ⟨H₁ embed(B'), 𝐉⟩`,

the left side with upstream's operator `H₁` of the old sequence regarded with the block size
`L^m` on the Dirichlet domain the torus (`linPart`), at the background `U_{n+1}` of the mean rule
and the constraint field `𝔟 = a_n⁻¹ B'` (`stepChartRows`), the right side the pairing with the
current of the data of the step at the background (`UnitFormData.currentPairing`).  The operators
of the two sides agree (the Core's averages are upstream's holomorphic ones on the cones,
`PairConcrete.Data.AgreesWithHolomorphic`; the block size does not enter, upstream's
`RetainedUnit.liftOne_reblock` and `RetainedUnit.current_reblock`), and `𝔟` is `embed(B')` on the
bonds of the layers (`RetainedUnit.embB_eq_extend`). -/
theorem exists_linPart_stepChartRows_eq [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∀ {m : ℕ} (hm : m ≤ D.toSeqDom.mM) (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG),
          linPart (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
              ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
              (D.stepChartRows hG hn hm Y) =
            (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).currentPairing
              hG (lieForm hG _ Y) := by
  sorry

/-- **The quadratic term is half the first term of the form of the unit lattice** (Core,
`prop:action-fluctuation`, `eq:unit-first-term`, `thm:landau-operators`(iv)): for a compact
connected `G` and every `L` there is a block size `M_c` such that for the numbers of
`thm:minimiser` there is a bound `ε₀ > 0` with the following property.  In the setting of a step
of the order `n` with `ε₁ ≤ ε₀`, for every block exponent `m ≤ e` and every function `B'` on the
fine bonds `𝖻(𝒪)`,

`½ ⟨H₁𝔟, (Δ(U_{n+1}) - Δ'_π - Δ^{(2)}_π) H₁𝔟⟩ = ½ ⟨embed(B'), ((QG₁Q^*)⁻¹ - 𝖺) embed(B')⟩`,

the left side with upstream's operators of the old sequence regarded with the block size `L^m` on
the Dirichlet domain the torus at the background `U_{n+1}` of the mean rule and the constraint
field `𝔟 = a_n⁻¹ B'` (`quadPart`), the right side half the first term of the form of the unit
lattice at the data of the step at the background (`unitFormBlock`).  By `eq:unit-first-term` the
left side is `½ (⟨𝔟, ((QG₁Q^*)⁻¹ - 𝖺) 𝔟⟩ - ⟨RD^*H₁𝔟, RD^*H₁𝔟⟩)`, and `RD^*H₁ = 0` at the
background (`thm:landau-operators`(iv)): upstream's `RetainedUnit.firstForm_eq_gamma`.  The block
size does not enter (upstream's `RetainedUnit.gammaOp_reblock`, `RetainedUnit.firstOp_reblock`). -/
theorem exists_quadPart_stepChartRows_eq [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → ε₁ ≤ ε₀ →
        ∀ {m : ℕ} (hm : m ≤ D.toSeqDom.mM) (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG),
          quadPart (S := oldSeq (reblockOf D.toSeqDom m hm) n) hG
              ((D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V).cast D.size_eq_N0)
              (D.stepChartRows hG hn hm Y) =
            unitFormBlock hG
              (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V)
              (lieForm hG _ Y) (lieForm hG _ Y) / 2 := by
  sorry

end WilsonLoop.DomainSeq

end CoreLean
