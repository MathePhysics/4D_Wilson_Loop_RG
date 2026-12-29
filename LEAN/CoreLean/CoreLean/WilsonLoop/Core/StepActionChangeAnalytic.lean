module

public import CoreLean.CubicGradient
public import CoreLean.WilsonLoop.Core.MeanChainsRegular
public import CoreLean.WilsonLoop.Core.StepActionChange
public import CoreLean.WilsonLoop.Core.StepRemainderAnalytic

/-!
# The change of the action of a step is real analytic

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the change of the action and the gauge fixing

`E(g; A) = A(U_n(e^{iB'(gA)}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`

(`DomainSeq.stepActionChange`) is real analytic in the fluctuation at `A = 0`, for the mean rule:
the step "`E_g` is real analytic" of the proof of `lem:remainder-local`(i).  With the Taylor
polynomial of `E(1; ·)` this gives `𝐏_g(1; A) = O(‖A‖³)` (`isBigO_stepActionRemainder_one`,
`Core/StepActionChangeTaylor.lean`).

* **The action.**  Near `A = 0` the move `B'(gA)` lies in the polydisc of the field `𝓗` of the
  moves of `prop:action-fluctuation`, so that `A(U_n(e^{iB'}V^{(n)})) = A(e^{ia₀𝓗(B')}U_{n+1})`
  (`IsStepMoveField.action_orderBackground_eq`): a holomorphic function (`𝓗` is holomorphic, and
  `A ↦ A(e^{iaA}U)` is entire, `analyticAt_action_expMul`) of the real analytic move `B'(gA)`
  (`IsStepCoordinateSetting.analyticAt_stepMove`, from `thm:fluctuation-coordinates`).
* **The gauge fixing.**  The moved field `e^{iB'(gA)}V^{(n)}` is an analytic family
  (`IsStepCoordinateSetting.analyticFamilyAt_stepMovedField`), and at `A = 0` it is `V^{(n)}`, which
  lies in the domain of the mean at the points of `Γ_{n+1}`
  (`IsStepSetting.meanDomain_evaluationField`, from `prop:regular-averages`(ii) and
  `lem:group-mean`); the gauge-fixing function of the mean rule is analytic along such families
  (`TransportRule.analyticAt_gaugeFixingFunction_mean`).

## Main statements

* `DomainSeq.IsStepCoordinateSetting.analyticAt_stepMove`,
  `DomainSeq.IsStepCoordinateSetting.analyticFamilyAt_stepMovedField`: the move `B'(gA)` and the
  moved field `e^{iB'(gA)}V^{(n)}` are real analytic in the fluctuation.
* `DomainSeq.IsStepSetting.plaqDev_evaluationField_le`: the plaquettes of `V^{(n)}` in `Ω_{n+1}`
  are at most `2 max(B₃, 0) ε₁/L²`.
* `DomainSeq.IsStepSetting.meanDomain_evaluationField`: `V^{(n)}` lies in the domain of the mean of
  the radius `ϱ_m/2` at the points whose block has its centre in `Ω_{n+1}`.
* `DomainSeq.IsStepMoveField.analyticAt_re_action_expMul`: `A(e^{ia𝓗(Z)}U)` is real analytic along
  real analytic moves `Z` in the polydisc of `𝓗`.
* `DomainSeq.IsSmallStepData.analyticAt_stepActionChange`: `E(g; ·)` is real analytic at `0`, for
  a step with small data and the mean rule.
* `DomainSeq.exists_analyticAt_stepActionChange`: the same, with the thresholds of the Core.

## References

* Core, `lem:remainder-local`(i) (proof), `prop:action-fluctuation`, `thm:background-field`(ii),
  `thm:fluctuation-coordinates`, `eq:coordinates-constant`, `eq:gauge-fixing-function`,
  `lem:group-mean`, `prop:regular-averages`(ii), `def:unit-form`.
-/

@[expose] public section

open Finset Asymptotics Filter Metric

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **Half the radius of the mean at plaquettes of the size `2a/L²`**: for `r ≥ 0`, `L ≥ 2` and
`2a ≤ c₂`, `√N · 6h² · 2a/L² ≤ ϱ_m/2`, `h = (L - 1)/2`
(`sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst` at `2a`). -/
theorem sqrt_mul_le_meanRadiusOf_div_two_of_two_mul_le_regAvgSmallConst [NeZero N]
    {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {a : ℝ} (hr : 0 ≤ r)
    (hL : 2 ≤ L) (h : 2 * a ≤ regAvgSmallConst G r L) :
    Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (a / (L : ℝ) ^ 2))) ≤
      meanRadiusOf r / 2 := by
  have hρ := sqrt_mul_le_meanRadiusOf_of_le_regAvgSmallConst (G := G) hr hL h
  have e : 2 * (2 * a / (L : ℝ) ^ 2) = 2 * (2 * (a / (L : ℝ) ^ 2)) := by ring
  rw [e] at hρ
  linarith

namespace DomainSeq

/-! ### The move and the moved field are analytic in the fluctuation -/

section Coordinates

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {a₈ : ℝ}

/-- **The move `B'(gA)` is real analytic in the fluctuation** (Core,
`thm:fluctuation-coordinates`): at a step whose field `V^{(n)}` is a setting of the coordinates,
for a radius `a₈` of the coordinates (`(2 + 4L³C_ul) a₈ ≤ a₇`, `eq:coordinates-constant`), the move
`A ↦ B'(gA)` (`stepMove`) is real analytic at every `A` with `‖gA‖_∞ < a₈`
(`IsCoordinateSetting.analyticAt_linearisedForm`, at the constant family `V^{(n)}`). -/
theorem IsStepCoordinateSetting.analyticAt_stepMove
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    (ha₈ : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (g : ℝ)
    {A : D.StepFluct hG n hn}
    (hgA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds (g • A)‖ < a₈) :
    AnalyticAt ℝ (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g) A := by
  have hF := (((IsCoordinateSetting.analyticAt_linearisedForm (E := ℝ) (p₀ := 0)
    (V := fun _ ↦ D.stepReference hr hG 𝔱 a₀v a₁v n hn V) hr S.odd_L
    (S.three_le_cellNum_succ hn) (fun _ _ ↦ analyticAt_const) (.of_forall fun _ ↦ hS) ha₈
    hgA).comp_of_eq (analyticAt_const.prod (analyticAt_id.const_smul (c := g)))
    (x := A) rfl).lieRestrict (hG := hG) (T := (D.stepCoordinateSets n hn).fine))
  exact ((D.stepFineMove hG n hn).toContinuousLinearMap.analyticAt _).comp hF

/-- **The moved field `e^{iB'(gA)}V^{(n)}` is an analytic family in the fluctuation** (Core,
`thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`): at a step whose field `V^{(n)}` is a
setting of the coordinates, for a radius `a₈` of the coordinates, the field of the fluctuation
(`stepMovedField`) is a real analytic family at every `A` with `‖gA‖_∞ < a₈`
(`IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord`, at the constant family `V^{(n)}`). -/
theorem IsStepCoordinateSetting.analyticFamilyAt_stepMovedField
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V)
    (ha₈ : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) (g : ℝ)
    {A : D.StepFluct hG n hn}
    (hgA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds (g • A)‖ < a₈) :
    GField.AnalyticFamilyAt (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g) A := by
  have h := (IsCoordinateSetting.analyticFamilyAt_glue_fluctCoord (E := ℝ) (p₀ := 0)
    (V := fun _ ↦ D.stepReference hr hG 𝔱 a₀v a₁v n hn V) hr S.odd_L
    (S.three_le_cellNum_succ hn) (fun _ _ ↦ analyticAt_const) (.of_forall fun _ ↦ hS) ha₈
    hgA).comp (f := fun A : D.StepFluct hG n hn ↦ ((0 : ℝ), g • A))
    (analyticAt_const.prod (analyticAt_id.const_smul (c := g)))
  simpa only [GField.AnalyticFamilyAt, stepMovedField, GField.toConfig_cast] using
    Config.AnalyticFamilyAt.cast h (S.L_mul_cellNum_succ (by omega))

end Coordinates

/-! ### `V^{(n)}` lies in the domain of the mean -/

section MeanDomain

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ε₁ : ℝ}

/-- **The plaquettes of `V^{(n)}` in `Ω_{n+1}`** (Core, `prop:regular-averages`(ii) at the
background of a step): in the setting of a step with `L ≤ M_c` and `2 max(B₃, 0) ε₁ ≤ c₂`, the
plaquettes of `V^{(n)} = M^n(U_{n+1})` with corners in `Ω_{n+1}` are at most `2 max(B₃, 0) ε₁/L²`:
those of `U_{n+1}` in `Ω_{n+1}` are at most `max(B₃, 0) ε₁ (a₀/a_{n+1})²`
(`IsStepSetting.mem_regularFields_max_stepBackgroundField`), and the averages double the bound
(`plaqDev_fieldAverage_le_two_mul_of_le`). -/
theorem IsStepSetting.plaqDev_evaluationField_le
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    (p : Site (S.cellNum n) × Fin 4 × Fin 4)
    (hp : DomainSeq.plaqCornerSites n (by omega) p ⊆ D.Ω (n + 1)) :
    (plaqDev (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V) p : ℝ) ≤
      2 * (max B₃ 0 * ε₁ / (S.L : ℝ) ^ 2) := by
  have hα := hset.max_mul_nonneg
  have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  have hplaq := HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hα
    (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱) hn
  have hαL : max B₃ 0 * ε₁ / (S.L : ℝ) ^ 2 ≤ max B₃ 0 * ε₁ := div_le_self hα hL2
  rw [evaluationField_eq_fieldAverage]
  refine plaqDev_fieldAverage_le_two_mul_of_le S hr hn (D.isUnion_cells hn) (n := n)
    n.le_succ (by positivity) (by linarith) (fun x ν σ hx ↦ (hplaq.plaqDev_le hx).trans_eq ?_)
    le_rfl p hp
  rw [Scales.mul_spacing_zero_div_succ_sq]

/-- **`V^{(n)}` lies in the domain of the mean at `Γ_{n+1}`** (Core, `def:unit-form`: "the
transports `V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, are defined"; `lem:group-mean`,
`prop:regular-averages`(ii)): in the setting of a step with `L ≤ M_c` and
`2 max(B₃, 0) ε₁ ≤ c₂` (`regAvgSmallConst`), for every rule, the field `V^{(n)} = M^n(U_{n+1})`
lies in the domain of the mean of the radius `ϱ_m/2` at every site of `T^{(n)}` whose block of
order one has its centre in `Ω_{n+1}`: its plaquettes there are at most `2 max(B₃, 0) ε₁/L²`
(`IsStepSetting.plaqDev_evaluationField_le`), and `Scales.meanDomain_of_plaqBoundHS` applies. -/
theorem IsStepSetting.meanDomain_evaluationField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (hsmall : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S)
    {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).centre
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∈ D.Ω (n + 1)) :
    S.MeanDomain hn (meanRadiusOf r / 2)
      (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V).toConfig z :=
  S.meanDomain_of_plaqBoundHS hn (GField.isGaugeField_toConfig _)
    (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hn
      (((D.isUnion_cells hn).centre_mem_iff _).1 hz)
      fun p hp ↦ hset.plaqDev_evaluationField_le hLMc hsmall 𝔱 p hp)
    (by have := hset.max_mul_nonneg; positivity)
    (sqrt_mul_le_meanRadiusOf_div_two_of_two_mul_le_regAvgSmallConst hr.pos.le
      (S.three_le_L.trans' (by norm_num)) hsmall)
    (by linarith [meanRadiusOf_le_inv_1024 r])

end MeanDomain

/-! ### The action along the moves of `prop:action-fluctuation` -/

section Action

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {a₀v a₁v : ℝ} {n : ℕ} {hn : n ≤ S.k} {V : Data G S}
  {U : GField G S.size} {a₈ B₆ δ : ℝ}
  {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}

/-- **The action is real analytic along real analytic moves in the polydisc of `𝓗`** (Core,
`prop:action-fluctuation` with `thm:background-field`(ii)): for a field `𝓗` of the moves
(`IsStepMoveField`) and a real analytic family `Z` of moves with values in `𝔤^c` whose value at
`p₀` lies in the polydisc of `𝓗`, `p ↦ Re A(e^{ia𝓗(Z(p))}U')` is real analytic at `p₀`, for every
configuration `U'` and every `a`: `𝓗` is holomorphic on the polydisc, and `A ↦ A(e^{iaA}U')` is
entire (`analyticAt_action_expMul`). -/
theorem IsStepMoveField.analyticAt_re_action_expMul
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 𝓗) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG} {p₀ : E} (hZ : AnalyticAt ℝ Z p₀)
    (hp₀ : Z p₀ ∈ ball 0 a₈) (a : ℂ) (U' : Config N S.size) :
    AnalyticAt ℝ (fun p ↦ (CoreLean.action (CoreLean.expMul a (𝓗 (Z p)) U')).re) p₀ :=
  (Complex.reCLM.analyticAt _).comp
    ((((analyticAt_action_expMul a U' (𝓗 (Z p₀))).comp
      (h𝓗.analyticOnNhd _ hp₀)).restrictScalars (𝕜 := ℝ)).comp hZ)

end Action

/-! ### `E(g; ·)` is real analytic at `0` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The gauge fixing `𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` is real analytic at `0`** (Core,
`eq:gauge-fixing-function`, `lem:group-mean`), for a step with small data and the mean rule, for
every `g`: the moved field is an analytic family
(`IsStepCoordinateSetting.analyticFamilyAt_stepMovedField`) which is `V^{(n)}` at `0`, in the domain
of the mean (`IsStepSetting.meanDomain_evaluationField`), and the gauge-fixing function of the mean
rule is analytic along such families
(`TransportRule.analyticAt_gaugeFixingFunction_mean`). -/
theorem IsSmallStepData.analyticAt_stepGaugeFixing {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ε₁ : ℝ}
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    AnalyticAt ℝ (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g) 0 := by
  have hS := h.isStepCoordinateSetting
  have hc : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds
      (g • (0 : D.StepFluct hG n hn))‖ < coordinateRadius r S.L := by
    simpa using coordinateRadius_pos hr.pos S.L_pos
  exact TransportRule.analyticAt_gaugeFixingFunction_mean hr hG hn _
    (hS.analyticFamilyAt_stepMovedField (mul_coordinateRadius_le hr.pos S.L_pos) g hc)
    (half_lt_self (meanRadiusOf_pos hr.pos)) fun z hz ↦ by
      rw [stepMovedField_zero hS]
      exact h.isStepSetting.meanDomain_evaluationField h.L_le h.two_mul_le _
        (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)

/-- **`E(g; ·)` is real analytic at `0`** (Core, the proof of `lem:remainder-local`(i): "`E_g` is
real analytic"), for a step with small data (`IsSmallStepData`: in particular
`2 max(B₃, 0) ε₁ ≤ c₂`, the smallness of `prop:regular-averages`(ii) at which the transports of
`def:unit-form` are defined at the background) and the mean rule, given a field `𝓗` of the moves of
`prop:action-fluctuation` at `U_{n+1}`, for every `g`.

Near `0` the move `B'(gA)` lies in the polydisc of `𝓗` (`stepMove_zero`,
`IsStepCoordinateSetting.analyticAt_stepMove`), so that
`A(U_n(e^{iB'}V^{(n)})) = A(e^{ia₀𝓗(B')}U_{n+1})` (`IsStepMoveField.action_orderBackground_eq`),
real analytic (`IsStepMoveField.analyticAt_re_action_expMul`); the gauge-fixing function is real
analytic along the moved field (`TransportRule.analyticAt_gaugeFixingFunction_mean`), which is
`V^{(n)}` at `0`, in the domain of the mean (`IsStepSetting.meanDomain_evaluationField`). -/
theorem IsSmallStepData.analyticAt_stepActionChange {r : ℝ} {hr : G.IsLogRadius r} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ε₁ : ℝ}
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁)
    {a₈ B₆ δ : ℝ} (ha₈ : 0 < a₈)
    {𝓗 : (Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) → Form1 N S.size}
    (h𝓗 : D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
      (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V) a₈ B₆ δ 𝓗)
    (g : ℝ) :
    AnalyticAt ℝ (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g) 0 := by
  have hS := h.isStepCoordinateSetting
  have hL := S.L_pos
  have hc : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds
      (g • (0 : D.StepFluct hG n hn))‖ < coordinateRadius r S.L := by
    simpa using coordinateRadius_pos hr.pos hL
  have hcR := mul_coordinateRadius_le hr.pos hL
  -- the moves `B'(gA)`, with values in `𝔤^c`, and their polydisc
  set Z : D.StepFluct hG n hn → Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG :=
    fun A c ↦ LieSpace.toLieC hG (D.stepMove hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn
      V g A c)
  have hZ : AnalyticAt ℝ Z 0 := analyticAt_pi_iff.2 fun c ↦ ((LieSpace.toLieC hG).analyticAt _).comp
    (analyticAt_pi_iff.1 (hS.analyticAt_stepMove hcR g hc) c)
  have hZ0 : Z 0 = 0 := by
    funext c
    simp [Z, stepMove_zero hS]
  have hball : ∀ᶠ A in 𝓝 0, Z A ∈ ball 0 a₈ :=
    hZ.continuousAt.preimage_mem_nhds (by rw [hZ0]; exact ball_mem_nhds _ ha₈)
  have hact := h𝓗.analyticAt_re_action_expMul hZ (by rw [hZ0]; exact mem_ball_self ha₈)
    (S.spacing 0 : ℂ)
    (stepBackgroundField hr D univ hG (TransportRule.mean S hr hG) a₀v a₁v V).toConfig
  have hGF := h.analyticAt_stepGaugeFixing g
  have hconst : AnalyticAt ℝ (fun _ : D.StepFluct hG n hn ↦ (CoreLean.action
      (D.stepBackground hr hG (TransportRule.mean S hr hG) a₀v a₁v V)).re) 0 := analyticAt_const
  refine ((hact.sub hconst).add hGF).congr ?_
  filter_upwards [hball] with A hA
  rw [stepActionChange, stepOldBackground_eq_orderBackground,
    h𝓗.action_orderBackground_eq (h.isStepSetting.two_mul_L_le h.L_le) h.minimalOrbit_truncate _
      hA (D.isLevelMove_stepMove hr hG _ a₀v a₁v n hn V g A)]
  rfl

/-- **`E(1; ·)` is real analytic at `0`** (Core, the proof of `lem:remainder-local`(i): "`E_g` is
real analytic", from `prop:action-fluctuation`, `thm:background-field`(ii),
`thm:fluctuation-coordinates` and `lem:group-mean`): for a connected `G` and `L ≥ 28` there is a
block size `M_c` such that for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the following property.  In the setting of
a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, and
for the mean rule, `A ↦ E(1; A)` is real analytic at `A = 0`
(`IsSmallStepData.analyticAt_stepActionChange` in the regime of `exists_stepActionChange_regime`).
-/
theorem exists_analyticAt_stepActionChange [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        AnalyticAt ℝ
          (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1) 0 := by
  obtain ⟨Mc, B₆, δ, h⟩ := exists_stepActionChange_regime hG hL
  refine ⟨Mc, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨a₈, ha₈, ε₀, hε₀, h⟩ := h hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨ε₀, hε₀, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  obtain ⟨hsmall, 𝓗, h𝓗⟩ := h hSL hn hset hold hε (TransportRule.mean S hr hG)
  exact hsmall.analyticAt_stepActionChange ha₈ h𝓗 1

end DomainSeq

end CoreLean.WilsonLoop
