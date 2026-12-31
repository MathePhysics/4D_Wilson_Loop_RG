module

public import CoreLean.WilsonLoop.Core.ChainOldActionMeasurable
public import CoreLean.WilsonLoop.Core.TorusBackgroundAnalytic
public import CoreLean.WilsonLoop.Core.StepRemainderAnalytic
public import CoreLean.WilsonLoop.Core.TorusOldActionAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds

/-!
# The regular configurations of the chain form a chain for the analyticity of the old action

The old terms `E(U_n(A)) - E(U_{n+1})` of the exponent of the fluctuation integral of a step
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:localised-action`) are analytic in the data
and the fluctuation because the old families are families of regular terms, analytic in the pairs
(`thm:small-field-step`(i) at the earlier steps, `def:regular-terms`).  The old action is analytic
along chains of configurations and data (`IsOldActionAnalyticChain`,
`Core/TorusOldActionAnalytic.lean`); this file shows that the regular configurations of the levels
of a torus of the chain and their averages form one, in the regime, for small regular constants
and thresholds, from the analyticity of the objects of a step at the regular data.

## Main definitions

* `ZeroCouplingSetting.chainRegularAbove`: the regular configurations of the levels `≥ j`.

## Main statements

* `ZeroCouplingSetting.eventually_isOldActionAnalyticChain_chainRegularData`: in the regime, the
  regular configurations of the levels and their averages form a chain for the analyticity of the
  old action.
  `Core/StepFunctionalAnalytic.lean` derives from it the analyticity of the old terms of the step
  (`ZeroCouplingSetting.eventually_analyticAt_stepOldActionSub`).

The analytic inputs at the regular data are general statements on the levels of the tori of the
chain, with their labels:
* `isRegularData_of_mem_chainRegularData` (Core `prop:regular-averages`(ii)): the data of the
  regular configurations are regular with the constant `2α`, at every level.
* `eventually_analyticFamilyAt_fieldAverage_chainRegularLevel` (Core `lem:average-domain`(ii),
  `prop:relative-average-order`(i)): the averages are analytic along the families through the
  regular configurations, from `analyticAt_fieldAverage_apply_of_avgLoopsLtInBelow` and
  `exists_avgLoopsLtInBelow_of_mem_regularFields` (Core `lem:average-domain`(i),
  `prop:regular-averages`(ii));
* `eventually_analyticFamilyAt_torusBackground_chainRegularData` (Core
  `thm:background-field`(iii)): the background is analytic along the families through the regular
  data, from `MinimiserConstants.exists_analyticFamilyAt_torusBackground`;
* `eventually_torusBackground_mem_chainRegularLevel` (Core `thm:background-field`(iii),
  `def:regular-fields`(i), `def:regular-data`): near a regular datum the backgrounds are regular,
  with twice the constant: they are minimal configurations of their averages
  (`torusAverageMinimiser_torusBackground`), and regular fields
  (`eventually_torusBackground_mem_regularFields`), the minimal configuration being continuous in
  the data (`IsMinimalOrbit.exists_continuousAt_torusBackground`) and `𝔘(α)` lying in the interior
  of `𝔘(2α)` (`eventually_mem_regularFields_of_lt`);
* `eventually_analyticAt_chainGaussForm` (Core `thm:unit-lattice`(iii)) and
  `eventually_analyticAt_chainNormalisation` (Core `eq:gaussian-normalisation`): the form `Γ` and
  the Gaussian normalisation are analytic along the families through the regular data, from the
  statements on every step of a torus `exists_analyticAt_unitRealForm_torusUnitData`,
  `exists_analyticAt_unitQcLie_torusUnitData` and
  `analyticAt_gaussianNormalisation_of_isRealUnitAverage`, which also give their versions at the
  data `e^{iB}` near `B = 0` of the last level (`analyticAt_stepGaussForm`,
  `analyticAt_levelNormalisation_levelMinimiser`);
* `eventually_analyticFamilyAt_chainReference` (Core `eq:evaluation-field`) and
  `eventually_isCoordinateSetting_chainReference` (Core `prop:unit-linearising`(iv)): the
  reference fields are analytic, and settings of the coordinates, along the families through the
  regular data, the data near regular data being regular
  (`eventually_isRegularData_of_mem_chainRegularData`) and so in the setting of a step
  (`DomainSeq.exists_isNearTrivialWith_stepBackground_of_le`); so the moved field is analytic
  (`eventually_analyticFamilyAt_chainMovedField`, from `analyticFamilyAt_torusMovedField`), and
  so is the moved minimiser (`eventually_analyticFamilyAt_chainMovedMinimiser`, Core
  `thm:background-field`(iii), `thm:fluctuation-coordinates`), the moved field at the base being
  a small move of regular data;
* `exists_meanDomain_chainMovedField`, `eventually_meanDomain_chainMovedField` (Core
  `lem:moved-transports`(iii)): the moved fields of
  the regular data lie in the domain of the mean, being small moves of data with small plaquettes
  (`Scales.meanDomain_move_of_plaqDev_le`);
* `eventually_analyticAt_chainRemainder` (Core `eq:fluctuation-weight`,
  `def:fluctuation-remainder`): the remainder is analytic along the families through the regular
  data, from `analyticAt_torusRemainder`, `analyticAt_log_torusJacobianRatio` and
  `TransportRule.analyticAt_gaugeFixingFunction_mean`.

The step versions at the data `e^{iB}` near `B = 0` of the last level
(`eventually_analyticFamilyAt_stepMovedMinimiser`, `eventually_analyticAt_stepRemainder`) are
derived from the same general statements on a torus (`Core/StepRemainderAnalytic.lean`).

## Implementation notes

* **The sets.**  The configurations of the chain at the level `j` are the regular configurations
  of the levels `p ≥ j` (`chainRegularAbove`): the background `U_{j+1}(M^{j+1} U) = U` of the
  averages of a regular configuration of the level `j + 1` is regular at that level, and the moved
  minimisers are regular at the level `j` (`eventually_mapsTo_chainRegularLevel`); the averages of a
  regular configuration of a level `p` are data of the regular configurations of the levels
  `i ≤ p` (`exists_mem_torusAveragesIn_chainRegularData`).

## References

* Core `thm:small-field-step`(i), `def:regular-terms`, `def:pair-space`, `def:regular-data`,
  `prop:regular-averages`, `prop:unit-linearising`(iv), `lem:moved-transports`(iii),
  `def:regular-fields`(i), `thm:background-field`(iii), `thm:fluctuation-coordinates`,
  `thm:unit-lattice`(i), (iii),
  `lem:average-domain`(ii),
  `eq:fluctuation-weight`, `eq:gaussian-normalisation`.
-/

@[expose] public section

universe u

open Filter Set

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ZeroCouplingSetting

variable {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The regular configurations of the levels `≥ j`** of the torus `𝕋_m` of the chain, with the
constant `α` (`chainRegularLevel`). -/
def chainRegularAbove (n m : ℕ) (α : ℝ) (j : ℕ) : Set (GField G (P.chainScales n m).size) :=
  {U | ∃ p, ∃ hp : p ≤ (P.chainScales n m).k, j ≤ p ∧ U ∈ P.chainRegularLevel n m α p hp}

/-- A regular configuration of a level `p ≥ j` is a regular configuration of the levels `≥ j`. -/
theorem mem_chainRegularAbove {n m : ℕ} {α : ℝ} {j p : ℕ} {hp : p ≤ (P.chainScales n m).k}
    (hjp : j ≤ p) {U : GField G (P.chainScales n m).size}
    (hU : U ∈ P.chainRegularLevel n m α p hp) : U ∈ P.chainRegularAbove n m α j :=
  ⟨p, hp, hjp, hU⟩

/-- The regular configurations of the levels `≥ j` decrease with `j`. -/
theorem chainRegularAbove_anti {n m : ℕ} {α : ℝ} {i j : ℕ} (hij : i ≤ j) :
    P.chainRegularAbove n m α j ⊆ P.chainRegularAbove n m α i :=
  fun _ ⟨p, hp, hjp, hU⟩ ↦ ⟨p, hp, hij.trans hjp, hU⟩

/-- **The data of the regular configurations are regular with the constant `2α`** (Core
`def:regular-data`, `prop:regular-averages`(ii)), at every level, the level zero included. -/
theorem isRegularData_of_mem_chainRegularData {n m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hc : α ≤ regAvgSmallConst G P.r L) {j : ℕ} (hj : j ≤ (P.chainScales n m).k)
    {W : GField G ((P.chainScales n m).cellNum j)} (hW : W ∈ P.chainRegularData n m α j) :
    IsRegularData P.isLogRadius
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj)
      Finset.univ (Data.ofLayer j W) (2 * α) := by
  obtain ⟨_, U, hU, rfl⟩ := hW
  exact DomainSeq.isRegularData_torus_ofLayer_fieldAverage hj hα hc hU.2

/-- **Near a datum of the regular configurations the data are regular** (Core `def:regular-data`,
`prop:regular-averages`(ii)): for `0 ≤ α ≤ c₂`, along a family `W` of fields of the level `j`
continuous at `p₀` with `W(p₀)` a datum of the regular configurations of the level `j` with the
constant `α`, the data `W(q)` are regular with every constant `ε > 2α` for `q` near `p₀`: the data
`W(p₀) = M^j U` are regular with `2α` (`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`), and
so stay regular with `ε` (`DomainSeq.eventually_isRegularData_torus_ofLayer`). -/
theorem eventually_isRegularData_of_mem_chainRegularData {n m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hαc : α ≤ regAvgSmallConst G P.r L) {j : ℕ} (hj : j ≤ (P.chainScales n m).k) {E : Type*}
    [TopologicalSpace E] {W : E → GField G ((P.chainScales n m).cellNum j)} {p₀ : E}
    (hW : ContinuousAt W p₀) (hW₀ : W p₀ ∈ P.chainRegularData n m α j) {ε : ℝ}
    (hε : 2 * α < ε) :
    ∀ᶠ q in 𝓝 p₀, IsRegularData P.isLogRadius
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj) Finset.univ
      (Data.ofLayer j (W q)) ε := by
  exact DomainSeq.eventually_isRegularData_torus_ofLayer P.isLogRadius hW
    (P.isRegularData_of_mem_chainRegularData hα hαc hj hW₀) hε

/-! ### The analytic inputs at the regular data -/

/-- **The averages are analytic along the analytic families through the regular configurations**
(Core, `lem:average-domain`(ii), `prop:relative-average-order`(i): `M^j` is holomorphic on the
configurations whose loops of the averages are small, and the regular configurations have small
loops at all levels), in the regime: there is `α₀ > 0` such that on every torus of the chain,
for every regular configuration `U` of a level `p` with a constant
`0 < α ≤ α₀`, every level `j ≤ p` and every family of fields `V` analytic at `p₀` with
`V(p₀) = U`, the averages `M^j(V(q))` form an analytic family at `p₀`
(`exists_avgLoopsLtInBelow_of_mem_regularFields`, `GField.AnalyticFamilyAt.fieldAverage`).  At
`U = 1` it is `analyticAt_fieldAverage_apply`. -/
theorem eventually_analyticFamilyAt_fieldAverage_chainRegularLevel [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ p (hp : p ≤ (P.chainScales n m).k), ∀ U ∈ P.chainRegularLevel n m α p hp,
      ∀ j (hj : j ≤ p) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {V : E → GField G (P.chainScales n m).size} {p₀ : E}, GField.AnalyticFamilyAt V p₀ →
        V p₀ = U → GField.AnalyticFamilyAt
          (fun q ↦ fieldAverage (P.chainScales n m) P.isLogRadius j (hj.trans hp) (V q)) p₀ := by
  refine Eventually.of_forall fun P ↦ ?_
  obtain ⟨α₀, hα₀, h⟩ :=
    exists_avgLoopsLtInBelow_of_mem_regularFields G.lieInput_of_compactSpace P.isLogRadius L
  refine ⟨α₀, hα₀, fun α hα hαα₀ n m p hp U hU j hj E _ _ V p₀ hV hV₀ ↦ ?_⟩
  refine hV.fieldAverage P.isLogRadius ?_ (hj.trans hp)
  rw [hV₀]
  exact (h rfl hp hα.le hαα₀ U hU.2).mono hj

/-- **The background is analytic along the analytic families through the regular data** (Core,
`thm:background-field`(iii) at a regular base), in the regime: there is `α₀ > 0` such that on every
torus of the chain, for every datum `W` of the regular configurations
of a level `j` with a constant `0 < α ≤ α₀` and every family of fields `W(q)` of the level `j`
analytic at `p₀` with `W(p₀) = W`, the minimal configurations `U_j(W(q))` form an analytic family at
`p₀`: the data `W = M^j U` are regular (`isRegularData_torus_ofLayer_fieldAverage`) and
`W(p₀) = W` is their move by `0` (`MinimiserConstants.exists_analyticFamilyAt_torusBackground`). -/
theorem eventually_analyticFamilyAt_torusBackground_chainRegularData [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j ≤ (P.chainScales n m).k), ∀ W ∈ P.chainRegularData n m α j,
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {W' : E → GField G ((P.chainScales n m).cellNum j)} {p₀ : E},
        GField.AnalyticFamilyAt W' p₀ → W' p₀ = W → GField.AnalyticFamilyAt
          (fun q ↦ torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W' q)) p₀ := by
  obtain ⟨Mc, hgen⟩ :=
    MinimiserConstants.exists_analyticFamilyAt_torusBackground G (L := L) G.lieInput_of_compactSpace
  filter_upwards [eventually_le_pow_e G L Mc] with P hMc
  obtain ⟨c, hc, hgen⟩ := hgen P.isLogRadius P.isMinimalOrbit
  have hc₂ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  refine ⟨min (c / 2) (regAvgSmallConst G P.r L), lt_min (half_pos hc) hc₂,
    fun α hα hαα₀ n m j hj W hW E _ _ W' p₀ hW' hW'₀ ↦ ?_⟩
  obtain ⟨_, U, hU, rfl⟩ := hW
  -- the data `M^j U` of a regular configuration are regular, with the constant `2α ≤ c`
  have hreg := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hj hα.le
    (hαα₀.trans (min_le_right _ _)) hU.2
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R j hj)
  refine hgen hj hfit (by rw [hfit.L_eq]; exact hMc) P.twentySeven_le_R
    (by linarith [hαα₀.trans (min_le_left _ _)]) hreg 0 (fun _ _ ↦ G.zero_mem_lie)
    (by rw [norm_zero]; exact hc) hW' ?_
  rw [hW'₀, GField.move_zero]

/-- **The reference fields are analytic along the analytic families through the regular data**
(Core, `def:step-setting`(iii), `eq:evaluation-field`: `V^{(j)} = M^j(U_{j+1}(W))`, with
`thm:background-field`(iii) and `lem:average-domain`(ii)), in the regime: there is `α₀ > 0` such
that on every torus of the chain, at every step `j → j + 1`, along
every family `W` of data of the level `j + 1` analytic at `p₀` with `W(p₀)` a datum of the regular
configurations with a constant `0 < α ≤ α₀`, the reference fields `V^{(j)}(W(q))`
(`torusReference`) form an analytic family at `p₀` (`torusReference_eq_fieldAverage`).  At the data
`e^{iB}`, `B` near `0`, of the last level it is `analyticFamilyAt_chainStepReference`. -/
theorem eventually_analyticFamilyAt_chainReference [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) {E : Type u} [NormedAddCommGroup E]
        [NormedSpace ℝ E] {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.AnalyticFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
        GField.AnalyticFamilyAt (fun q ↦ torusReference P.isLogRadius G.lieInput_of_compactSpace
          (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q)) p₀ := by
  filter_upwards [eventually_analyticFamilyAt_torusBackground_chainRegularData.{u},
    eventually_analyticFamilyAt_fieldAverage_chainRegularLevel.{u}]
    with P ⟨α₁, hα₁, hbg⟩ ⟨α₂, hα₂, hfa⟩
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, fun α hα hαα₀ n m j hj E _ _ W p₀ hW hW₀ ↦ ?_⟩
  have hB := hbg α hα (hαα₀.trans (min_le_left _ _)) n m (j + 1) hj (W p₀) hW₀ hW rfl
  obtain ⟨_, U, hU, hUW⟩ := hW₀
  have hBU : torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) hj (W p₀) = U := by
    rw [← hUW]
    exact hU.1
  have hM := hfa α hα (hαα₀.trans (min_le_right _ _)) n m (j + 1) hj U hU j j.le_succ hB hBU
  intro σ w
  simp only [torusReference_eq_fieldAverage, GField.toConfig_cast, Config.cast_apply]
  exact hM _ _

/-- **Near a regular datum, the reference fields are settings of the coordinates** (Core,
`prop:unit-linearising`(iv), the case of a step, `def:coordinate-setting`(ii), (iii)), in the
regime: there is `α₀ > 0` such that on every torus of the chain, at
every step `j → j + 1`, along every family `W` of data of the level `j + 1` continuous at `p₀` with
`W(p₀)` a datum of the regular configurations with a constant `0 < α ≤ α₀`, the reference fields
`V^{(j)}(W(q))` form settings of the coordinates for `q` near `p₀`.  At the data `e^{iB}`, `B` near
`0`, of the last level it is `eventually_isCoordinateSetting_chainStepReference`.

The data `W(p₀) = M^{j+1} U` are regular with the constant `2α`
(`isRegularData_torus_ofLayer_fieldAverage`), so the data `W(q)` are regular with `4α` near `p₀`
(`eventually_isRegularData_of_mem_chainRegularData`); for `α` small the point of the step at the
data `W(q)` is in the setting of a step with small regular data, where the average of the
background satisfies the hypothesis of `lem:unit-average-bond` at every bond of `𝖼'`
(`DomainSeq.exists_isNearTrivialWith_stepBackground_of_le`, `isCoordinateSetting_self_iff`). -/
theorem eventually_isCoordinateSetting_chainReference [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) {E : Type*} [TopologicalSpace E]
        {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.ContinuousFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
        ∀ᶠ q in 𝓝 p₀, IsCoordinateSetting G P.r
          (torusStepSets (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj)
          (torusReference P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q)).toConfig
          (torusReference P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q)).toConfig := by
  refine eventually_regime_iff.2 ⟨1, one_pos, L, fun P _ hL ↦ ?_⟩
  obtain ⟨β, hβ, h⟩ := StepPoint.eventually_smallRegularSteps_iff.1
    (DomainSeq.exists_isNearTrivialWith_stepBackground_of_le P.isLogRadius
      G.lieInput_of_compactSpace L)
  have hB₃ := P.K.B₃_pos
  have ha₁ := P.K.a₁v_pos
  have hc₂ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  -- the constant `ε` of the regularity of the data of the steps, as small as the step needs
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (β / (2 * P.K.B₃))
  have hε : 0 < ε := lt_min (div_pos ha₁ (by positivity)) (div_pos hβ (by positivity))
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (β / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : 2 * P.K.B₃ * ε ≤ β := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (β / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨min (regAvgSmallConst G P.r L) (ε / 4), lt_min hc₂ (by positivity),
    fun α hα hαα₀ n m j hj E _ W p₀ hW hW₀ ↦ ?_⟩
  have h4α : 4 * α ≤ ε := by linarith [hαα₀.trans (min_le_right _ _)]
  -- the data `W(q)` are regular with `4α ≤ ε` near `p₀`
  filter_upwards [P.eventually_isRegularData_of_mem_chainRegularData hα.le
    (hαα₀.trans (min_le_left _ _)) hj hW.continuousAt hW₀ (by linarith : 2 * α < 4 * α)]
    with q hq
  -- the point of the step `j + 1` of the torus at the data `W(q)`, in the setting of a step
  let pt : StepPoint G :=
    { S := P.chainScales n m, e := P.e, e_le_mT := Scales.le_mT_torusChain, R := P.R
      D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hj
      𝔱 := TransportRule.mean _ P.isLogRadius G.lieInput_of_compactSpace, n := j
      succ_le_k := hj, V := Data.ofLayer (j + 1) (W q), a₀v := P.K.a₀v, a₁v := P.K.a₁v
      B₃ := P.K.B₃, ε₁ := 4 * α }
  have hset : pt.IsStepSetting P.isLogRadius G.lieInput_of_compactSpace L :=
    { twentySeven_le_R := P.twentySeven_le_R
      blockSize_le := hL
      Ω_eq_empty := DomainSeq.torus_Ω_of_lt (hp := hj) (Nat.lt_succ_self _)
      minimalOrbit := P.isMinimalOrbit.minimalOrbit_univ
        (P.fitsBlock_chainScales _)
      four_mul_le := by nlinarith
      isRegularData := hq }
  have hnear := h pt rfl L hset le_rfl hB₃.le (by nlinarith [P.K.one_le_B₃]) (by nlinarith)
  refine isCoordinateSetting_self_iff.2 fun c hc ↦ ?_
  obtain ⟨u, A, hA, -⟩ := hnear c hc
  refine ⟨u, A, ?_⟩
  have hV : pt.backgroundData P.isLogRadius G.lieInput_of_compactSpace = _ :=
    StepPoint.backgroundData_eq _ _ _
  rw [hV, DomainSeq.config_stepData_toConfig (hr := P.isLogRadius)] at hA
  exact hA

/-- **The moved field is jointly analytic along the analytic families through the regular data**
(derived; not stated in the Core; from Core `thm:fluctuation-coordinates`,
`eq:fluctuation-coordinates`), in the regime: there are `α₀ > 0` and a threshold `ε > 0` such that
on every torus of the chain, at every step `j → j + 1`, for every
coupling `g > 0` and every threshold `t ≤ ε`, along every family `W` of data of the level `j + 1`
analytic at `p₀` with `W(p₀)` a datum of the regular configurations with a constant
`0 < α ≤ α₀`, the field of the fluctuation `e^{iB'(gA)} V^{(j)}(W(q))` (`torusMovedField`) is a
real analytic family of `(q, A)` at `(p₀, A)` for every `A` with `g ‖A(b)‖ ≤ t`
(`analyticFamilyAt_torusMovedField`).  At the data `e^{iB}` of the last level it is
`eventually_analyticFamilyAt_stepMovedField`. -/
theorem eventually_analyticFamilyAt_chainMovedField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∀ n m : ℕ, ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 < g → t ≤ ε →
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.AnalyticFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
        ∀ A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j hj, A ∈ fluctDomain G.lieInput_of_compactSpace g t →
          GField.AnalyticFamilyAt (fun q : E × TorusFluct G.lieInput_of_compactSpace
              (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj ↦
            torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g (W q.1) q.2) (p₀, A) := by
  filter_upwards [eventually_analyticFamilyAt_chainReference.{u},
    eventually_isCoordinateSetting_chainReference] with P ⟨α₁, hα₁, hV⟩ ⟨α₂, hα₂, hS⟩
  obtain ⟨a₈, ha₈, hKa⟩ := P.exists_coordinateRadius
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, a₈ / 2, half_pos ha₈,
    fun α hα hαα₀ n m j hj g t hg ht E _ _ W p₀ hW hW₀ A hA ↦ ?_⟩
  exact analyticFamilyAt_torusMovedField P.isLogRadius G.lieInput_of_compactSpace hj
    (hV α hα (hαα₀.trans (min_le_left _ _)) n m j hj hW hW₀)
    (hS α hα (hαα₀.trans (min_le_right _ _)) n m j hj hW.continuousFamilyAt hW₀) (hKa n m) g
    (norm_lieForm_smul_lt_of_mem_fluctDomain _ hg.le ha₈ ht hA)

/-- **The moved minimiser is jointly analytic along the analytic families through the regular
data** (Core, `thm:background-field`(iii) at the moved data, with the coordinates of the
fluctuation analytic, `thm:fluctuation-coordinates`), in the regime: there is `α₀ > 0` such that
for every regular constant `0 < α ≤ α₀` there is a threshold `ε > 0` for which, on every torus of
the chain, at every step `j → j + 1`, for every coupling `g > 0` and
every threshold `t ≤ ε`, along every family `W` of data of the level `j + 1` analytic at `p₀` with
`W(p₀)` a datum of the regular configurations with the constant `α`, the moved minimiser
`U_j(e^{iB'(gA)} V^{(j)}(W(q)))` is a real analytic family of `(q, A)` at `(p₀, A)` for every `A`
with `g ‖A(b)‖ ≤ t`.  At the data `e^{iB}`, `B` near `0`, of the last level it is
`eventually_analyticFamilyAt_stepMovedMinimiser`. -/
theorem eventually_analyticFamilyAt_chainMovedMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 < g → t ≤ ε →
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.AnalyticFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
        ∀ A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j hj, A ∈ fluctDomain G.lieInput_of_compactSpace g t →
          GField.AnalyticFamilyAt (fun q : E × TorusFluct G.lieInput_of_compactSpace
              (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj ↦
            torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.le_of_succ_le hj)
              (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
                Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g (W q.1) q.2)) (p₀, A) := by
  obtain ⟨Mc, hgen⟩ :=
    MinimiserConstants.exists_analyticFamilyAt_torusBackground G (L := L) G.lieInput_of_compactSpace
  filter_upwards [eventually_le_pow_e G L Mc, eventually_analyticFamilyAt_chainMovedField.{u}]
    with P hMc ⟨α₁, hα₁, ε₁, hε₁, hmf⟩
  obtain ⟨c, hc, hgen⟩ := hgen P.isLogRadius P.isMinimalOrbit
  obtain ⟨_, _, hmv⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  obtain ⟨c', hc', hmv⟩ := hmv (c / 2) (half_pos hc)
  refine ⟨min α₁ c', lt_min hα₁ hc', fun α hα hαα₀ ↦ ⟨min ε₁ c', lt_min hε₁ hc',
    fun n m j hj g t hg ht E _ _ W p₀ hW hW₀ A hA ↦ ?_⟩⟩
  have hF := hmf α hα (hαα₀.trans (min_le_left _ _)) n m j hj g t hg
    (ht.trans (min_le_left _ _)) hW hW₀ A hA
  obtain ⟨_, U, hU, hUW⟩ := hW₀
  -- the moved field at `(p₀, A)` is a small move of the regular data `M^j U`
  obtain ⟨B, hB, -, hBc, hreg, hmove⟩ := hmv n m j hj g (max t 0) hg.le (le_max_right _ _)
    (max_le (ht.trans (min_le_right _ _)) hc'.le) U
    (torusRegularLevel_mono (hαα₀.trans (min_le_right _ _)) _ hU) A
    fun b ↦ (hA b).trans (le_max_left _ _)
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R j (Nat.le_of_succ_le hj))
  rw [hUW] at hmove
  exact hgen _ hfit (by rw [hfit.L_eq]; exact hMc) P.twentySeven_le_R (half_le_self hc.le) hreg B
    hB (hBc.trans_lt (half_lt_self hc)) hF hmove

/-- **Near a regular datum, the backgrounds of the data are regular fields** (Core,
`thm:background-field`(iii): the minimal configuration depends continuously on the data near
regular data; `def:regular-fields`(i): the conditions of regularity are inequalities between
continuous functions of the field, so that `𝔘(α)` lies in the interior of `𝔘(2α)`), for every
setting: there is `α₀ > 0` such that on every torus of the chain,
at every level `j ≤ k`, along every family `W` of data of the level `j`, continuous at `p₀`, with
`W(p₀)` a datum of the regular configurations with a constant `0 < α ≤ α₀`, the minimal
configurations `U_j(W(q))` lie in `𝔘(2α)` of the torus sequence of the order `j` for `q` near `p₀`.

The data `W(q)` are regular near `p₀` (`eventually_isRegularData_of_mem_chainRegularData`), where
`q ↦ U_j(W(q))` is continuous (`IsMinimalOrbit.exists_continuousAt_torusBackground`); at `p₀` it is
the regular configuration `U = U_j(M^j U) ∈ 𝔘(α)` of which `W(p₀)` is the datum, and the fields
near `U` lie in `𝔘(2α)` (`eventually_mem_regularFields_of_lt`). -/
theorem exists_torusBackground_mem_regularFields [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L) :
    ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j ≤ (P.chainScales n m).k) {E : Type*} [TopologicalSpace E]
        {W : E → GField G ((P.chainScales n m).cellNum j)} {p₀ : E},
        GField.ContinuousFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α j →
        ∀ᶠ q in 𝓝 p₀, SupportField.restrict Finset.univ
          (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q)) ∈
            regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj)
              Finset.univ G.lieInput_of_compactSpace (2 * α) := by
  obtain ⟨c, hc, hcont⟩ := P.isMinimalOrbit.exists_continuousAt_torusBackground
  have hc₂ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  refine ⟨min (c / 4) (regAvgSmallConst G P.r L), lt_min (by positivity) hc₂,
    fun α hα hαα₀ n m j hj E _ W p₀ hW hW₀ ↦ ?_⟩
  have hreg := P.eventually_isRegularData_of_mem_chainRegularData hα.le
    (hαα₀.trans (min_le_right _ _)) hj hW.continuousAt hW₀ (ε := c)
    (by linarith [hαα₀.trans (min_le_left _ _)])
  have hB := ((SupportField.continuous_restrict (D := Finset.univ)).continuousAt).comp
    (hcont hj (P.fitsBlock_chainScales _) hW.continuousAt hreg)
  -- at `p₀` the background is the regular configuration `U` of which `W(p₀)` is the datum
  obtain ⟨_, U, hU, hUW⟩ := hW₀
  have hU₀ : SupportField.restrict Finset.univ (torusBackground P.isLogRadius
      G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v
      P.K.a₁v j hj (W p₀)) ∈ regularFields (DomainSeq.torus (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R j hj) Finset.univ G.lieInput_of_compactSpace α := by
    obtain ⟨h₁, h₂⟩ := hU
    dsimp only [torusAverageMinimiser] at h₁
    rwa [← hUW, h₁]
  exact hB.tendsto.eventually (eventually_mem_regularFields_of_lt hU₀ (by linarith))

/-- **Near a regular datum, the backgrounds of the data are regular fields** (Core,
`thm:background-field`(iii), `def:regular-fields`(i)), in the regime: the form of
`exists_torusBackground_mem_regularFields`, which holds for every setting, used by the regime
statements. -/
theorem eventually_torusBackground_mem_regularFields [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j ≤ (P.chainScales n m).k) {E : Type*} [TopologicalSpace E]
        {W : E → GField G ((P.chainScales n m).cellNum j)} {p₀ : E},
        GField.ContinuousFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α j →
        ∀ᶠ q in 𝓝 p₀, SupportField.restrict Finset.univ
          (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q)) ∈
            regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj)
              Finset.univ G.lieInput_of_compactSpace (2 * α) :=
  .of_forall exists_torusBackground_mem_regularFields

/-- **Near a regular datum, the backgrounds of the data are regular configurations** (Core,
`thm:background-field`(iii), `def:regular-fields`(i), `def:regular-data`), in the regime: there is
`α₀ > 0` such
that on every torus of the chain, at every level `j ≤ k`, along every
family `W` of data of the level `j`, continuous at `p₀`, with `W(p₀)` a datum of the regular
configurations with a constant `0 < α ≤ α₀`, the minimal configurations `U_j(W(q))` are regular
configurations of the level `j` with the constant `2α` for `q` near `p₀`.

The data `W(q)` are regular near `p₀` (`eventually_isRegularData_of_mem_chainRegularData`), so
that `U_j(W(q))` is the minimal
configuration of its averages (`torusAverageMinimiser_torusBackground`, Core `def:minimal`,
`thm:minimiser`(i)); it lies in `𝔘(2α)` by `eventually_torusBackground_mem_regularFields`. -/
theorem eventually_torusBackground_mem_chainRegularLevel [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j ≤ (P.chainScales n m).k) {E : Type*} [TopologicalSpace E]
        {W : E → GField G ((P.chainScales n m).cellNum j)} {p₀ : E},
        GField.ContinuousFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α j →
        ∀ᶠ q in 𝓝 p₀, torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
          P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q) ∈
            P.chainRegularLevel n m (2 * α) j hj := by
  filter_upwards [eventually_torusBackground_mem_regularFields] with P ⟨α₁, hα₁, hmem⟩
  have hc₂ : 0 < regAvgSmallConst G P.r L :=
    regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  have ha₁ := P.K.a₁v_pos
  refine ⟨min α₁ (min (regAvgSmallConst G P.r L) (P.K.a₁v / 4)),
    lt_min hα₁ (lt_min hc₂ (by positivity)), fun α hα hαα₀ n m j hj E _ W p₀ hW hW₀ ↦ ?_⟩
  simp only [le_min_iff] at hαα₀
  obtain ⟨h₁, h₂, h₃⟩ := hαα₀
  have hreg := hmem α hα h₁ n m j hj hW hW₀
  have hfit := P.fitsBlock_chainScales
    (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj)
  -- the data `W(q)` are regular with `4α ≤ a^v_1` near `p₀`
  filter_upwards [hreg, P.eventually_isRegularData_of_mem_chainRegularData hα.le h₂ hj
    hW.continuousAt hW₀ (by linarith : 2 * α < 4 * α)] with q hq hqd
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  exact ⟨torusAverageMinimiser_torusBackground hRM.two_mul_L_le hj
    (P.isMinimalOrbit.minimalOrbit_univ hfit) ha₁.le (hqd.mono (by linarith)), hq⟩

/-- **The form `Γ` of the step is analytic along the analytic families through the regular data**
(Core, `thm:unit-lattice`(iii) along the background, analytic by `thm:background-field`(iii)), in
the regime: there is `α₀ > 0` such that on every torus of the chain,
at every step `j → j + 1`, along every family `W` of data of the level `j + 1` analytic at `p₀`
with `W(p₀)` a datum of the regular configurations with a constant `0 < α ≤ α₀`, the values
`Γ_{W(q)}(x)` are real analytic at `p₀`.  At the data `e^{iB}`, `B` near `0`, of the last level it
is `analyticAt_stepGaussForm`. -/
theorem eventually_analyticAt_chainGaussForm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) {E : Type u} [NormedAddCommGroup E]
        [NormedSpace ℝ E] {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.AnalyticFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
        ∀ x : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j hj,
          AnalyticAt ℝ (fun q ↦ torusGaussForm P.isLogRadius G.lieInput_of_compactSpace
            (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (W q) x)
            p₀ := by
  obtain ⟨Mc, -, H⟩ := exists_analyticAt_unitRealForm_torusUnitData G.lieInput_of_compactSpace L
  filter_upwards [eventually_le_pow_e G L Mc,
    eventually_analyticFamilyAt_torusBackground_chainRegularData.{u}] with P hMc ⟨α₁, hα₁, hbg⟩
  obtain ⟨a, ha, H⟩ := H P.isLogRadius
  have hM : (0 : ℝ) < ((L ^ P.e : ℕ) : ℝ) := by exact_mod_cast pow_pos P.odd_L.pos _
  refine ⟨min α₁ (a / ((L ^ P.e : ℕ) : ℝ)), lt_min hα₁ (div_pos ha hM),
    fun α hα hαα₀ n m j hj E _ _ W p₀ hW hW₀ x ↦ ?_⟩
  have hMα : ((L ^ P.e : ℕ) : ℝ) * α ≤ a :=
    (le_div_iff₀' hM).1 (hαα₀.trans (min_le_right _ _))
  -- the background along the family is analytic, through the regular configuration `U`
  have hB := hbg α hα (hαα₀.trans (min_le_left _ _)) n m (j + 1) hj (W p₀) hW₀ hW rfl
  obtain ⟨_, U, hU, hUW⟩ := hW₀
  have hBU : torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) hj (W p₀) = U := by
    rw [← hUW]
    exact hU.1
  exact H (S := P.chainScales n m) rfl (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) hj
    P.twentySeven_le_R hMc hα.le hMα U hU.2 (p₀ := p₀) hBU hB x

/-- **The Gaussian normalisation of the step is analytic along the analytic families through the
regular data** (Core, `eq:gaussian-normalisation`:
`Z^{(j)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` in the real setting, with `L q_c` and `Γ`
analytic along the background, `lem:unit-average-bond`(i),
`thm:unit-lattice`(iii), `thm:background-field`(iii)), in the regime, with the numbers and along the
families of `eventually_analyticAt_chainGaussForm`: `Z^{(j)}(U_{j+1}(W(q)))` is real analytic at
`p₀`.  At the data `e^{iB}`, `B` near `0`, it is `analyticAt_levelNormalisation_levelMinimiser`. -/
theorem eventually_analyticAt_chainNormalisation [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) {E : Type u} [NormedAddCommGroup E]
        [NormedSpace ℝ E] {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.AnalyticFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
          AnalyticAt ℝ (fun q ↦ gaussianNormalisation G.lieInput_of_compactSpace
            (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.r j hj
            (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) hj (W q)).toConfig) p₀ := by
  obtain ⟨Mc, -, hΓ⟩ := exists_posDef_torusGaussForm G.lieInput_of_compactSpace L
  filter_upwards [eventually_le_pow_e G L Mc,
    eventually_analyticFamilyAt_torusBackground_chainRegularData.{u},
    eventually_analyticAt_chainGaussForm.{u}, eventually_torusBackground_mem_chainRegularLevel]
    with P hMc ⟨α₁, hα₁, hbg⟩ ⟨α₂, hα₂, hΓa⟩ ⟨α₃, hα₃, hst⟩
  obtain ⟨a₉, ha₉, hΓ⟩ := hΓ P.isLogRadius
  obtain ⟨β₁, hβ₁, hreal⟩ :=
    exists_isRealUnitAverage_and_centralFactor_le G.lieInput_of_compactSpace P.isLogRadius L
  obtain ⟨α₄, hα₄, hq⟩ :=
    exists_analyticAt_unitQcLie_torusUnitData G.lieInput_of_compactSpace P.isLogRadius L
  have hM : (0 : ℝ) < ((L ^ P.e : ℕ) : ℝ) := by exact_mod_cast pow_pos P.odd_L.pos _
  refine ⟨min (min α₁ α₂) (min (min α₃ α₄) (min (β₁ / 2) (a₉ / ((L ^ P.e : ℕ) : ℝ)))),
    lt_min (lt_min hα₁ hα₂) (lt_min (lt_min hα₃ hα₄) (lt_min (half_pos hβ₁) (div_pos ha₉ hM))),
    fun α hα hαα₀ n m j hj E _ _ W p₀ hW hW₀ ↦ ?_⟩
  have h₁ : α ≤ α₁ := hαα₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ : α ≤ α₂ := hαα₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : α ≤ α₃ :=
    hαα₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h₄ : α ≤ α₄ :=
    hαα₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hβ : α ≤ β₁ / 2 :=
    hαα₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hMα : ((L ^ P.e : ℕ) : ℝ) * α ≤ a₉ := (le_div_iff₀' hM).1
    (hαα₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  have hL : (P.chainScales n m).L = L := rfl
  have hB := hbg α hα h₁ n m (j + 1) hj (W p₀) hW₀ hW rfl
  have hR := hst α hα h₃ n m (j + 1) hj hW.continuousFamilyAt hW₀
  have hΓW := hΓa α hα h₂ n m j hj hW hW₀
  obtain ⟨_, U, hU, hUW⟩ := hW₀
  have hBU : torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) hj (W p₀) = U := by
    rw [← hUW]
    exact hU.1
  -- the closed form of `Z^{(j)}` holds near `p₀`, the backgrounds being regular there
  refine analyticAt_gaussianNormalisation_of_isRealUnitAverage G.lieInput_of_compactSpace hj ?_
    ?_ hΓW fun c _ X ↦ hq (S := P.chainScales n m) rfl (e := P.e) (he := Scales.le_mT_torusChain)
      (R := P.R) hj hα.le h₄ U hU.2 (p₀ := p₀) hBU hB c X
  · filter_upwards [hR] with q hq
    exact (hreal hL hRM.two_mul_L_le (by positivity) (by linarith) hj _ hq).1
  · have h := hΓ hL P.twentySeven_le_R (hMc.trans_eq rfl) hα.le hMα hj U hU
    rw [hUW] at h
    exact h

/-- **The moved fields of the regular data lie in the domain of the mean** (Core, the proof of
`lem:moved-transports`(iii), `lem:group-mean`, `def:regular-data`: the plaquettes of the data
`M^j U` of a regular configuration are small, and so are those of their small moves
`e^{iB'(gA)} M^j U`, `cor:moved-plaquette`; small plaquettes on a block give the domain of the mean,
`Scales.meanDomain_of_plaqBoundHS`), for every setting: there are `α₀ > 0` and a threshold `ε > 0`
such that on every torus of the chain, at every step `j → j + 1`, for
every coupling `g > 0`, every threshold `t ≤ ε`, every regular configuration `U` of the level
`j + 1` with a constant `0 < α ≤ α₀` and every `A` with `g ‖A(b)‖ ≤ t`, the field of the
fluctuation at the data `M^{j+1} U` lies in the domain of the mean of the radius `ϱ_m / 2` at every
point.  At `U = 1` it is the case `Scales.meanDomain_move_one_of_norm_le` of the step
(`eventually_analyticAt_stepGaugeFixing`).

The moved field is the move `e^{iB} M^j U` with `‖B‖_∞ ≤ c₀` of the data `M^j U`, regular with the
constant `c₀` (`exists_torusMovedField_eq_move_of_mem_chainRegularLevel`); its plaquettes are at
most `5 c₀` (`GField.plaqDev_le_add_of_norm_sub_le`), and `Scales.meanDomain_move_of_plaqDev_le`
gives the domain of the mean once `√N · 6h² · 5 c₀ ≤ ϱ_m / 2`. -/
theorem exists_meanDomain_chainMovedField (P : ZeroCouplingSetting G L) :
    ∃ α₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∀ n m : ℕ, ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 < g → t ≤ ε →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t, ∀ z,
        (P.chainScales n m).MeanDomain hj (meanRadiusOf P.r / 2)
          (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A).toConfig z := by
  obtain ⟨Cf, -, hmove⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  have hρ : 0 < meanRadiusOf P.r / 2 := half_pos (meanRadiusOf_pos P.isLogRadius.pos)
  set K := Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * 5)
  have hK : 0 ≤ K := by positivity
  set c₀ := meanRadiusOf P.r / 2 / (K + 1)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨c, hc, hmc⟩ := hmove c₀ hc₀
  refine ⟨c, hc, c, hc, fun α _ hαc n m j hj g t hg htc U hU A hA z ↦ ?_⟩
  obtain ⟨B, hB, -, hBc₀, hreg, heq⟩ := hmc n m j hj g (max t 0) hg.le (le_max_right _ _)
    (max_le htc hc.le) U (torusRegularLevel_mono hαc _ hU) A
    (fluctDomain_mono (le_max_left _ _) hA)
  rw [heq]
  refine Scales.meanDomain_move_of_plaqDev_le hj G.lieInput_of_compactSpace (α := c₀) hc₀.le
    (fun ⟨x, μ, ν⟩ ↦ plaqDev_le_of_forall_mem_plaquettesIn (D := Finset.univ) hc₀.le
      (fun q hq ↦ ?_) (Finset.subset_univ _)) hB hBc₀ ?_
    (by linarith [meanRadiusOf_le_inv_1024 P.r]) z
  · simpa using (DomainSeq.torus_isRegularData_univ_iff _).1 hreg q (mem_plaquettesIn.1 hq).1
  · calc _ = K * c₀ := by rw [show (P.chainScales n m).L = L from rfl]; ring
      _ ≤ meanRadiusOf P.r / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **The moved fields of the regular data lie in the domain of the mean** (Core, the proof of
`lem:moved-transports`(iii), `lem:group-mean`, `def:regular-data`), in the regime: the form of
`exists_meanDomain_chainMovedField`, which holds for every setting, used by the regime
statements. -/
theorem eventually_meanDomain_chainMovedField [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∀ n m : ℕ, ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 < g → t ≤ ε →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t, ∀ z,
        (P.chainScales n m).MeanDomain hj (meanRadiusOf P.r / 2)
          (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A).toConfig z :=
  .of_forall exists_meanDomain_chainMovedField

/-- **The remainder of the fluctuation is jointly analytic along the analytic families through the
regular data** (Core, `eq:fluctuation-weight`, `def:fluctuation-remainder`,
`thm:fluctuation-coordinates`, `thm:background-field`(iii), `lem:jacobian-factor`), in the regime,
with the numbers and along the families of `eventually_analyticFamilyAt_chainMovedMinimiser`: the
remainder `𝐏^{(j)}(g; A)` at the data `W(q)` (`torusRemainder`) is real analytic in `(q, A)` at
`(p₀, A)`.  At the data `e^{iB}`, `B` near `0`, of the last level it is
`eventually_analyticAt_stepRemainder`. -/
theorem eventually_analyticAt_chainRemainder [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 < g → t ≤ ε →
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {W : E → GField G ((P.chainScales n m).cellNum (j + 1))} {p₀ : E},
        GField.AnalyticFamilyAt W p₀ → W p₀ ∈ P.chainRegularData n m α (j + 1) →
        ∀ A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j hj, A ∈ fluctDomain G.lieInput_of_compactSpace g t →
          AnalyticAt ℝ (fun q : E × TorusFluct G.lieInput_of_compactSpace
              (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj ↦
            torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g (W q.1) q.2) (p₀, A) := by
  filter_upwards [eventually_analyticFamilyAt_chainMovedMinimiser.{u},
    eventually_analyticFamilyAt_chainMovedField.{u}, eventually_analyticFamilyAt_chainReference.{u},
    eventually_isCoordinateSetting_chainReference,
    eventually_analyticFamilyAt_torusBackground_chainRegularData.{u},
    eventually_analyticAt_chainGaussForm.{u}, eventually_meanDomain_chainMovedField]
    with P ⟨α₁, hα₁, hU⟩ ⟨α₂, hα₂, ε₂, hε₂, hmf⟩ ⟨α₃, hα₃, hV⟩ ⟨α₄, hα₄, hS⟩ ⟨α₅, hα₅, hbg⟩
      ⟨α₆, hα₆, hΓ⟩ ⟨α₇, hα₇, ε₇, hε₇, hD⟩
  obtain ⟨a₈, ha₈, hKa⟩ := P.exists_coordinateRadius
  have hρ : 0 < meanRadiusOf P.r := meanRadiusOf_pos P.isLogRadius.pos
  refine ⟨min α₁ (min α₂ (min α₃ (min α₄ (min α₅ (min α₆ α₇))))),
    lt_min hα₁ (lt_min hα₂ (lt_min hα₃ (lt_min hα₄ (lt_min hα₅ (lt_min hα₆ hα₇))))),
    fun α hα hαα₀ ↦ ?_⟩
  simp only [le_min_iff] at hαα₀
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hαα₀
  obtain ⟨ε₁, hε₁, hU⟩ := hU α hα h₁
  refine ⟨min ε₁ (min ε₂ (min ε₇ (a₈ / 2))),
    lt_min hε₁ (lt_min hε₂ (lt_min hε₇ (half_pos ha₈))),
    fun n m j hj g t hg ht E _ _ W p₀ hW hW₀ A hA ↦ ?_⟩
  simp only [le_min_iff] at ht
  obtain ⟨ht₁, ht₂, ht₇, ht₈⟩ := ht
  have hF := hmf α hα h₂ n m j hj g t hg ht₂ hW hW₀ A hA
  have hJ := analyticAt_log_torusJacobianRatio P.isLogRadius G.lieInput_of_compactSpace hj
    (hV α hα h₃ n m j hj hW hW₀) (hS α hα h₄ n m j hj hW.continuousFamilyAt hW₀) ha₈
    (hKa n m) g (norm_lieForm_smul_lt_of_mem_fluctDomain _ hg.le ha₈ ht₈ hA)
  have hB := hbg α hα h₅ n m (j + 1) hj (W p₀) hW₀ hW rfl
  have hΓW := hΓ α hα h₆ n m j hj hW hW₀
  have hUm := hU n m j hj g t hg ht₁ hW hW₀ A hA
  obtain ⟨_, U, hU, hUW⟩ := hW₀
  -- the gauge-fixing function, the moved field at `(p₀, A)` lying in the domain of the mean
  have hGF := TransportRule.analyticAt_gaugeFixingFunction_mean P.isLogRadius
    G.lieInput_of_compactSpace hj Finset.univ hF (half_lt_self hρ) fun z _ ↦ by
      have h := hD α hα h₇ n m j hj g t hg ht₇ U hU A hA z
      rwa [hUW] at h
  exact analyticAt_torusRemainder P.isLogRadius G.lieInput_of_compactSpace hj g hUm hB hGF hJ hΓW

/-! ### The chain of the regular configurations -/

/-- **The regular configurations of the levels and their averages form a chain for the
analyticity of the old action** (Core, `thm:small-field-step`(i), `def:regular-terms`,
`def:pair-space`), in the regime, for a connected group: there is `α₀ > 0` such that for every
regular constant `0 < α ≤ α₀` there is a threshold `ε > 0` for which, for all couplings `g_j > 0`
and thresholds `t_j ≤ ε`, on every torus of the chain, the regular
configurations of the levels `≥ j` (`chainRegularAbove`) and the data of the regular
configurations (`chainRegularData`) form a chain up to the last level
(`IsOldActionAnalyticChain`):

* the averages of a regular configuration of a level `p` are data of the regular configurations
  (`exists_mem_torusAveragesIn_chainRegularData`), analytic along the families
  (`eventually_analyticFamilyAt_fieldAverage_chainRegularLevel`);
* the background `U_{j+1}(M^{j+1} U) = U` and the moved minimisers are regular configurations of
  the levels `j + 1` and `j` (`eventually_mapsTo_chainRegularLevel`);
* the background, the moved minimiser, the remainder, `Γ` and the normalisation are analytic along
  the families through the regular data
  (`eventually_analyticFamilyAt_torusBackground_chainRegularData`,
  `eventually_analyticFamilyAt_chainMovedMinimiser`, `eventually_analyticAt_chainRemainder`,
  `eventually_analyticAt_chainGaussForm`, `eventually_analyticAt_chainNormalisation`);
* the average of the step is real and `Γ` positive definite at the regular data
  (`exists_isRealUnitAverage_and_centralFactor_le`, `exists_posDef_torusGaussForm`). -/
theorem eventually_isOldActionAnalyticChain_chainRegularData [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ (g t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, t j ≤ ε) → ∀ n m : ℕ,
        IsOldActionAnalyticChain.{u} P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
          P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (P.chainScales n m).k le_rfl g t
          (P.chainRegularAbove n m α) (P.chainRegularData n m α) := by
  obtain ⟨Mc, -, hΓ⟩ := exists_posDef_torusGaussForm G.lieInput_of_compactSpace L
  filter_upwards [eventually_le_pow_e G L Mc, eventually_mapsTo_chainRegularLevel,
    eventually_analyticFamilyAt_fieldAverage_chainRegularLevel.{u},
    eventually_analyticFamilyAt_torusBackground_chainRegularData.{u},
    eventually_analyticFamilyAt_chainMovedMinimiser.{u}, eventually_analyticAt_chainRemainder.{u},
    eventually_analyticAt_chainGaussForm.{u}, eventually_analyticAt_chainNormalisation.{u}]
    with P hMc hmaps hav hbg hmov hrem hΓa hZ
  obtain ⟨a₉, ha₉, hΓ⟩ := hΓ P.isLogRadius
  obtain ⟨β₁, hβ₁, hreal⟩ :=
    exists_isRealUnitAverage_and_centralFactor_le G.lieInput_of_compactSpace
    P.isLogRadius L
  have hin := P.exists_mem_torusAveragesIn_chainRegularData.imp fun _ h ↦
    And.intro h.1 fun α (hα : 0 < α) ↦ h.2 α hα.le
  have hM : (0 : ℝ) < ((L ^ P.e : ℕ) : ℝ) := by exact_mod_cast pow_pos P.odd_L.pos _
  -- the regular constants near `0` satisfy every condition
  have hev := (eventually_nhdsGT_iff_exists_forall_le.2 hmaps).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hav).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hbg).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hmov).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hrem).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hΓa).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hZ).and <|
    (eventually_nhdsGT_iff_exists_forall_le.2 hin).and <|
    (eventually_mem_set.2 (Ioo_mem_nhdsGT hβ₁)).and
    (eventually_mem_set.2 (Ioo_mem_nhdsGT (div_pos ha₉ hM)))
  obtain ⟨α₀, hα₀, hsub⟩ := eventually_nhdsGT_iff_exists_forall_le.1 hev
  refine ⟨α₀, hα₀, fun α hα hαα₀ ↦ ?_⟩
  obtain ⟨hmaps, hav, hbg, hmov, hrem, hΓa, hZ, hin, hαβ₁, hαa⟩ := hsub α hα hαα₀
  obtain ⟨ε₁, hε₁, hmaps⟩ := hmaps
  obtain ⟨ε₂, hε₂, hmov⟩ := hmov
  obtain ⟨ε₃, hε₃, hrem⟩ := hrem
  have hMα : ((L ^ P.e : ℕ) : ℝ) * α ≤ a₉ := (le_div_iff₀' hM).1 hαa.2.le
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun g t hg ht n m ↦ ?_⟩
  have ht₁ (j : ℕ) : t j ≤ ε₁ := (ht j).trans (min_le_left _ _)
  have ht₂ (j : ℕ) : t j ≤ ε₂ := (ht j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht₃ (j : ℕ) : t j ≤ ε₃ := (ht j).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  have hL : (P.chainScales n m).L = L := rfl
  -- a datum of the chain is the average of a regular configuration, its own background
  have hdata {j : ℕ} (hj : j + 1 ≤ (P.chainScales n m).k)
      {W : GField G ((P.chainScales n m).cellNum (j + 1))}
      (hW : W ∈ P.chainRegularData n m α (j + 1)) :
      ∃ U ∈ P.chainRegularLevel n m α (j + 1) hj,
        fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U = W := by
    obtain ⟨_, U, hU, rfl⟩ := hW
    exact ⟨U, hU, rfl⟩
  have hbgU {j : ℕ} (hj : j + 1 ≤ (P.chainScales n m).k) {U : GField G (P.chainScales n m).size}
      (hU : U ∈ P.chainRegularLevel n m α (j + 1) hj) :
      torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R
        P.K.a₀v P.K.a₁v (j + 1) hj (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) =
        U := hU.1
  refine
    { succ_subset := fun _ ↦ P.chainRegularAbove_anti (Nat.le_succ _)
      fieldAverage_mem := fun {j} hj U hU ↦ ?_
      analyticFamilyAt_fieldAverage := fun {j} hj E _ _ U p₀ hU hU₀ ↦ ?_
      torusBackground_mem := fun {j} hj W hW ↦ ?_
      movedMinimiser_mem := fun {j} hj W hW A hA ↦ ?_
      analyticFamilyAt_torusBackground := fun {j} hj E _ _ W p₀ hW hW₀ ↦
        hbg n m (j + 1) hj (W p₀) hW₀ hW rfl
      analyticFamilyAt_movedMinimiser := fun {j} hj E _ _ W p₀ hW hW₀ A hA ↦
        hmov n m j hj (g j) (t j) (hg j) (ht₂ j) hW hW₀ A hA
      analyticAt_torusRemainder := fun {j} hj E _ _ W p₀ hW hW₀ A hA ↦
        hrem n m j hj (g j) (t j) (hg j) (ht₃ j) hW hW₀ A hA
      analyticAt_torusGaussForm := fun {j} hj E _ _ W p₀ hW hW₀ x ↦ ?_
      analyticAt_gaussianNormalisation := fun {j} hj E _ _ W p₀ hW hW₀ ↦
        hZ n m j hj hW hW₀
      isRealUnitAverage := fun {j} hj W hW ↦ ?_
      posDef_torusGaussForm := fun {j} hj W hW ↦ ?_ }
  · obtain ⟨p, hp, hjp, hU⟩ := hU
    exact hin n m p hp U hU j hj hjp
  · obtain ⟨p, hp, hjp, hUp⟩ := hU₀
    exact hav n m p hp _ hUp (j + 1) hjp hU rfl
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    rw [hbgU hj hU]
    exact P.mem_chainRegularAbove (Nat.le_succ j) hU
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    exact P.mem_chainRegularAbove le_rfl
      (hmaps n m j hj (g j) (t j) (hg j).le (ht₁ j) U hU A hA)
  · -- `x` is typed with the bound `hj.trans le_rfl : j + 1 ≤ k` of the chain (taken with `n = k`);
    -- `hj` would do up to proof irrelevance, the same term spares the unifier the comparison
    exact hΓa n m j (hj.trans le_rfl) hW hW₀ x
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    rw [hbgU hj hU]
    exact (hreal hL hRM.two_mul_L_le hα.le hαβ₁.2.le hj U hU).1
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    exact hΓ hL P.twentySeven_le_R (hMc.trans_eq rfl) hα.le hMα hj U hU

end ZeroCouplingSetting

end CoreLean.WilsonLoop
