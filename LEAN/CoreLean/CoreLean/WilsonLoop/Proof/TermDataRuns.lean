module

public import CoreLean.WilsonLoop.Core.ChainBoxAtTermSmall
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral

/-!
# The data of the terms of a run, and their boxes — `lem:term-data` along the runs

The operation `𝐑` of the order `n + 1` acts in the run of a history on the terms of the fresh
density `F_{n+1} T ϱ^h_n` (`RunData.fresh`).  The chain of `prop:chain-regular` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the data of these terms: they are regular
(`lem:term-data`), and the box of every treated component has the bounds of `prop:box-background`(i)
and `prop:box-pair` ("The four sets of data").  `Core/TermDataRegular.lean` and
`Core/ChainBoxAtTermSmall.lean` prove this under hypotheses on the term and on the numbers.  This
file proves the hypotheses for the terms of the runs of the construction, for small `γ`.

## Main definitions

* `ParameterConstants.TubeSetting.historyFresh`: the density `F_{n+1} T ϱ^h_n` of a history.

## Main statements

* `CoreLean.WilsonLoop.RunData.hasHistories_fresh`, `.stateLocal_freshForm`,
  `.hasHistorySupport_fresh`: the terms of `F T ϱ` have the histories, the local states and the
  supports of `def:density`(iv) if those of `ϱ` have.
* `ParameterConstants.TubeSetting.dataRegular_fresh_historyDensity`: the data of the terms of
  `F_{n+1} T ϱ^h_n` are regular on `W⁺` with `δ̄_{n+1}`, by `prop:history-regular`(i).
* `PreCouplingConstants.eventually_isRegularData_chainOldData`: **`lem:term-data` along the runs**.
* `PreCouplingConstants.exists_eventually_isInGaugeOfBoxes`: **the four sets of data in the gauge of
  the boxes, along the runs**.

## Implementation notes

* **No property of a density is used.**  The terms of `F_{n+1} T ϱ^h_n` are terms of a density by
  `thm:step-density`.  The statements here do not use this: the histories, the supports and the
  local states of the terms are kept by every step (`Core/StepTermHistory.lean`), and
  `prop:history-regular`(i) is about data with a history.
* **The numerator.**  The terms of `F_{n+1} T N_n` have the same data and one more factor in their
  integrand, so the statements hold at the fields at which their integrands do not vanish too.

## References

* Core, `lem:term-data`, `prop:chain-regular` (its proof), `prop:history-regular`(i),
  `def:density`(iv), `prop:box-background`(i), `prop:box-pair`, `thm:inductive`.
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:construction`,
  `app:constants`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The terms of a fresh density -/

namespace RunData

variable {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ} {ϱ : Density C G n}
  {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}

/-- **The data of the terms of `F T ϱ` have a history at the points of their history sets** (Core,
`def:history`(ii), `def:density`(iv)), if those of the terms of `ϱ` have and their state is local on
the fibres. -/
theorem hasHistories_fresh (hf : ∀ i, (f i).StateLocal) (h : ∀ i, (ϱ.term i).HasHistories 𝔇.c)
    (a : ℝ) (i : (𝔇.fresh f hk a).Index) : ((𝔇.fresh f hk a).term i).HasHistories 𝔇.c :=
  (Density.hasHistories_term_stepOpt (fun _ hσ i ↦
    (𝔇.isConstruction_of_mem_stepData hσ).2.2.componentForm_eq i ▸ hf i) h i).mulIntegrand _
      (CoreTerm.measurable_historyFactor _ a)

/-- The state of the terms of `F T ϱ` is local on the fibres (Core, `def:density`(iv)). -/
theorem stateLocal_freshForm (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (i : (𝔇.fresh f hk a).Index) : (𝔇.freshForm f hk a i).StateLocal :=
  Density.stateLocal_stepOptComponentForm a _ i

/-- **The terms of `F T ϱ` are carried by their history sets and the supports of their test
functions** (Core, `def:density`(iv), `lem:step-term`), if those of `ϱ` are and the step data carry
bounded factors. -/
theorem hasHistorySupport_fresh (hσ : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp)
    (h : ∀ i, (ϱ.term i).HasHistorySupport 𝔇.c) (a : ℝ) (i : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term i).HasHistorySupport 𝔇.c :=
  (Density.hasHistorySupport_term_stepOpt hσ h i).mulIntegrand _
    (CoreTerm.measurable_historyFactor _ a)

end RunData

/-! ### The data of the terms of a run -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The density `F_{n+1} T ϱ^h_n` of a history** ([WL] `eq:history-factor`; Core,
`thm:r-operation`: "the fresh density of order `n + 1` of the construction"), on the terms of which
the operation of the order `n + 1` acts (`RunData.fresh`). -/
abbrev historyFresh {n : ℕ} (hn : n < S.k) : Density S.cubeSystem G (n + 1) :=
  𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)

/-- **The terms of `F_{n+1} T ϱ^h_n` are carried by their history sets and the supports of their
test functions** (Core, `def:density`(iv), `thm:inductive`), if the numbers of the steps up to `n`
satisfy the Core's hypotheses. -/
theorem hasHistorySupport_fresh_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyFresh 𝔇 β x hn).Index) :
    ((S.historyFresh 𝔇 β x hn).term i).HasHistorySupport 𝔇.c :=
  𝔇.hasHistorySupport_fresh (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum)
    (S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn.le fun j hj ↦ hnum j hj.le) _ i

/-- **The data of the terms of `F_{n+1} T ϱ^h_n` are regular on `W⁺` with the constant `δ̄_{n+1}`**
(Core, `prop:history-regular`(i)), for run data which satisfy its hypotheses
(`HasRegularHistories`): they have a history (`RunData.hasHistories_fresh`), and the state is local
on the fibres. -/
theorem dataRegular_fresh_historyDensity (hR : S.IsRunData 𝔇) (hreg : S.HasRegularHistories 𝔇)
    {n : ℕ} (hn : n < S.k) (i : (S.historyFresh 𝔇 β x hn).Index) :
    ((S.historyFresh 𝔇 β x hn).term i).DataRegular 𝔇.c (𝔇.δ (n + 1)) :=
  CoreTerm.dataRegular_of_hasHistory (𝔇.stateLocal_freshForm _ hn _ i)
    (𝔇.hasHistories_fresh (S.stateLocal_historyForm 𝔇 β x n hn.le)
      (S.hasHistories_historyDensity 𝔇 β x hn.le) _ i)
    (hreg.historyRegular hR) n.succ_pos fun _ hj ↦ hreg.δ_le hR hj

end ParameterConstants.TubeSetting

/-! ### Small couplings -/

namespace PreCouplingConstants

open ParameterConstants.TubeSetting Label.RChoice

variable {L : ℕ} (C : PreCouplingConstants L)

/-- **`lem:term-data` along the runs** (Core): for constants `C` chosen before `γ` and `a_⋆ > 0`,
for all small `γ`, at every term `t` of `F_{n+1} T ϱ^h_n` of the run of a history of a tube and
every set `𝒳` of small and old components of its label, the data `V''` is regular with the constant
`2 a_⋆` for the old sequence on `W⁺`, at the fields at which the integrand of `τ_{t,𝒳}` does not
vanish.  The run data satisfy the hypotheses of `prop:history-regular`(i) and those of the steps and
of the operation on the numbers. -/
theorem eventually_isRegularData_chainOldData {aStar : ℝ} (ha : 0 < aStar) :
    C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G, S.IsRunData 𝔇 →
      S.IsOperationNumbers 𝔇 → S.HasRegularHistories 𝔇 → ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ),
      S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
      (∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      (𝔇.op (n + 1)).aStar = aStar → ∀ t ∈ Set.range (S.historyFresh 𝔇 β x hn).term,
      ∀ {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
        {T 𝒳 : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)}
        (h𝒳 : t.label.AreSmallOld (𝔇.op (n + 1)).toOperationParams 𝒳) {y : t.Field},
      (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
        𝔇.s T 𝒳).integrand y ≠ 0 →
      IsRegularData 𝔇.c.hr (h𝒳.chainOldSeq 𝔇.hL) t.label.supportPlus
        (t.label.chainOldData (𝔇.op (n + 1)).toOperationParams 𝒳 𝔇.c.hr (t.data y))
        (2 * aStar) := by
  refine (C.eventually_cascadeThreshold_ref (eventually_le_nhds (b := 2 * aStar)
    (by positivity))).mono ?_
  rintro γ hγ S hδ 𝔇 hR hop hreg β x hx n hn hnum rfl _ ⟨i, rfl⟩ R T 𝒳 h𝒳 y hy
  exact CoreTerm.isRegularData_chainOldData_of_rDecompositionTerm
    (S.hasHistorySupport_fresh_historyDensity 𝔇 β x hR hop hx hn hnum i)
    (S.dataRegular_fresh_historyDensity 𝔇 β x hR hreg hn i) (hR.δ_eq _ ▸ hδ _) 𝔇.hL h𝒳 hy

/-- **The four sets of data in the gauge of the boxes, along the runs** (Core, the proof of
`prop:chain-regular`, "The four sets of data" and "The gauge"): let `K` be numbers of
`thm:minimiser`, `Kd` numbers of `lem:support-moved-minimiser`, `M_c = L^{eMc} ≥ L R₂ M₁`, and `b`
numbers of the box.  There is `C₂₄ ≥ 1` such that, for constants `C` chosen before `γ` and
`a_⋆ > 0`, for all small `γ` the following holds at every term `t` of `F_{n+1} T ϱ^h_n` of the run
of a history of a tube.

Let `ρ` be a choice which treats small and old components, and let the integrand of `τ_{t,𝒳}`, for
the treated components `𝒳` of `ρ`, not vanish at a field.  Then every treated component has a centre
of its box, and a gauge transformation brings the data of the field into the gauge of the boxes
(`Label.RChoice.IsGaugeOfBoxes`), in which the data `V''` and `D_h` are regular with `2 a_⋆` and the
boxes have the bounds of `prop:box-background`(i) and `prop:box-pair`
(`Label.RChoice.IsInGaugeOfBoxes`), the plaquettes of `V^r_Λ` being at most `2 a_⋆`.

The hypotheses on the term and on the numbers of
`HasSupportMovedMinimiser.exists_isInGaugeOfBoxes_rDecompositionTerm` are proved for the runs. -/
theorem exists_eventually_isInGaugeOfBoxes {rG : ℝ} {hrG : G.IsLogRadius rG} {hG : G.LieInput}
    (hL : 28 ≤ L) {K : MinimiserConstants G rG L} (hK : K.IsMinimalOrbit hrG hG)
    (Pn : PropagatorNumbers L K.R₂) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hrG hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (b : K.BoxConstants hrG hG eMc) :
    ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∀ (C : PreCouplingConstants L) (O : OldTestsConstants) {aStar : ℝ},
      0 < aStar → C.EventuallyForallTubeSettings fun _ S ↦ ∀ 𝔇 : RunData S.cubeSystem G,
      S.IsRunData 𝔇 → 𝔇.HasPreCouplingNumbers K eMc O → S.IsOperationNumbers 𝔇 →
      S.HasRegularHistories 𝔇 → 𝔇.s = b.smallness S.cubeSystem.M →
      ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x → ∀ {n : ℕ} (hn : n < S.k),
      (∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
      (𝔇.op (n + 1)).aStar = aStar → ∀ t ∈ Set.range (S.historyFresh 𝔇 β x hn).term,
      ∀ {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld (𝔇.op (n + 1)).toOperationParams)
        {R : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx → SignedPerm (Fin 4)}
        {T : Finset (Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx)} {y : t.Field},
      (t.rDecompositionTerm (𝔇.op (n + 1)) 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R
        𝔇.s T ρ.treated).integrand y ≠ 0 →
      5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε (n + 1) ≤ 2 * aStar ∧
      ∃ (z : Finset (S.cubeSystem.pi (n + 1) t.label.ord_le).Idx →
          BoxPairCentre S.cubeSystem (n + 1) G) (v : Site S.cubeSystem.size → G.carrier),
        IsGaugeOfBoxes hρ 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s z (t.data y)
          (fun _ ↦ t.outerVariables y) v ∧
        IsInGaugeOfBoxes hρ 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) R 𝔇.s K.B₃
          (5 * C₂₄ * (S.cubeSystem.M : ℝ) ^ 7 * (S.parameterSystem x).ε (n + 1))
          (5 * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε (n + 1))
          (b.C₁₄ * (S.cubeSystem.M : ℝ) ^ 7 * (S.parameterSystem x).ε (n + 1))
          (5 * K.B₃ * b.B₈ * (S.cubeSystem.M : ℝ) ^ 6 * (S.parameterSystem x).ε (n + 1)) z
          (t.toBlock y) ((t.data y).gauge v) (2 * aStar) := by
  obtain ⟨C₂₄, hC₂₄, H⟩ := hS.exists_isInGaugeOfBoxes_rDecompositionTerm hL hK Pn hMc
    b.isFreeDataConstants b.isBoxGeneralConstants
  refine ⟨C₂₄, hC₂₄, fun C O aStar ha ↦ ?_⟩
  by_cases hex : ∃ γ₁, C.IsSmallCoupling γ₁
  swap
  · exact .of_forall fun γ hγ ↦ (hex ⟨γ, hγ⟩).elim
  obtain ⟨γ₁, hγ₁⟩ := hex
  obtain ⟨γ₀, hγ₀, H⟩ := H (C.toParameterConstants γ₁ hγ₁).admissibleConstants (L ^ C.m) ha
  filter_upwards [C.eventually_cascadeThreshold_ref (eventually_le_nhds (b := 2 * aStar)
      (by positivity)),
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (lt_min hγ₀
      (C.toParameterConstants γ₁ hγ₁).isSmallCoupling.γ_pos))]
    with γ hδ hγle hγ S
  rintro 𝔇 hR hnum hop hreg hs β x hx n hn hstep haS _ ⟨i, rfl⟩ ρ hρ R T y hy
  obtain ⟨c₀, hc₀, hc⟩ := hop.exists_isStageConstant
  have hset := hc x hx (n + 1) hn
  have e := hnum.minimiser_eq.symm
  have hset' : K.IsStageSetting hrG hG eMc c₀
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1) :=
    hnum.eMc_eq ▸ MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦
      K.IsStageSetting hr hG 𝔇.c.eMc c₀ (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
        (𝔇.op (n + 1)) (n + 1)) e hset.toIsStageSetting hrG
  have hc₀' : K.IsStageFieldConstant hrG hG c₀ :=
    MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ K.IsStageFieldConstant hr hG c₀) e
      hc₀.isStageFieldConstant hrG
  have hκ : 𝔇.c.κs ≤ 1 / 4 := hset.κs_le
  rw [hs] at hy ⊢
  refine H hρ 𝔇.hL
    { isAdmissible := (S.isAdmissible_parameterSystem hx).withGamma (hγ₁.γ_pos)
        ((S.tube.ref_le_gamma _).trans (hγle.trans (min_le_right _ _)))
      ref_le := (S.tube.ref_le_gamma _).trans (hγle.trans (min_le_left _ _))
      κs_le := hR.κs_eq.symm.trans_le hκ
      minimiserSetting := hset'.minimiserSetting
      κs_eq := hR.κs_eq
      g_eq := rfl
      ε_eq := hR.ε_eq (n + 1) } rfl haS hc₀' hset' ?_
    (S.hasHistorySupport_fresh_historyDensity 𝔇 β x hR hop hx hn hstep i)
    (S.dataRegular_fresh_historyDensity 𝔇 β x hR hreg hn i) (hR.δ_eq _ ▸ hδ hγ S _)
    ((Density.hasBoxTests_term_stepOpt _ _ i).mulFactor _)
    (𝔇.hasStageField_fresh (S.hasAveragedData_historyDensity 𝔇 β x n hn.le) _ _ _ i) hy
  exact (hR.ε_eq _).trans_ne ENNReal.ofReal_ne_top

end PreCouplingConstants

end CoreLean.WilsonLoop
