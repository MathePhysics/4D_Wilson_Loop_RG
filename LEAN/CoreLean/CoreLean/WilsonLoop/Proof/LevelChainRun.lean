module

public import CoreLean.WilsonLoop.Proof.DressedLoopStep
public import CoreLean.WilsonLoop.Proof.StoppingRun

/-!
# The chain run of a construction at a level — [WL] `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) carries the dressed loops of
an ensemble at the level `q` along the run of the target `(K, ḡ)` on the torus `𝕋` of the theorem,
"up to the stopping step `K'`" (`def:construction`, `lem:infinite-volume`,
`cor:dressed-every-step`).  The statements along a run (`ParameterConstants.ChainRunSetting`,
`exists_isEnsembleDressedAt_of_step`) use the construction numbers and its densities.
This file builds that chain run from a construction of [WL] (`ZeroCouplingSetting.WLConstruction`)
and reads `cor:dressed-every-step` on it.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.levelChainRunSetting`: the run of the target `(K, ḡ)` on the
  torus of the theorem at the level `q`, at an order `k ≤ K - j_q`, as a chain run of the
  construction (`ParameterConstants.ChainRunSetting`) with its numbers `M_c`, `O` and `Hc`.

## Main statements

* `ZeroCouplingSetting.WLConstruction.isFlow_levelChainRunSetting`,
  `ZeroCouplingSetting.WLConstruction.isLevel_levelChainRunSetting`: the run is along a flow, and
  `q` is a level of its torus for `m_T + q ≥ 1`.
* `ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting`: **[WL]
  `cor:dressed-every-step` for the construction**: for the constants `C`, `M_c`, `O` and `Hc` chosen
  before `γ`, for all small `γ`, on the run of every target of a construction with the constants
  `C` at `γ` and these numbers, the ensembles are dressed at every step `n ≤ k ≤ K - j_q`.

## References

* [WL] `def:construction`, `lem:infinite-volume`, `thm:inductive-step`, `cor:dressed-every-step`,
  `app:constants`.
-/

@[expose] public section

open Filter

open scoped NNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open ConstructionConstants ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- **The run of the target on the torus of the theorem as a chain run of the construction** ([WL]
`def:construction`, `lem:infinite-volume`): the tube of the target `(K, ḡ)`, the run of the
construction on its run data with the coefficients `β_{k+1} + β^c_{k+1}` of the flow and the
history `x_k = g_k⁻²` of the running couplings (`RunFamily.chainRun`), on the tube setting of the
order `k ≤ K - j_q` on the torus of the theorem at the level `q` (`levelTubeSetting`), for
`m_T + q ≥ 1`.  The torus admits the step `k` (`ParameterConstants.admits_levelTubeSetting`, [WL]
`lem:infinite-volume`), and the run data carry the numbers `M_c = L^{eMc}` and `O` which the
construction records (`ZeroCouplingSetting.WLConstruction.hasPreCouplingNumbers`), with the
hypotheses of Core `prop:history-regular`(ii) with its numbers `Hc`
(`ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`). -/
def levelChainRunSetting (K q mT k : ℕ) (hk : k + w.rg.stoppingIndex gbar q ≤ K)
    (hmq : 1 ≤ mT + q) : w.PC.ChainRunSetting G P w.eMc w.O w.Hc where
  tube := tube hg (w.le_γ₀ hle)
  K := K
  run := w.runFamily.chainRun _ K (w.flowCoeff hg hle K) (w.rg.invSq K gbar)
  setting := w.levelTubeSetting hg hle K q mT k hk
  setting_eq := ⟨rfl, rfl⟩
  admits := ParameterConstants.admits_levelTubeSetting _ hmq
  isHistory := isHistory_levelTubeSetting hk
  isStepNumbers := isStepNumbers_levelTubeSetting hk
  hasPreCouplingNumbers := w.hasPreCouplingNumbers _
  hasRegularHistories := w.isWLConstruction.isWLRun.hasRegularHistories _
  isOperationNumbers := isOperationNumbers_levelTubeSetting hk hmq
  hasPlaquetteHistories := w.hasPlaquetteHistories _

variable {w hg hle} {K q mT k : ℕ} {hk : k + w.rg.stoppingIndex gbar q ≤ K} {hmq : 1 ≤ mT + q}

@[simp]
theorem levelChainRunSetting_setting :
    (w.levelChainRunSetting hg hle K q mT k hk hmq).setting =
      w.levelTubeSetting hg hle K q mT k hk :=
  rfl

@[simp]
theorem levelChainRunSetting_run :
    (w.levelChainRunSetting hg hle K q mT k hk hmq).run =
      w.runFamily.chainRun _ K (w.flowCoeff hg hle K) (w.rg.invSq K gbar) :=
  rfl

/-- **The run of the target is along a flow** (`historyCoeff_flowCoeff_eq_zero`). -/
theorem isFlow_levelChainRunSetting : (w.levelChainRunSetting hg hle K q mT k hk hmq).IsFlow :=
  fun _ hj ↦ historyCoeff_flowCoeff_eq_zero (hg := hg) (hle := hle) (lt_of_lt_of_le hj (by
    change k ≤ K
    omega))

/-- **`q` is a level of the torus of the run** for `m_T + q ≥ 1` ([WL] `sec:results`). -/
theorem isLevel_levelChainRunSetting :
    (w.levelChainRunSetting hg hle K q mT k hk hmq).setting.IsLevel q :=
  ParameterConstants.isLevel_levelTubeSetting (w.stoppingIndex_eq ▸ hk) hmq

/-- **The stopping index of the construction is that of [WL] `def:stopping-index` for the tube of
the run** (`IsWLConstruction.stoppingIndex_eq`, `ConstructionConstants.tube_toStoppingData`). -/
theorem stoppingIndex_levelChainRunSetting :
    w.rg.stoppingIndex (w.levelChainRunSetting hg hle K q mT k hk hmq).gbar q =
      (w.PC.stoppingDataOf (w.levelChainRunSetting hg hle K q mT k hk hmq).setting.tube
        ).stoppingIndex (w.levelChainRunSetting hg hle K q mT k hk hmq).gbar q := by
  rw [w.stoppingIndex_eq]
  rfl

/-- **The order of the run is at most the stopping step** `K' = K - j_q`. -/
theorem levelChainRunSetting_k_le_sub_stoppingIndex :
    (w.levelChainRunSetting hg hle K q mT k hk hmq).k ≤
      (w.levelChainRunSetting hg hle K q mT k hk hmq).setting.K -
        w.rg.stoppingIndex (w.levelChainRunSetting hg hle K q mT k hk hmq).gbar q := by
  change k ≤ K - w.rg.stoppingIndex gbar q
  omega

/-- [WL] `thm:densities` and `eq:beta-definition` for the actual history of the level run. -/
theorem HasDensities.hasStepDensities
    {T : TermConstants} {w : P.WLConstruction T} {K : DensityConstructionConstants}
    (h : w.HasDensities K) {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)
    {k' q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ k') (hmq : 1 ≤ mT + q) :
    (w.levelChainRunSetting hg hle k' q mT k hk hmq).HasStepDensities K := by
  obtain ⟨S, D, hd⟩ := h.exists_isHistoryDensities_levelTubeSetting hg hle hk hmq
  exact ⟨fun s ↦ h.isConstructionConstants s.1, S, D, w.βc k' gbar, rfl, hd⟩

/-- The level run of a construction with the numbers `K_m`, `a_⋆` has these numbers
([WL] `app:constants`). -/
theorem HasFixedNumbers.runData_levelChainRunSetting {T : TermConstants} {w : P.WLConstruction T}
    {p : FixedNumbers} (h : w.HasFixedNumbers p) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ w.rg.constants.γ₀) {k' q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ k')
    (hmq : 1 ≤ mT + q) :
    (w.levelChainRunSetting hg hle k' q mT k hk hmq).runData.HasFixedNumbers p :=
  h _

/-- Dressed ensembles on levels of every construction supplying the specified densities and numbers
([WL] `cor:dressed-every-step`). The bounds at the stopping step use the general form for any
property of the runs, `ZeroCouplingSetting.HoldsAlongRuns`
(`Proof/DressedAtStoppingConstants.lean`), instead. -/
def DressedAtLevelsFor (P : ZeroCouplingSetting G L)
    (C : PreCouplingConstants L)
    (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop) : Prop :=
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
        (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : (C.toParameterConstants γ hγ).RunFamily G)
        (rg : RGConstruction G L) (h : rg.IsWLConstruction (C.toParameterConstants γ hγ) T P βc 𝔇)
        (γs' : StoppingCouplingBound)
        (hγs' : rg.constants = ((C.toParameterConstants γ hγ).toParameters γs').constants)
        (hO : ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc O)
        (hHc : ∀ S : (C.toParameterConstants γ hγ).TubeSetting,
          S.HasPlaquetteHistories (𝔇.runData S) Hc) {gbar : ℝ} (hg : 0 < gbar)
        (hle : gbar ≤ rg.constants.γ₀) (K q mT k : ℕ) (hk : k + rg.stoppingIndex gbar q ≤ K)
        (hmq : 1 ≤ mT + q),
      (∀ B, J B → (⟨_, βc, 𝔇, rg, h, γs', hγs', eMc, O, hO, Hc, hHc⟩ :
        P.WLConstruction T).HasDensities B) →
      (∀ p, I p → (⟨_, βc, 𝔇, rg, h, γs', hγs', eMc, O, hO, Hc, hHc⟩ :
        P.WLConstruction T).HasFixedNumbers p) →
      let Z := (⟨_, βc, 𝔇, rg, h, γs', hγs', eMc, O, hO, Hc, hHc⟩ :
        P.WLConstruction T).levelChainRunSetting hg hle K q mT k hk hmq
      ∀ E : Ensemble (Z.setting.cubeSystem.cellNum (K - q)) G, E.Admissible Λstar →
      γs E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex gbar q) →
      rg.IsChainLoopAt Z.tube K q (Z.setting.cubeSystem.cellNum (K - q)) →
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q
          isLevel_levelChainRunSetting.le E hG n hn

/-- [WL] `cor:dressed-every-step` on the level run with the required densities and numbers. -/
theorem exists_isEnsembleDressedAt_levelChainRunSetting_of_step
    (C : PreCouplingConstants L)
    (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I) :
    DressedAtLevelsFor P C eMc O Hc Λstar J I := by
  obtain ⟨γs, c, hmono, hc⟩ :=
    ParameterConstants.TubeSetting.exists_isEnsembleDressedAt_of_step C P eMc O Hc Λstar J I hs
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ T βc 𝔇 rg h γs' hγs' hO hHc gbar hg hle K q mT k hk hmq
  intro hd hI Z E hE hγq hloop hκ hG n hn
  let w : P.WLConstruction T := ⟨_, βc, 𝔇, rg, h, γs', hγs', eMc, O, hO, Hc, hHc⟩
  exact hc hγ rg Z (fun B hB ↦ (hd B hB).hasStepDensities hg hle hk hmq)
    (fun p hp ↦ (hI p hp).runData_levelChainRunSetting hg hle hk hmq) q E
    ⟨isFlow_levelChainRunSetting, isLevel_levelChainRunSetting,
    stoppingIndex_levelChainRunSetting (w := w) (hg := hg) (hle := hle) (hk := hk) (hmq := hmq),
    levelChainRunSetting_k_le_sub_stoppingIndex, hE, hγq, hloop⟩ hκ hG n hn

/-- **[WL] `cor:dressed-every-step` for the construction, structural part**: for the constants `C`
of the construction chosen before `γ` with the conditions of stage 0 of [WL] `app:constants`, the
block size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests`, the numbers `Hc` of Core
`prop:history-regular`(ii) and every `Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`, there are a positive
nonincreasing bound `γ_♯(c)` and constants of the class `c(c_𝒞)` (those of
`exists_isEnsembleDressedAt`) such that for all small `γ`, for all constants `T` of the terms and
every construction of [WL] with the constants `C` at `γ` whose run data carry `M_c` and `O` and
have the hypotheses of `prop:history-regular`(ii) with `Hc`, every target `(K, ḡ)`, every level
`q` of the torus of the theorem (`m_T + q ≥ 1`) and every order `k ≤ K - j_q`, every ensemble of
admissible loops on `𝕋_q` with `γ_q ≤ γ_♯(c_𝒞)` whose loops lie on the tori of the chain and whose
step factors are those recovered from the run is dressed at every step `n ≤ k` of the run of the
target on the torus of the theorem (`levelChainRunSetting`).

This is `exists_isEnsembleDressedAt` on the chain run of the construction: the run is along a flow
(`isFlow_levelChainRunSetting`), `q` is a level of its torus, the stopping index is that of
`def:stopping-index` (`IsWLConstruction.stoppingIndex_eq`), and `k ≤ K - j_q`.  The construction
is given by its components, so that its constants are `C.toParameterConstants γ hγ` on the nose
(the constants of the class `c(c_𝒞)` are typed by them). -/
theorem exists_isEnsembleDressedAt_levelChainRunSetting [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
        (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇 : (C.toParameterConstants γ hγ).RunFamily G)
        (rg : RGConstruction G L) (h : rg.IsWLConstruction (C.toParameterConstants γ hγ) T P βc 𝔇)
        (γs' : StoppingCouplingBound)
        (hγs' : rg.constants = ((C.toParameterConstants γ hγ).toParameters γs').constants)
        (hO : ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc O)
        (hHc : ∀ S : (C.toParameterConstants γ hγ).TubeSetting,
          S.HasPlaquetteHistories (𝔇.runData S) Hc) {gbar : ℝ} (hg : 0 < gbar)
        (hle : gbar ≤ rg.constants.γ₀) (K q mT k : ℕ) (hk : k + rg.stoppingIndex gbar q ≤ K)
        (hmq : 1 ≤ mT + q),
      let Z := (⟨_, βc, 𝔇, rg, h, γs', hγs', eMc, O, hO, Hc, hHc⟩ :
        P.WLConstruction T).levelChainRunSetting hg hle K q mT k hk hmq
      ∀ E : Ensemble (Z.setting.cubeSystem.cellNum (K - q)) G, E.Admissible Λstar →
      γs E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex gbar q) →
      rg.IsChainLoopAt Z.tube K q (Z.setting.cubeSystem.cellNum (K - q)) →
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q
          isLevel_levelChainRunSetting.le E hG n hn := by
  have hs := newLoopFor_of_unrestricted C hC P eMc O Hc Λstar hΛ hL
  obtain ⟨γs, c, hmono, hev⟩ := exists_isEnsembleDressedAt_levelChainRunSetting_of_step
    C eMc O Hc Λstar _ _ hs
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hev] with γ hh hγ T βc 𝔇 rg h γs' hγs' hO hHc gbar hg hle K q mT k hk hmq
  exact hh hγ T βc 𝔇 rg h γs' hγs' hO hHc hg hle K q mT k hk hmq (fun _ hf ↦ hf.elim)
    fun _ hf ↦ hf.elim

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
