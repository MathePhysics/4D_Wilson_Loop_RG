module

public import CoreLean.WilsonLoop.Proof.EnsembleCast
public import CoreLean.WilsonLoop.Proof.LevelChainRun

/-!
# The dressed loops at the stopping step of a construction

The proof of [WL] `lem:term-bound` reads the dressed loops of the stopping step `K' = K - j_q`
(`cor:dressed-every-step`) and the conditions of `lem:cross-total` on the scale `a_{K'}`, at every
level `q ≥ q_♯(c_𝒞, ḡ)`.  This file states both for a construction of [WL], as one property, with
constants `c(c_𝒞)` of the class, and reads it on the ensembles of `thm:main`, which are given on the
lattice with `2 L^{m_T + q}` sites per side.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.stoppingChainRunSetting`: the run of the target at the
  stopping step, as a chain run.
* `ZeroCouplingSetting.WLConstruction.stoppingEnsemble`: an ensemble of `𝕋_q` on its torus.
* `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`: the ensembles are dressed at the
  stopping step with the constants `c(c_𝒞)`, and the scale `a_{K'}` satisfies the two conditions of
  `lem:cross-total`.
* `ZeroCouplingSetting.WLConstruction.HasCrossRatesAtStopping`: these two conditions alone.
* `ZeroCouplingSetting.ChainRunProperty`, `ZeroCouplingSetting.WLConstruction.HoldsAtStopping`: a
  property of an ensemble at a step of a chain run, and the constructions which have it at the
  stopping step.

## Main statements

* `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping.isDressedAt`: the loops carried to the
  terms of the stopping step from the observable `W_𝒞` are dressed loops.

## References

* [WL] `cor:dressed-every-step`, `lem:cross-total`, `lem:infinite-volume`, `sec:identity`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- To be dressed at a step depends on the observable only, not on the proof that it is
measurable. -/
theorem ParameterConstants.TubeSetting.IsDressedAt.of_eq {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}
    {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    {W W' : GField G (S.cubeSystem.cellNum 0) → ℂ} {hW : Measurable W} {hW' : Measurable W'}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} {π : ∀ c, UnitaryRep G (d c)}
    {γ : κ → List (Bond S.cubeSystem.size)} {Λ : ℝ} {c : DressedLoopConstants Λ}
    {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ} {n : ℕ} {hn : n ≤ S.k}
    (h : S.IsDressedAt 𝔇 β x W hW π γ c b a hG κ₀ n hn) (e : W' = W) :
    S.IsDressedAt 𝔇 β x W' hW' π γ c b a hG κ₀ n hn := by
  subst e
  exact h

namespace ZeroCouplingSetting

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants}

namespace WLConstruction

variable (w : P.WLConstruction T) {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

include hg hle in
/-- `q ≤ j_q` ([WL] `def:stopping-index`). -/
theorem level_le_stoppingIndex (q : ℕ) : q ≤ w.rg.stoppingIndex gbar q := by
  rw [w.stoppingIndex_eq]
  exact StoppingData.level_le_stoppingIndex hg (ConstructionConstants.lt_one (w.le_γ₀ hle)).le q

variable {w hg hle} in
/-- The stopping index of the tube of the run is that of the construction. -/
theorem stoppingIndex_stoppingTubeSetting {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K) :
    (w.PC.stoppingDataOf (w.stoppingTubeSetting hg hle mT q K hK).tube).stoppingIndex
      (w.stoppingTubeSetting hg hle mT q K hK).tube.gbar q = w.rg.stoppingIndex gbar q :=
  (congrFun₂ w.stoppingIndex_eq gbar q).symm

variable {w hg hle} in
/-- **The lattice `𝕋_q` on the torus of the run** ([WL] `lem:infinite-volume`): the lattice of the
order `K - q` of the tube setting of the stopping step has `2 L^{m_T + q}` sites per side, those of
the ensembles of [WL] `thm:main`. -/
theorem cellNum_sub_stoppingTubeSetting {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K) :
    2 * L ^ (mT + q) = (w.stoppingTubeSetting hg hle mT q K hK).cubeSystem.cellNum (K - q) := by
  have hjq := w.level_le_stoppingIndex hg hle q
  change _ = 2 * L ^ (K - (K - w.rg.stoppingIndex gbar q) + mT +
    (K - w.rg.stoppingIndex gbar q) - (K - q))
  congr 2
  omega

/-- **An ensemble of `𝕋_q` on the torus of the run at the stopping step**: the ensemble read on the
lattice of the order `K - q` of the tube setting (`Ensemble.cast`,
`cellNum_sub_stoppingTubeSetting`). -/
def stoppingEnsemble {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) :
    Ensemble ((w.stoppingTubeSetting hg hle mT q K hK).cubeSystem.cellNum (K - q)) G :=
  E.cast (cellNum_sub_stoppingTubeSetting hK)

variable {w} in
/-- `K - q` is an order of the lattices of the run for `m_T + q ≥ 1`: the level `q` is one of its
torus (`isLevel_levelChainRunSetting`). -/
theorem sub_level_le_stoppingTubeSetting {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) :
    K - q ≤ (w.stoppingTubeSetting hg hle mT q K hK).mT +
      (w.stoppingTubeSetting hg hle mT q K hK).k :=
  (isLevel_levelChainRunSetting (w := w) (hg := hg) (hle := hle)
    (hk := (Nat.sub_add_cancel hK).le) (hmq := hmq)).le

/-- **The run of the target at the stopping step as a chain run** ([WL] `sec:identity`): the chain
run `levelChainRunSetting` of the order `K' = K - j_q`, on the tube setting
`stoppingTubeSetting`. -/
abbrev stoppingChainRunSetting {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (hmq : 1 ≤ mT + q) : w.PC.ChainRunSetting G P w.eMc w.O w.Hc :=
  w.levelChainRunSetting hg hle K q mT (K - w.rg.stoppingIndex gbar q) (by omega) hmq

/-- **The ensembles are dressed at the stopping step** ([WL] `cor:dressed-every-step`,
`lem:cross-total`), for the constants `c(c_𝒞)` of the class: at every level `q` with `m_T + q ≥ 1`,
for every target `(K, ḡ)` with `K > j_q` and every ensemble `𝒞` of admissible loops on `𝕋_q` with
`q ≥ q_♯(c_𝒞, ḡ)`, the ensemble is dressed at the step `K' = K - j_q` of the run of the target with
the constants `c(c_𝒞)`, and the scale `a_{K'}` satisfies `ν_× a_{K'}/M ≥ 1` and
`ν a_{K'}/(2 u_⋆ M) ≥ 1`. -/
structure IsDressedAtStopping {Λ : ℝ} (c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀) : Prop where
  /-- [WL] `cor:dressed-every-step` at the step `K'`. -/
  isEnsembleDressedAt : ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)
    {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q < K)
    (E : Ensemble ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.cellNum (K - q)) G),
    E.Admissible Λ → w.rg.constants.qsharp E.repConst gbar ≤ q →
      (w.stoppingChainRunSetting hg hle hK.le hmq).setting.IsEnsembleDressedAt w.rg
        (w.stoppingChainRunSetting hg hle hK.le hmq).run
        (w.stoppingChainRunSetting hg hle hK.le hmq).setting_eq (c E.repConst) q
        isLevel_levelChainRunSetting.le E G.lieInput_of_compactSpace
        (K - w.rg.stoppingIndex gbar q) le_rfl
  /-- `ν_× a_{K'}/M ≥ 1` ([WL] `lem:cross-total`). -/
  one_le_νx : ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ}
    (hK : w.rg.stoppingIndex gbar q < K) {t : ℝ}, 0 ≤ t → w.rg.constants.qsharp t gbar ≤ q →
      1 ≤ (c t).remainder.νx / (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
        (L : ℝ) ^ (w.rg.stoppingIndex gbar q - q)
  /-- `ν a_{K'}/(2 u_⋆ M) ≥ 1` ([WL] `lem:cross-total`). -/
  one_le_ν : ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ}
    (hK : w.rg.stoppingIndex gbar q < K) {t : ℝ}, 0 ≤ t → w.rg.constants.qsharp t gbar ≤ q →
      1 ≤ (c t).ν / (2 * unitConstant Λ) /
          (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
        (L : ℝ) ^ (w.rg.stoppingIndex gbar q - q)

/-- **The conditions of [WL] `lem:cross-total` at the stopping step**, for the constants `c(t)` of
the class: at every level `q ≥ q_♯(t, ḡ)` and every target `(K, ḡ)` with `K > j_q`, the scale
`a_{K'}` of the step `K' = K - j_q` satisfies `ν_× a_{K'}/M ≥ 1` and `ν a_{K'}/(2 u_⋆ M) ≥ 1`. -/
structure HasCrossRatesAtStopping {Λ : ℝ} (c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀) :
    Prop where
  /-- `ν_× a_{K'}/M ≥ 1`. -/
  one_le_νx : ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ}
    (hK : w.rg.stoppingIndex gbar q < K) {t : ℝ}, 0 ≤ t → w.rg.constants.qsharp t gbar ≤ q →
      1 ≤ (c t).remainder.νx / (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
        (L : ℝ) ^ (w.rg.stoppingIndex gbar q - q)
  /-- `ν a_{K'}/(2 u_⋆ M) ≥ 1`. -/
  one_le_ν : ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ}
    (hK : w.rg.stoppingIndex gbar q < K) {t : ℝ}, 0 ≤ t → w.rg.constants.qsharp t gbar ≤ q →
      1 ≤ (c t).ν / (2 * unitConstant Λ) /
          (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
        (L : ℝ) ^ (w.rg.stoppingIndex gbar q - q)

variable {w} in
/-- A construction whose ensembles are dressed at the stopping step has the conditions of
`lem:cross-total` there. -/
theorem IsDressedAtStopping.hasCrossRatesAtStopping {Λ : ℝ}
    {c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀} (h : w.IsDressedAtStopping c) :
    w.HasCrossRatesAtStopping c :=
  ⟨h.one_le_νx, h.one_le_ν⟩

/-- **A property of an ensemble at a step of a chain run**, for constants of the class and an RG
construction: the arguments are the chain run, the constants, the construction, the level `q`, the
bound `K - q ≤ m_T + k`, the ensemble on `𝕋_q` and the step `n ≤ k`. The class of the carried loops
(`TubeSetting.IsEnsembleDressedAt`) and that of the summed loops are such properties. -/
abbrev _root_.CoreLean.WilsonLoop.ZeroCouplingSetting.ChainRunProperty
    (P : ZeroCouplingSetting G L) (Λ : ℝ) :=
  ∀ (PC : ParameterConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (Z : PC.ChainRunSetting G P eMc O Hc),
    DressedRunConstants Λ PC.A₁ PC.p₀ → RGConstruction G L → ∀ q : ℕ,
    Z.setting.K - q ≤ Z.setting.mT + Z.k →
    Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G → ∀ n ≤ Z.k, Prop

/-- **The ensembles have the property `Φ` at the stopping step** ([WL] `cor:dressed-every-step` at
the step `K' = K - j_q`, for the property `Φ`), with the constants `c(c_𝒞)` of the class: at every
level `q` with `m_T + q ≥ 1`, for every target `(K, ḡ)` with `K > j_q` and every ensemble `𝒞` of
admissible loops on `𝕋_q` with `q ≥ q_♯(c_𝒞, ḡ)`. -/
def HoldsAtStopping {Λ : ℝ} (Φ : P.ChainRunProperty Λ)
    (c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀) : Prop :=
  ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)
    {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q < K)
    (E : Ensemble ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.cellNum (K - q)) G),
    E.Admissible Λ → w.rg.constants.qsharp E.repConst gbar ≤ q →
      Φ _ _ _ _ (w.stoppingChainRunSetting hg hle hK.le hmq) (c E.repConst) w.rg q
        isLevel_levelChainRunSetting.le E (K - w.rg.stoppingIndex gbar q) le_rfl

variable {w} in
/-- **The loops of the terms of the stopping step are dressed loops** ([WL] `cor:dressed-every-step`
at the step `K' = K - j_q`), for an ensemble `𝒞` on `𝕋_q`: the loops carried to the terms of
`ϱ^h_{K'}` from the observable `W_𝒞` (`stoppingObservable`) are dressed loops for the loops of `𝒞`
read on the lattice of the run (`stoppingEnsemble`), with the constants `c(c_𝒞)`, the bounds of the
run and the normalisation `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`. -/
theorem IsDressedAtStopping.isDressedAt {Λ : ℝ} {c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀}
    (h : w.IsDressedAtStopping c) {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)
    {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q < K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (hE : E.Admissible Λ)
    (hq : w.rg.constants.qsharp E.repConst gbar ≤ q) :
    (w.stoppingTubeSetting hg hle mT q K hK.le).IsDressedAt
      (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le)) (w.flowCoeff hg hle K)
      (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK.le E)
      (measurable_stoppingObservable hK.le E)
      (fun i : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length ↦
        (w.stoppingEnsemble hg hle hK.le E).loops[i].2.toUnitaryRep)
      ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
        (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
      (c E.repConst).toDressedLoopConstants
      ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K gbar)
        (w.stoppingEnsemble hg hle hK.le E) (K - w.rg.stoppingIndex gbar q))
      ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.toScales.spacing 0 : ℂ)
      G.lieInput_of_compactSpace (E.loops.map fun p ↦ w.rg.normalisation K q gbar p.1 p.2).prod
      (K - w.rg.stoppingIndex gbar q) le_rfl := by
  have hcell := cellNum_sub_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  have hd := h.isEnsembleDressedAt hg hle hmq hK (E.cast hcell) ((E.admissible_cast hcell).2 hE)
    ((E.repConst_cast hcell).symm ▸ hq)
  rw [E.repConst_cast hcell] at hd
  rw [← E.ensembleStepFactor_stop_cast hcell]
  exact hd.of_eq (E.castObservable_cast hcell _).symm

end WLConstruction

end ZeroCouplingSetting

end CoreLean.WilsonLoop
