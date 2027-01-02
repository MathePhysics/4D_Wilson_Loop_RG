module

public import CoreLean.WilsonLoop.Proof.InductiveStepAssembly
public import CoreLean.WilsonLoop.Proof.RecoveryLoops

/-!
# The data of a chain run on all the tori it reads — [WL] `def:construction`, `eq:recover-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) recovers the step factor
`κ_{j+1}(C)` from the conditional words on the torus of the loop, its covers and its dilations (the
paragraph before `eq:recover-step`). In the source one construction gives the data on all these tori
(`def:construction`, `lem:infinite-volume`). A chain run (`ParameterConstants.ChainRunSetting`) has
run data on every tube setting of its tube and cutoff. The premise `ChainRunSetting.HasDataOnTori`
of the statements along a run (`Proof/ChainRunData.lean`) gives these data the clauses of a
construction on the tori of an order at most that of the run which admit their order. This file
proves that the recovery reads no data outside these tori (two runs with equal data there recover
the same step factors), and that the clauses at the setting of the run alone do not give these. The
clauses do not determine the data: they leave free, for instance, the radii and the range of the
mean (`ParameterConstants.ChainRunSetting.HasDataOn`).

## Main statements

* `ParameterConstants.TubeSetting.Admits.of_le`: a torus which admits an order admits the smaller
  orders, and so do the larger tori.
* `ParameterConstants.ChainRun.wordRatio_congr`,
  `ParameterConstants.ChainRunSetting.recoveredStepFactor_congr`: two runs with the same data on the
  tori of `HasDataOnTori` recover the same step factors.
* `ParameterConstants.ChainRunSetting.HasDataOnTori.hasDataOn_of_isStepSetting`: the tube settings
  on which the words of the recovery are formed have the data.
* `ParameterConstants.ChainRunSetting.exists_hasStepDensities_not_hasDataOnTori`: the premises at
  the setting do not give the data on the other tori. They leave `K_m` free there
  (`ParameterConstants.ChainRunSetting.exists_otherKm`). This is the reason for the definition.

## References

* [WL] `def:construction`, `eq:recover-step`, `lem:infinite-volume`, `thm:densities`,
  `app:constants`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The smaller orders and the larger tori -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S S' : PC.TubeSetting}

/-- **A torus which admits the step `k` admits every step `k' ≤ k`, and so does every larger
torus** ([WL] `sec:flow-coefficients`), for the same tube and cutoff. The fine lattice of a setting
has the side `2 L^{m_𝕋 + k}`. -/
theorem Admits.of_le (h : S.Admits) (htube : S'.tube = S.tube) (hK : S'.K = S.K)
    (hk : S'.k ≤ S.k) (hsize : S.mT + S.k ≤ S'.mT + S'.k) : S'.Admits := by
  have hS := S.admits_iff.1 h
  have hR : S.cubeSystem.eR S'.k + S'.k ≤ S.cubeSystem.eR S.k + S.k :=
    CubeSystem.eR_add_le_of_le (C := S.cubeSystem) hk le_rfl
  simp only [cubeSystem_eR] at hR
  rw [S'.admits_iff, htube, hK]
  omega

/-- The tube settings on which the recovery of `κ_{j+1}` reads the words of a loop of the level `q`
([WL], the paragraph before `eq:recover-step`), those of the order `j + 1` on the covers and the
dilations of the torus of the loop, admit their order if the torus admits an order `k > j`. -/
theorem Admits.of_isStepSetting (h : S.Admits) {q j c : ℕ} (hj : j < S.k)
    (hS' : IsStepSetting S.tube S.K j
      (L ^ c * (L ^ (S.K - q - j) * S.cubeSystem.cellNum (S.K - q))) S') : S'.Admits := by
  obtain ⟨htube, hK, hk, hp⟩ := hS'
  refine h.of_le htube hK (hk ▸ hj) ?_
  change 2 * L ^ (S'.mT + S'.k - j) =
    L ^ c * (L ^ (S.K - q - j) * (2 * L ^ (S.mT + S.k - (S.K - q)))) at hp
  rw [show L ^ c * (L ^ (S.K - q - j) * (2 * L ^ (S.mT + S.k - (S.K - q)))) =
      2 * L ^ (c + (S.K - q - j) + (S.mT + S.k - (S.K - q))) by ring] at hp
  have := Nat.pow_right_injective (Nat.le_of_succ_le PC.three_le_L)
    (Nat.eq_of_mul_eq_mul_left two_pos hp)
  omega

end ParameterConstants.TubeSetting

/-! ### The recovery reads the data on these tori only -/

namespace ParameterConstants.ChainRun

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} {tube : Tube PC.toTubeClass} {K : ℕ}

/-- **The ratio of the words on a torus reads the run data of its step settings only** ([WL], the
paragraph before `eq:recover-step`): two runs with the same coefficients and history, and with the
same data on the tube settings of the step `j + 1` whose lattice of the order `j` has `p` sites per
side, have the same ratio on the loops of this lattice. -/
theorem wordRatio_congr {R R' : PC.ChainRun G tube K} (hβ : R.β = R'.β) (hx : R.x = R'.x)
    (π : Irrep G) {j p : ℕ}
    (h : ∀ (S : PC.TubeSetting) (hS : IsStepSetting tube K j p S),
      R.runData ⟨S, hS.1, hS.2.1⟩ = R'.runData ⟨S, hS.1, hS.2.1⟩) (C : Loop p) :
    R.wordRatio π j p C = R'.wordRatio π j p C := by
  have hw (n : ℕ) : R.words π j n p C = R'.words π j n p C := by
    by_cases hp : IsChainTorus tube K j p
    · simp only [words, loopWord, hβ, hx, h _ hp.choose_spec]
    · simp only [words, dite_eq_right hp]
  simp only [wordRatio, LoopFunctional.consecutive, hw]

end ParameterConstants.ChainRun

namespace ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {K : DensityConstructionConstants} {p : FixedNumbers G L}

/-! ### The data on the tori -/

namespace HasDataOnTori

variable {Z : PC.ChainRunSetting G P eMc O Hc}

/-- **The data on all tori contain the densities of the run** ([WL] `thm:densities`). The predicate
`HasStepDensities` asks for the constants `K` on every tube setting of the tube and the cutoff, also
of a higher order or on a torus which does not admit its order. There they are the hypothesis `hK`,
which a construction supplies
(`ZeroCouplingSetting.WLConstruction.HasDensities.isConstructionConstants`). -/
theorem hasStepDensities (h : Z.HasDataOnTori K p)
    (hK : ∀ S, ¬ (S.1.k ≤ Z.k ∧ S.1.Admits) →
      (Z.run.runData S).c.IsConstructionConstants K S.1.ref) :
    Z.HasStepDensities K p.core := by
  refine ⟨fun S ↦ ?_, h.self.exists_isHistoryCoreRun⟩
  by_cases hS : S.1.k ≤ Z.k ∧ S.1.Admits
  · exact (h S.1 S.2 hS.1 hS.2).isConstructionConstants
  · exact hK S hS

/-- **The tube settings on which the recovery forms its words have the data** ([WL], the paragraph
before `eq:recover-step`; `recoveredStepFactor_congr` for the recovered factors). For a loop on the
torus of the run at the level `q`, the factor `κ_{j+1}`, `j < k`, is read off the words of the
orders `j` and `j + 1` on the lattices of the order `j` with `L^c L^{K-q-j}` times as many sites per
side (`ChainRun.recoveredStepFactor`), and these words are formed on the tube settings `S` of this
statement (`ChainRun.words_cellNum`). -/
theorem hasDataOn_of_isStepSetting (h : Z.HasDataOnTori K p) {q j c : ℕ} (hj : j < Z.k)
    {S : PC.TubeSetting}
    (hS : IsStepSetting Z.tube Z.K j
      (L ^ c * (L ^ (Z.K - q - j) * Z.setting.cubeSystem.cellNum (Z.K - q))) S) :
    Z.HasDataOn K p S ⟨hS.1, hS.2.1⟩ := by
  refine h S _ (hS.2.2.1 ▸ hj) (Z.admits.of_isStepSetting (q := q) (c := c) hj ?_)
  simpa only [Z.setting_tube, Z.setting_K] using hS

end HasDataOnTori

/-- **The recovered step factors depend on the run data of the tori of `HasDataOnTori` only** ([WL]
`eq:recover-step`, the paragraph before it): let another run of the tube and the cutoff have the
coefficients and the history of the run of `Z`, and its data on every tube setting whose order is at
most that of `Z` and whose torus admits its order. Then the two runs recover the same step factors
`κ_{j+1}`, `j < k`, for the loops on the torus of `Z` at the level `q`. -/
theorem recoveredStepFactor_congr [NeZero L] (Z : PC.ChainRunSetting G P eMc O Hc)
    {R : PC.ChainRun G Z.tube Z.K} (hβ : Z.run.β = R.β) (hx : Z.run.x = R.x)
    (h : ∀ (S : PC.TubeSetting) (hS : S.tube = Z.tube ∧ S.K = Z.K), S.k ≤ Z.k → S.Admits →
      Z.run.runData ⟨S, hS⟩ = R.runData ⟨S, hS⟩) {q j : ℕ} (hj : j < Z.k)
    [NeZero (Z.setting.cubeSystem.cellNum (Z.K - q))]
    (C : Loop (Z.setting.cubeSystem.cellNum (Z.K - q))) (π : Irrep G) :
    Z.run.recoveredStepFactor q j C π = R.recoveredStepFactor q j C π := by
  have hr (c : ℕ) (C' : Loop (L ^ c * (L ^ (Z.K - q - j) * Z.setting.cubeSystem.cellNum
      (Z.K - q)))) : Z.run.wordRatio π j _ C' = R.wordRatio π j _ C' :=
    ChainRun.wordRatio_congr hβ hx π (fun S hS ↦ h S _ (hS.2.2.1 ▸ hj)
      (Z.admits.of_isStepSetting (q := q) (c := c) hj
        (by simpa only [Z.setting_tube, Z.setting_K] using hS))) C'
  refine LoopFunctional.recoveredStepFactor_congr fun n C' hC' ↦ ?_
  cases hC' with
  | square => exact hr _ _
  | axis => exact hr _ _
  | dilate => exact hr _ _

/-! ### The premises at the setting leave the other tori free -/

/-- The chain run with other run data, which agree with the old ones at its setting. -/
private def withData (Z : PC.ChainRunSetting G P eMc O Hc)
    (D : (S : {S : PC.TubeSetting // S.tube = Z.tube ∧ S.K = Z.K}) → RunData S.1.cubeSystem G)
    (hD : ∀ S : {S : PC.TubeSetting // S.tube = Z.tube ∧ S.K = Z.K}, S.1.IsRunData (D S))
    (h : D ⟨Z.setting, Z.setting_eq⟩ = Z.runData) :
    PC.ChainRunSetting G P eMc O Hc where
  tube := Z.tube
  K := Z.K
  run := ⟨Z.run.β, Z.run.x, D, hD⟩
  setting := Z.setting
  setting_eq := Z.setting_eq
  admits := Z.admits
  isHistory := Z.isHistory
  isStepNumbers := by simp only [h]; exact Z.isStepNumbers
  hasPreCouplingNumbers := by simp only [h]; exact Z.hasPreCouplingNumbers
  hasRegularHistories := by simp only [h]; exact Z.hasRegularHistories
  isOperationNumbers := by simp only [h]; exact Z.isOperationNumbers
  isStageRoomNumbers := by simp only [h]; exact Z.isStageRoomNumbers
  hasPlaquetteHistories := by simp only [h]; exact Z.hasPlaquetteHistories

open scoped Classical in
/-- **The premises at the setting of a run do not see `K_m` on the other tori.** For every chain run
with the densities, the fixed numbers and the widths of a construction and every `κ ≥ 1` there is
one with the same setting and the same premises whose data on every other tube setting have
`K_m = κ`. The conditional words there, from which the step factors are recovered ([WL]
`eq:recover-step`), are formed with the threshold `ϑ / K_m` (Core `def:step-regions`(vi)). -/
theorem exists_otherKm (Z : PC.ChainRunSetting G P eMc O Hc) {κ : ℝ≥0∞} (hκ : 1 ≤ κ)
    (hd : Z.HasStepDensities K p.core) (hp : Z.runData.HasFixedNumbers p)
    (hw : Z.runData.HasFreshWidths) :
    ∃ Z' : PC.ChainRunSetting G P eMc O Hc, Z'.setting = Z.setting ∧
      (∀ S hS, S ≠ Z.setting → (Z'.run.runData ⟨S, hS⟩).Km = κ) ∧
      Z'.HasStepDensities K p.core ∧ Z'.runData.HasFixedNumbers p ∧
      Z'.runData.HasFreshWidths := by
  let D (S : {S : PC.TubeSetting // S.tube = Z.tube ∧ S.K = Z.K}) : RunData S.1.cubeSystem G :=
    if S.1 = Z.setting then Z.run.runData S else { Z.run.runData S with Km := κ }
  have h : D ⟨Z.setting, Z.setting_eq⟩ = Z.runData := ite_eq_left rfl
  have hD (S : {S : PC.TubeSetting // S.tube = Z.tube ∧ S.K = Z.K}) :
      S.1.IsRunData (D S) := by
    by_cases hS : S.1 = Z.setting
    · simpa only [D, ite_eq_left hS] using Z.run.isRunData S
    · simpa only [D, ite_eq_right hS] using { Z.run.isRunData S with one_le_Km := hκ }
  have hc (S) : (D S).c = (Z.run.runData S).c := by
    by_cases hS : S.1 = Z.setting
    · simp only [D, ite_eq_left hS]
    · simp only [D, ite_eq_right hS]
  have hr : (Z.withData D hD h).runData = Z.runData := h
  obtain ⟨hK, βc, R, hβ, hR⟩ := hd
  refine ⟨Z.withData D hD h, rfl, fun S hS hne ↦ ?_, ⟨fun S ↦ ?_, βc, R, hβ, ?_⟩, ?_, ?_⟩
  · exact congrArg RunData.Km (ite_eq_right hne)
  · exact (hc S).symm ▸ hK S
  · exact hr.symm ▸ hR
  · exact hr.symm ▸ hp
  · exact hr.symm ▸ hw

/-- **The premises at the setting of a run do not give the data on the other tori**: whenever a
chain run has them, one with the same setting has them without `HasDataOnTori`. Its number `K_m`
on a cover of the torus is not that of `p`. -/
theorem exists_hasStepDensities_not_hasDataOnTori (Z : PC.ChainRunSetting G P eMc O Hc)
    (hd : Z.HasStepDensities K p.core) (hp : Z.runData.HasFixedNumbers p)
    (hw : Z.runData.HasFreshWidths) :
    ∃ Z' : PC.ChainRunSetting G P eMc O Hc, Z'.setting = Z.setting ∧
      Z'.HasStepDensities K p.core ∧ Z'.runData.HasFixedNumbers p ∧
      Z'.runData.HasFreshWidths ∧ ¬ Z'.HasDataOnTori K p := by
  obtain ⟨Z', hs, hKm, hd', hp', hw'⟩ :=
    Z.exists_otherKm (κ := p.Km + 1) le_add_self hd hp hw
  refine ⟨Z', hs, hd', hp', hw', fun h ↦ ?_⟩
  have hne : Z'.setting.cover 1 ≠ Z.setting := fun he ↦ by
    have := congrArg TubeSetting.mT (he.trans hs.symm)
    simp at this
  have hdata := h (Z'.setting.cover 1) Z'.setting_eq le_rfl (Z'.admits.cover 1)
  have := (hKm (Z'.setting.cover 1) Z'.setting_eq hne).symm.trans hdata.hasFixedNumbers.Km_eq
  exact (ENNReal.lt_add_right ENNReal.coe_ne_top one_ne_zero).ne' this

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
