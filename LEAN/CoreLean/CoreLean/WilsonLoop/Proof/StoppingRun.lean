module

public import CoreLean.WilsonLoop.Proof.ObservableCast
public import CoreLean.WilsonLoop.Proof.RunTotalMass
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# The run of a construction of [WL] at the stopping step — `sec:two-integrals`, `sec:identity`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) reads the renormalised
expectation `W_K(𝒞)` of an ensemble at the level `q` off the run of the target `(K, ḡ)` on the
torus `𝕋` of the theorem, stopped at the step `K' = K - j_q` (`sec:two-integrals`, `sec:identity`):
the densities `ϱ_k` of the construction started at the bare coupling, with the coefficients
`β_{k+1} + β^c_{k+1}` of the flow, so that the factors `F_{k+1}` are one (`def:construction`), and
the numerators `N_k` of the observable `W_𝒞`, with `N_0 = W_𝒞 ϱ₀` (`eq:numerator-integral`).  Then
"the quotient of the two integrals at the step `K'` is the expectation at the cutoff `K`"
(`eq:two-integrals`), and dividing by `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)` gives `W_K(𝒞)`.

This file assembles that run for a construction of [WL] (`ZeroCouplingSetting.WLConstruction`):
its tube setting (`ParameterConstants.levelTubeSetting` at the order `K - j_q`), the run data of
the construction on it, the coefficients of the flow and the history `x_k = g_k⁻²` of the running
couplings, and the observable `W_𝒞` read on the fine lattice of the torus.  It proves that the
hypotheses of the run which the construction provides hold (the history, the numbers of the steps
and of the operation, the flow), and that the number of the identity at the stopping step is
`W_K(𝒞)` under one hypothesis on the terms of the run, `HasRIntegralsSteps` (the history sets of
the terms are proved, `CoreTerm.HasHistories`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.levelTubeSetting`,
  `ZeroCouplingSetting.WLConstruction.stoppingTubeSetting`: the tube settings of the run of the
  target on the torus of the theorem, at an order `k ≤ K - j_q` and at the stopping step.
* `ZeroCouplingSetting.WLConstruction.flowCoeff`: the coefficients `β_{k+1} + β^c_{k+1}` of the
  flow of the target.
* `ZeroCouplingSetting.WLConstruction.stoppingObservable`: the observable `W_𝒞` on the fine lattice
  of the torus.
* `ZeroCouplingSetting.WLConstruction.stoppingValue`: the number `∫ N_{K'} / (∑_ℓ Z_ℓ · κ)` of the
  identity at the stopping step (`TubeSetting.stoppingValue`), with `κ = ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`.

## Main statements

* `RGConstruction.IsWLConstruction.historyCoeff_eq_zero`: the running couplings of the construction
  are a flow: the coefficients `c_{j+1}(h)` of the factors vanish ([WL] `def:construction`).
* `ZeroCouplingSetting.WLConstruction.isHistory_levelTubeSetting`,
  `ZeroCouplingSetting.WLConstruction.isStepNumbers_levelTubeSetting`,
  `ZeroCouplingSetting.WLConstruction.isOperationNumbers_levelTubeSetting`: the hypotheses of the
  run which the construction provides.
* `ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect`: **[WL] `eq:two-integrals` at
  the stopping step**: the number of the identity is `W_K(𝒞)`, under the hypothesis
  `HasRIntegralsSteps` of the run.

## References

* [WL] `def:construction`, `sec:two-integrals`, `eq:two-integrals`, `eq:numerator-integral`,
  `sec:identity`, `thm:stopping-identity`, `eq:stopping-sites`, `lem:infinite-volume`,
  `def:renormalised-expectation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

open ConstructionConstants ParameterConstants.TubeSetting

namespace RGConstruction.IsWLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {rg : RGConstruction G L} {PC : ParameterConstants L} {T : TermConstants}
  {P : ZeroCouplingSetting G L} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} {𝔇 : PC.RunFamily G}

/-- **The running couplings of the construction of [WL] are a flow** ([WL] `def:construction`:
"`x_{k+1} ≔ x_k - β_{k+1} - β^c_{k+1}` … so that the factors `F_{k+1}` of Theorem `thm:densities`
are one"): the coefficients `c_{j+1}(h) = x_j - x_{j+1} - β_{j+1}(h) - β^c_{j+1}(h)` of the factors
(`TubeSetting.historyCoeff`) vanish at the steps `j < K` of the run of the target. -/
theorem historyCoeff_eq_zero (h : rg.IsWLConstruction PC T P βc 𝔇) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ PC.γ₀) {K j : ℕ} (hj : j < K) :
    historyCoeff (PC.flowCoeff P βc (tube hg hle) K) (rg.invSq K gbar) j = 0 :=
  (historyCoeff_eq_zero_iff _ _ _).2 (h.invSq_succ gbar hg hle K j hj)

end RGConstruction.IsWLConstruction

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

include hle in
/-- `ḡ ≤ γ₀` for the bound `γ₀` of the constants of the construction. -/
theorem le_γ₀ : gbar ≤ w.PC.γ₀ :=
  hle.trans_eq w.isWLConstruction.γ₀_eq

/-- The stopping index of the construction is that of its constants ([WL] `def:stopping-index`). -/
theorem stoppingIndex_eq : w.rg.stoppingIndex = w.PC.stoppingData.stoppingIndex :=
  w.isWLConstruction.stoppingIndex_eq

/-- **The coefficients `β_{k+1}(h) + β^c_{k+1}(h)` of the flow of the target `(K, ḡ)`** ([WL]
`def:construction`, `eq:beta-definition`; `ParameterConstants.flowCoeff` of the tube of the
target). -/
def flowCoeff (K : ℕ) : ℕ → (ℕ → ℝ) → ℝ :=
  w.PC.flowCoeff P w.βc (tube hg (w.le_γ₀ hle)) K

/-- **The tube setting of the order `k ≤ K - j_q` of the run of the target on the torus of the
theorem** (`ParameterConstants.levelTubeSetting`; [WL] `def:construction`, `lem:infinite-volume`),
with the stopping index of the RG construction. -/
def levelTubeSetting (K q mT k : ℕ) (hk : k + w.rg.stoppingIndex gbar q ≤ K) : w.PC.TubeSetting :=
  w.PC.levelTubeSetting hg (w.le_γ₀ hle) K q mT k (w.stoppingIndex_eq ▸ hk)

/-- **The tube setting of the stopping step** ([WL] `sec:identity`): the order `K' = K - j_q` of the
run of the target on the torus of the theorem, whose lattice of the order `K'` is `𝕋_{j_q}`, with
`2 L^{m_T + j_q}` sites per side ([WL] `eq:stopping-sites`). -/
def stoppingTubeSetting (mT q K : ℕ) (hK : w.rg.stoppingIndex gbar q ≤ K) : w.PC.TubeSetting :=
  w.levelTubeSetting hg hle K q mT (K - w.rg.stoppingIndex gbar q) (by omega)

variable {w hg hle}

@[simp]
theorem levelTubeSetting_tube {K q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ K) :
    (w.levelTubeSetting hg hle K q mT k hk).tube = tube hg (w.le_γ₀ hle) := rfl

@[simp]
theorem levelTubeSetting_K {K q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ K) :
    (w.levelTubeSetting hg hle K q mT k hk).K = K := rfl

@[simp]
theorem levelTubeSetting_k {K q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ K) :
    (w.levelTubeSetting hg hle K q mT k hk).k = k := rfl

@[simp]
theorem stoppingTubeSetting_k {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K) :
    (w.stoppingTubeSetting hg hle mT q K hK).k = K - w.rg.stoppingIndex gbar q := rfl

/-- **The fine lattice of the run is that of `𝔼_K`**: the lattice of the order `0` of the tube
setting of the stopping step has `L^{K-q} · 2 L^{m_T + q}` sites per side, the lattice of the
expectation of `W_K(𝒞)` (`renormExpect`; `ParameterConstants.cellNum_levelTubeSetting`). -/
theorem cellNum_zero_stoppingTubeSetting {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K) :
    (w.stoppingTubeSetting hg hle mT q K hK).cubeSystem.cellNum 0 =
      L ^ (K - q) * (2 * L ^ (mT + q)) :=
  ParameterConstants.cellNum_levelTubeSetting (w.stoppingIndex_eq ▸ (by omega)) (Nat.zero_le _)

/-- **The running couplings are a history of the tube setting** ([WL] `def:construction`: "the
couplings are defined up to the step `k ≤ K` as long as `(x₀, …, x_k)` is a history of the tube";
`RGConstruction.IsWLConstruction.isHistory`). -/
theorem isHistory_levelTubeSetting {K q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ K) :
    (w.levelTubeSetting hg hle K q mT k hk).tube.IsHistory K k (w.rg.invSq K gbar) :=
  (w.isWLConstruction.isHistory gbar hg (w.le_γ₀ hle) K).mono (by omega)

/-- **The numbers of the steps of the run satisfy the Core's hypotheses**
(`ParameterConstants.RunFamily.IsSettingRun.isStepNumbers`; [WL] `prop:construction-admissible`,
`thm:densities`). -/
theorem isStepNumbers_levelTubeSetting {K q mT k : ℕ} (hk : k + w.rg.stoppingIndex gbar q ≤ K) :
    ∀ j < k, (w.runFamily.runData (w.levelTubeSetting hg hle K q mT k hk)).IsStepNumbers
      ((w.levelTubeSetting hg hle K q mT k hk).parameterSystem (w.rg.invSq K gbar)).coupling j :=
  w.isWLConstruction.isWLRun.isStepNumbers _ _ (isHistory_levelTubeSetting hk)

/-- **The run data have the numbers of the operation of the Core** on the torus of the theorem, for
`m_T + q ≥ 1`: the torus admits the steps up to `K - j_q` ([WL] `lem:infinite-volume`,
`ParameterConstants.admits_levelTubeSetting`), on which `RunFamily.IsWLRun.isOperationNumbers`
provides them. -/
theorem isOperationNumbers_levelTubeSetting {K q mT k : ℕ}
    (hk : k + w.rg.stoppingIndex gbar q ≤ K) (hmq : 1 ≤ mT + q) :
    (w.levelTubeSetting hg hle K q mT k hk).IsOperationNumbers
      (w.runFamily.runData (w.levelTubeSetting hg hle K q mT k hk)) :=
  w.isWLConstruction.isWLRun.isOperationNumbers _
    (ParameterConstants.admits_levelTubeSetting _ hmq)

/-- **The running couplings are a flow of the coefficients of the target** (`flowCoeff`;
`RGConstruction.IsWLConstruction.historyCoeff_eq_zero`): the factors of the run are one. -/
theorem historyCoeff_flowCoeff_eq_zero {K j : ℕ} (hj : j < K) :
    historyCoeff (w.flowCoeff hg hle K) (w.rg.invSq K gbar) j = 0 :=
  w.isWLConstruction.historyCoeff_eq_zero hg (w.le_γ₀ hle) hj

variable (w hg hle)

/-- **The observable `W_𝒞` on the fine lattice of the run** ([WL] `eq:ensemble-observable`,
`eq:numerator-integral`: `N_0 = W_𝒞 ϱ₀`): the observable of an ensemble at the level `q`, whose
loops are paths of `𝕋_q`, read on the lattice of the order `0` of the tube setting of the stopping
step, `L^{K-q}` times finer (`Ensemble.castObservable`, `cellNum_zero_stoppingTubeSetting`). -/
def stoppingObservable {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) :
    GField G ((w.stoppingTubeSetting hg hle mT q K hK).cubeSystem.cellNum 0) → ℂ :=
  E.castObservable (L ^ (K - q)) (cellNum_zero_stoppingTubeSetting hK)

variable {w hg hle} in
theorem measurable_stoppingObservable {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) : Measurable (w.stoppingObservable hg hle hK E) :=
  E.measurable_castObservable _ _

/-- **The number of the identity at the stopping step** ([WL] `thm:stopping-identity`, the proof:
`Z_K(𝒞) = ∫ N_{K'}`, `Z_K = ∑_ℓ Z_ℓ`): `∫ N_{K'} / (∑_ℓ Z_ℓ · ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ))` for the run
of the target on the torus of the theorem (`TubeSetting.stoppingValue`), with the run data of the
construction, the coefficients of its flow, the history of its running couplings and the observable
`W_𝒞` (`stoppingObservable`).  It is `W_K(𝒞)` (`stoppingValue_eq_renormExpect`). -/
def stoppingValue {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) : ℂ :=
  (w.stoppingTubeSetting hg hle mT q K hK).stoppingValue
    (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
    (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E)
    (measurable_stoppingObservable hK E) _ le_rfl
    (E.loops.map fun p ↦ w.rg.normalisation K q gbar p.1 p.2).prod

/-- **[WL] `eq:two-integrals` at the stopping step: the number of the identity is `W_K(𝒞)`** ([WL],
the proof of `thm:stopping-identity`: "`Z_K(𝒞) = ∫ N_{K'}` … `∑_ℓ Z_ℓ = ∫ ϱ_{K'} = Z_K` … Dividing
by `Z_K` and by this number, and using `eq:two-integrals` and `def:renormalised-expectation`"), for
`m_T + q ≥ 1`, under one hypothesis on the run: the integrals of the `𝐑`-operation
(`TubeSetting.HasRIntegralsSteps`); the history sets of the terms of the run are proved
(`CoreTerm.HasHistories`).  The run is the flow of the target
(`historyCoeff_flowCoeff_eq_zero`), so the numerator is `∫ W_𝒞 ϱ₀` and the total mass `∫ ϱ₀`
(`stoppingValue_eq_expect_div_of_isFlow`), whose quotient is the expectation `𝔼_K[W_𝒞]` at
`β = g₀⁻²` on the lattice of the order `0`, which is that of `𝔼_K`
(`Ensemble.expect_castObservable`). -/
theorem stoppingValue_eq_renormExpect [ConnectedSpace G.carrier] {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (hrun : (w.stoppingTubeSetting hg hle mT q K hK).HasRIntegralsSteps
      (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
      (w.rg.invSq K gbar)) :
    w.stoppingValue hg hle hK E = w.rg.renormExpect mT q gbar E K := by
  set S := w.stoppingTubeSetting hg hle mT q K hK
  rw [stoppingValue, S.stoppingValue_eq_expect_div_of_isFlow (w.runFamily.runData S)
    (w.flowCoeff hg hle K) (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E)
    (measurable_stoppingObservable hK E) (w.runFamily.isRunData S)
    (isOperationNumbers_levelTubeSetting _ hmq) (w.isWLConstruction.isWLRun.isStageRoomNumbers _)
    (isHistory_levelTubeSetting _)
    (w.isWLConstruction.isWLRun.hasRegularHistories S) hrun le_rfl
    (isStepNumbers_levelTubeSetting _)
    (fun _ hj ↦ historyCoeff_flowCoeff_eq_zero (hj.trans_le (Nat.sub_le K _)))
    ⟨1, E.norm_castObservable_le_one _ _⟩ (E.castObservable_smul _ _),
    stoppingObservable, Ensemble.expect_castObservable]
  rfl

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
