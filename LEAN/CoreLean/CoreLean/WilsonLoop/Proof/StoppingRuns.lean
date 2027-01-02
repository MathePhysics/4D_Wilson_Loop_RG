module

public import CoreLean.WilsonLoop.Proof.RunDensities

/-!
# Properties of the densities of the stopping runs

[WL] (the proof of `prop:large-field-weight`, `sec:cauchy-proof`) states its estimates at the
stopping step `K' = K - j_q` of the run of the target, for every torus size, level, coupling `ḡ`
and `K > j_q`.  This file names that quantifier and gives the Core runs of the stopping runs.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.ForallStoppingRuns`: a property of the densities of the run
  of the target at every stopping step.
* `ZeroCouplingSetting.WLConstruction.IsRunDensities`: `TubeSetting.IsHistoryDensities` with the
  numbers of the construction.  The densities of [WL] `thm:densities` are those of a Core run
  (`ZeroCouplingSetting.WLConstruction.IsCoreRun`).

## Main statements

* `ZeroCouplingSetting.WLConstruction.ForallStoppingRuns.mono`, `.and`, `.of_forall`.
* `ZeroCouplingSetting.WLConstruction.HasDensities.forallStoppingRuns_exists_isCoreRun`: with the
  densities of the Core, every stopping run has a Core run with its joint laws.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **A property of the densities of the run of the target at the stopping step**: at every torus
size and level with `m_T + q ≥ 1`, every `ḡ ≤ γ₀` for which the level is at least `q_♯(c_𝒞, ḡ)` for
some ensemble `𝒞`, and every `K > j_q`, the density `ϱ_{K'}` of the run of the target, with the
run data, the coefficients of the flow and the history of the running couplings, has the
property `Q`. -/
def ForallStoppingRuns (Q : ∀ S : w.PC.TubeSetting, RunData S.cubeSystem G → (ℕ → (ℕ → ℝ) → ℝ) →
    (ℕ → ℝ) → ∀ n : ℕ, n ≤ S.k → Prop) : Prop :=
  ∀ mT q : ℕ, 1 ≤ mT + q → ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), w.rg.constants.qsharp E.repConst g ≤ q →
    ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K),
      Q (w.stoppingTubeSetting hg hle mT q K hK.le)
        (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le)) (w.flowCoeff hg hle K)
        (w.rg.invSq K g) (K - w.rg.stoppingIndex g q) le_rfl

namespace ForallStoppingRuns

variable {w} {Q Q' : ∀ S : w.PC.TubeSetting, RunData S.cubeSystem G → (ℕ → (ℕ → ℝ) → ℝ) →
    (ℕ → ℝ) → ∀ n : ℕ, n ≤ S.k → Prop}

/-- A property which holds at every run holds at the stopping runs. -/
theorem of_forall (h : ∀ S 𝔇 β x n hn, Q S 𝔇 β x n hn) : w.ForallStoppingRuns Q :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ h ..

/-- A consequence of a property of the stopping runs is a property of the stopping runs. -/
theorem mono (h : w.ForallStoppingRuns Q)
    (hQ : ∀ S 𝔇 β x n hn, Q S 𝔇 β x n hn → Q' S 𝔇 β x n hn) : w.ForallStoppingRuns Q' :=
  fun mT q hmq g hg hle E hE K hK ↦ hQ _ _ _ _ _ _ (h mT q hmq g hg hle E hE K hK)

/-- Two properties of the stopping runs hold together. -/
theorem and (h : w.ForallStoppingRuns Q) (h' : w.ForallStoppingRuns Q') :
    w.ForallStoppingRuns fun S 𝔇 β x n hn ↦ Q S 𝔇 β x n hn ∧ Q' S 𝔇 β x n hn :=
  fun mT q hmq g hg hle E hE K hK ↦
    ⟨h mT q hmq g hg hle E hE K hK, h' mT q hmq g hg hle E hE K hK⟩

end ForallStoppingRuns

/-- **The densities of a history of a run are densities with the shared data `D` and the spaces
`𝒮`, with the numbers of the construction** ([WL] `thm:densities`(ii), `lem:infinite-volume`(i)):
`TubeSetting.IsHistoryDensities` with the constants `K` of the densities, the reference length of
half the side, and the coefficients `β_{j+1}(h)` and `β^c_{j+1}(h)` of the construction.

For the densities of [WL] `thm:densities` use a Core run (`IsCoreRun`, given by `HasDensities`);
see `TubeSetting.IsHistoryDensities`. -/
def IsRunDensities (K : DensityConstructionConstants) (S : w.PC.TubeSetting)
    (𝔇 : RunData S.cubeSystem G) (𝒮 : DensitySpaces N S.cubeSystem) (x : ℕ → ℝ)
    (D : DensityCouplings N S.cubeSystem) : Prop :=
  S.IsHistoryDensities 𝔇 𝒮 K.refCoeff (S.cubeSystem.size / 2)
    (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x D

variable {w} in
/-- The defining property of `IsRunDensities`. -/
theorem IsRunDensities.isHistoryDensities {K : DensityConstructionConstants}
    {S : w.PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {𝒮 : DensitySpaces N S.cubeSystem}
    {x : ℕ → ℝ} {D : DensityCouplings N S.cubeSystem} (h : w.IsRunDensities K S 𝔇 𝒮 x D) :
    S.IsHistoryDensities 𝔇 𝒮 K.refCoeff (S.cubeSystem.size / 2)
      (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x D :=
  h

variable {w} in
/-- **Every stopping run has a Core run** ([WL] `thm:densities`(ii)): the instance of `HasDensities`
at the tube settings of the stopping runs, which admit the steps, and the histories of the running
couplings. -/
theorem HasDensities.forallStoppingRuns_exists_isCoreRun {K : DensityConstructionConstants}
    {F : CoreRunNumbers G L} (h : w.HasDensities K F) :
    w.ForallStoppingRuns fun S _ _ x _ _ ↦ ∃ R : S.HistoryRun G, w.IsCoreRun K F S x R := by
  intro mT q hmq g hg hle _ _ K' hK'
  have hk : K' - w.rg.stoppingIndex g q + w.rg.stoppingIndex g q ≤ K' := by omega
  exact h.exists_isCoreRun_levelTubeSetting hg hle hk hmq

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
