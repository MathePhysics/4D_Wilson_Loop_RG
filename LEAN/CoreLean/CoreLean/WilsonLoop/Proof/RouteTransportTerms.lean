module

public import CoreLean.WilsonLoop.Proof.JointLawTransport
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.RunPendingReading
public import CoreLean.WilsonLoop.Proof.StepParent

/-!
# The step and the operation of a run on loops, term by term

The step of Core `thm:step-density` makes each fresh term from one term of `ϱ^h_n`. The operation
of Core `thm:r-operation` makes each term of `ϱ^h_{n+1}` from one fresh term. This file defines the
loops which the two maps carry and the term from which each new term is made. The transport of the
joint law of a loop (Supplement `prop:ensemble-operation`(ii)) at one such parent is proved in
`RouteTransportStep` and `RouteTransportOperation`.

## Main definitions

* `TubeSetting.markedFresh`: the fresh density with its marks.
* `TubeSetting.freshLoop` and `TubeSetting.nextLoop` carry loops through the step and the
  operation, respectively.
* `TubeSetting.freshParent` and `TubeSetting.nextFreshParent`: the term from which a fresh term,
  and the fresh term from which a term of the next order, is made.

## Main statements

* `TubeSetting.isBoundedLoop_freshLoop` and `TubeSetting.isBoundedLoop_nextLoop`: both maps keep
  bounded Borel loops.

## Implementation notes

The tests at the children of one parent pull back to a function of the key and the observables of
the parent, the same function for all parents. The observables include the pending family of the
relic regions and of the regions absorbed in them. For the step this is
`TubeSetting.exists_routePullback_freshLoop_pending` in `Proof/RouteTransportStep.lean`, and for the
operation `TubeSetting.exists_routePullback_nextLoop_pending` in
`Proof/RouteTransportOperation.lean`. With `TermExpansion.Transports.of_parent_prod` the two
statements give the transports of `SummedRoute`, with and without the pending family. Their content
is that the test does not depend on the parent beyond its key and its observables. That the children
of a parent read the loop at this parent only is part of the definitions
(`Density.stepOptFactor_congr`).

## References

[WL] `eq:carried-step`, `thm:inductive-step`, `sec:assembly`, Supplement
`prop:ensemble-operation`, Core `lem:step-term`, `thm:step-density` and `thm:r-operation`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- The fresh density of Core `thm:step-density` with the fresh marks obtained from
the retained marks at order `n` (`RunData.freshMarks`). -/
def markedFresh (n : ℕ) (hn : n < S.k) : MarkedDensity S.cubeSystem G (n + 1) hn :=
  ⟨𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n),
    𝔇.freshMarks (S.historyForm 𝔇 β x n hn.le) hn
      (𝔇.retainedMarks (Density.initialForm (S.parameterSystem x).coupling) (historyCoeff β x) n
        hn.le) (historyCoeff β x n)⟩

/-- The loop which the step carries, `W ↦ F(W)` (Core `thm:step-density`). -/
def freshLoop (n : ℕ) (hn : n < S.k)
    (W : ∀ i, ((S.markedHistory 𝔇 β x n hn.le).density.term i).Field → ℂ) :
    ∀ i, ((S.markedFresh 𝔇 β x n hn).density.term i).Field → ℂ :=
  Density.stepOptFactor W (𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn)

/-- The loop which the operation carries, `v ↦ 𝐑(v)` (Core `thm:r-operation`). -/
def nextLoop (n : ℕ) (hn : n < S.k)
    (v : ∀ i, ((S.markedFresh 𝔇 β x n hn).density.term i).Field → ℂ) :
    ∀ i, ((S.markedHistory 𝔇 β x (n + 1) hn).density.term i).Field → ℂ :=
  Density.rCoreMeanFactorOn
    (𝔇.nextData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n))
    (𝔇.oldComponents (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n)) 𝔇.hL
    (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 v

/-- The fresh density of Core `thm:step-density` has finitely many terms. -/
instance instFiniteIndexMarkedFresh (n : ℕ) (hn : n < S.k) :
    Finite (S.markedFresh 𝔇 β x n hn).density.Index :=
  have := Density.instFiniteIndexStepOpt (S.historyDensity 𝔇 β x n hn.le)
    (𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn)
  Density.instFiniteIndexMulFactor _ (historyCoeff β x n)

/-! ### Bounded loops -/

section Bounded

variable {S 𝔇 β x}

/-- The step carries bounded Borel loops to bounded Borel loops on the fresh density
([WL] `eq:carried-step`, Core `thm:step-density`). -/
theorem isBoundedLoop_freshLoop (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {W : ∀ i, ((S.markedHistory 𝔇 β x n hn.le).density.term i).Field → ℂ}
    (hW : (S.markedHistory 𝔇 β x n hn.le).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
      W) :
    (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
      (S.freshLoop 𝔇 β x n hn W) :=
  have ⟨_, B, hB⟩ := hW
  ⟨Density.measurable_stepOptFactor W _, B, Density.norm_stepOptFactor_le W
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum)
    (S.isPositive_historyDensity 𝔇 β x n hn.le) hB⟩

/-- The operation carries bounded Borel loops on the fresh density to bounded Borel loops
([WL] `eq:carried-step`, Core `thm:r-operation`). -/
theorem isBoundedLoop_nextLoop {n : ℕ} (hn : n < S.k)
    {v : ∀ i, ((S.markedFresh 𝔇 β x n hn).density.term i).Field → ℂ}
    (hv : (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop v) :
    (S.markedHistory 𝔇 β x (n + 1) hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
      (S.nextLoop 𝔇 β x n hn v) :=
  have ⟨hm, B, hB⟩ := hv
  let D := 𝔇.nextData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
    (historyCoeff β x n)
  ⟨Density.measurable_rCoreMeanFactorOn D _ _ _ _ _ _ hm, B, fun p y ↦
    Density.norm_rCoreMeanFactorOn_le D _ _ _ _ _ _
      (𝔇.isPositive_fresh (S.isPositive_historyDensity 𝔇 β x n hn.le) hn _)
      ((norm_nonneg _).trans (hB p.1.1 ((D p.1).basePoint y))) (hB p.1.1) y⟩

end Bounded

/-! ### The terms of origin -/

/-- The term of `ϱ^h_n` from which a fresh term is made (Core `lem:step-term`). -/
def freshParent (n : ℕ) (hn : n < S.k) :
    (S.markedFresh 𝔇 β x n hn).density.Index → (S.markedHistory 𝔇 β x n hn.le).density.Index :=
  fun q ↦ Density.stepOptParent q

/-- The fresh term from which a term of `ϱ^h_{n+1}` is made (Core `def:r-operation`). Its
`freshParent` is the term of origin `RunData.nextParent`. -/
def nextFreshParent (n : ℕ) (hn : n < S.k) :
    (S.markedHistory 𝔇 β x (n + 1) hn).density.Index →
      (S.markedFresh 𝔇 β x n hn).density.Index :=
  fun p ↦ p.1.1

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
