module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw

/-!
# Matching a history to a run of the Core

In the proof of Core `thm:r-operation`, the sum over first-class choices in
`eq:r-exponentiation` is taken with the new background and the remaining fields fixed.
The history keeps the summands as separate terms. We compare their sum with the term
of the Core by testing the fields recorded on both sides, at each label and set of marks.
Matching here compares a history with the summed run on the same torus. In [WL]
`lem:matched-decomposition` two runs of depths `K` and `K + 1` match terms at the shared scales.

The recorded laws agree at order zero for an `IsWL` run. At positive orders the history
records the outer variable of Core `lem:step-term`. Equality of laws after summing the
first-class choices remains to be proved.

## Main definitions

* `MarkedDensity.SameRecordedLaw` compares two loops by tests of the key, the block field,
  the background and the recorded fluctuations.
* `ParameterConstants.TubeSetting.IsMatchedRun` asks for this equality for the constant loop
  `1` at every order through the last order of the tube.

## Main statements

* `MarkedDensity.SameRecordedLaw.sameJointLaw` forgets the fluctuations.
* `HistoryRun.IsWL.sameRecordedLaw_zero` starts the comparison at the bare density.
* `isMatchedRun_of_step` reduces matching to preservation of the law at each successor.
* `IsMatchedRun.sameLabelMasses` gives equality of label masses for a history of finite mass.

## Implementation notes

The tests read `CoreTerm.fluct` as stored. They do not test the pending variables of
Supplement `prop:ensemble-operation`. The comparison uses the integrals of
`TermExpansion.SameKeyLaw`, with the same convention for nonintegrable functions.
No existence of a matched run is asserted here.

## References

* Core `thm:inductive`, `thm:r-operation`(i), `eq:r-exponentiation`.
* [WL] `thm:densities`, `prop:large-field-weight`.
* Supplement `prop:ensemble-operation`(ii).
-/

@[expose] public section

open scoped ENNReal

namespace CoreLean.WilsonLoop

namespace MarkedDensity

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {hn : n ≤ C.k}

/-- Equality of the integrals of two loops against every bounded measurable test of
`((V, U), A')` at each key (Core `thm:r-operation`, Supplement `prop:ensemble-operation`).
The test and its bound may depend on the key. For every predicate on the keys we sum over
the terms whose keys satisfy it. -/
def SameRecordedLaw (s : MarkedDensity C G n hn) (W : ∀ i, (s.density.term i).Field → ℂ)
    (s' : MarkedDensity C G n hn) (W' : ∀ i, (s'.density.term i).Field → ℂ) : Prop :=
  s.density.toDensityExpansion.toTermExpansion.SameKeyLaw s.key
    (fun i y ↦ ((s.density.term i).blockBackground y, (s.density.term i).fluct y)) W
    s'.density.toDensityExpansion.toTermExpansion s'.key
    (fun i y ↦ ((s'.density.term i).blockBackground y, (s'.density.term i).fluct y)) W'

/-- A test of the block field and background in Supplement `prop:ensemble-operation`
pulls back to a test independent of the recorded fluctuations, with the same bound. -/
theorem SameRecordedLaw.sameJointLaw {s s' : MarkedDensity C G n hn}
    {W : ∀ i, (s.density.term i).Field → ℂ} {W' : ∀ i, (s'.density.term i).Field → ℂ}
    (h : s.SameRecordedLaw W s' W') : s.SameJointLaw W s' W' :=
  TermExpansion.SameKeyLaw.comp_obs Prod.fst measurable_fst h

end MarkedDensity

namespace ParameterConstants.TubeSetting

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- At every order, the history and `R` give the same law of the recorded fields after
summing by label and retained marks (Core `thm:r-operation`(i), `eq:r-exponentiation`).
The conditions on `R` in [WL] `thm:densities` are separate, in `HistoryRun.IsWL`.

For an `IsWL` run the law agrees at order zero (`HistoryRun.IsWL.sameRecordedLaw_zero`).
At positive orders the integral identities of Core `thm:r-operation` for functions of
the block field alone do not supply the step hypothesis of `isMatchedRun_of_step`. -/
def IsMatchedRun (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (R : S.HistoryRun G) : Prop :=
  ∀ n (hn : n ≤ S.k), (S.markedHistory 𝔇 β x n hn).SameRecordedLaw (fun _ _ ↦ 1)
    (R.density n hn).toMarkedDensity fun _ _ ↦ 1

variable {S}

/-- The recorded laws agree at order zero in [WL] `thm:densities`. Both runs start from
the bare density and have no marks at this order. -/
theorem HistoryRun.IsWL.sameRecordedLaw_zero {R : S.HistoryRun G} {x : ℕ → ℝ}
    {K : DensityConstructionConstants} {O : ROperationConstants} (h : R.IsWL x K O)
    (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) :
    (S.markedHistory 𝔇 β x 0 (Nat.zero_le _)).SameRecordedLaw (fun _ _ ↦ 1)
      (R.density 0 (Nat.zero_le _)).toMarkedDensity fun _ _ ↦ 1 := by
  rw [h.markedHistory_zero 𝔇 β]
  exact TermExpansion.SameKeyLaw.refl

/-- For a matched run, the masses of each label in [WL] `prop:large-field-weight` agree
at every order. Finiteness of the history's total mass is assumed here (expected from
[WL] `thm:densities`(i)). The run has finite mass by `HistoryRun.totalMass_ne_top`. -/
theorem IsMatchedRun.sameLabelMasses {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.IsMatchedRun 𝔇 β x R) (n : ℕ) (hn : n ≤ S.k)
    (h₁ : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.SameLabelMasses
      (R.density n hn).density.toDensityExpansion :=
  MarkedDensity.SameJointLaw.sameLabelMasses (s := S.markedHistory 𝔇 β x n hn)
    (s' := (R.density n hn).toMarkedDensity) h₁ (R.totalMass_ne_top n hn) (h n hn).sameJointLaw

/-- Induction on the order in [WL] `thm:densities`. Preservation of the recorded law
through a step and its operation is assumed here (expected from Core `thm:inductive`,
`thm:r-operation` and `eq:r-exponentiation`). The integral identities in `StepFrame.IsStepOf`
and `StepFrame.IsOperationOf` test only the block field `V`, so they do not supply this step for
the law which includes the recorded outer variables. -/
theorem isMatchedRun_of_step {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    {R : S.HistoryRun G} {K : DensityConstructionConstants} {O : ROperationConstants}
    (h : R.IsWL x K O)
    (hs : ∀ n (hn : n < S.k), (S.markedHistory 𝔇 β x n hn.le).SameRecordedLaw (fun _ _ ↦ 1)
        (R.density n hn.le).toMarkedDensity (fun _ _ ↦ 1) →
      (S.markedHistory 𝔇 β x (n + 1) hn).SameRecordedLaw (fun _ _ ↦ 1)
        (R.density (n + 1) hn).toMarkedDensity fun _ _ ↦ 1) : S.IsMatchedRun 𝔇 β x R := by
  intro n hn
  induction n with
  | zero => exact h.sameRecordedLaw_zero 𝔇 β
  | succ n ih => exact hs n hn (ih (Nat.le_of_succ_le hn))

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
