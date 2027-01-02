module

public import CoreLean.WilsonLoop.Proof.PendingLaw
public import CoreLean.WilsonLoop.Proof.RetainedOperationCore
public import CoreLean.WilsonLoop.Proof.PendingLaw
public import CoreLean.WilsonLoop.Proof.RetainedStepLaw

/-!
# The joint laws of a run of the Core — Core `thm:inductive`, `eq:r-exponentiation`

The concrete history of [WL] `def:construction` keeps every part of an operation as a term, and a
run of Core `thm:inductive` has one term for each label and marks.  This file compares the two at
every order, by induction on the order.  The induction carries the law of the retained states
(`MarkedDensity.SameRetainedLaw`): the block field, the live data and the outer variables on the
outer bonds.  The step and the operation read all of these, so the law of the block field and the
background (`HasJointLaws`) is too weak as an induction hypothesis.  It follows at the end
(`HasRetainedLaws.hasJointLaws`).

## Main definitions

* `ParameterConstants.TubeSetting.HistoryRun.HasRetainedIdentities`: the steps and the operations of
  the run have their integral identities for functions of the retained state.  It is a hypothesis of
  the results below.

## Main statements

* `ParameterConstants.TubeSetting.hasRetainedLaws_of_step`: the induction on the order.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.hasRetainedLaws`: equal retained laws at every
  order, if the run has the identities and the history drops no term.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.hasJointLaws`: equal joint laws at every order,
  under the same hypotheses.

## Implementation notes

The hypotheses on the run are clauses of `IsHistoryCoreRun`, and not that structure, because it
contains the laws with the pending family.  None of them concerns the densities of the history.

## References

* Core, `lem:step-term`, `thm:step-density`, `def:r-operation`, `thm:r-operation`(i), (iii), (iv),
  (v), `eq:r-exponentiation`, `thm:inductive`.
* [WL] `def:construction`, `eq:history-factor`, `thm:densities`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} {S : PC.TubeSetting}

/-! ### The laws of the retained states at every order -/

/-- **The steps and the operations of a run have their identities for functions of the retained
state** (Core `lem:step-term`, `thm:step-density`; `thm:r-operation`(iii), (iv),
`eq:r-exponentiation`), at every order.  The Core proves them for the run which it constructs, and
the run records them for functions of the block field only (upstream issue 112, items 8 and 9), so
this is a hypothesis where it is used. -/
structure HistoryRun.HasRetainedIdentities (R : S.HistoryRun G) : Prop where
  /-- The identity of each step, with the factor `F_{n+1}` of the run. -/
  step : ∀ n (hn : n < S.k), R.Φ.HasRetainedStepIdentity hn (R.Φ.stepFactor (R.run.fresh n hn))
    (R.density n hn.le) (R.run.fresh n hn)
  /-- The identity of each operation. -/
  operation : ∀ n (hn : n < S.k), R.Φ.HasRetainedOperationIdentity R.hL R.op R.s₀
    (R.run.fresh n hn) (R.density (n + 1) hn)

variable {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G}
  {K : DensityConstructionConstants} {O : ROperationConstants}

/-- **Induction on the order** (the proof of Core `thm:inductive`; [WL] `thm:densities`).  Both runs
start with the bare density.  If the step keeps the equality of the retained laws, and so does the
operation after it, then the retained laws agree at every order. -/
theorem hasRetainedLaws_of_step (hW : R.IsWL x K O)
    (hstep : ∀ n (hn : n < S.k),
      (S.markedHistory 𝔇 β x n hn.le).SameRetainedLaw (R.density n hn.le).toMarkedDensity →
        (S.markedFresh 𝔇 β x n hn).SameRetainedLaw (R.run.fresh n hn).toMarkedDensity)
    (hoperation : ∀ n (hn : n < S.k),
      (S.markedFresh 𝔇 β x n hn).SameRetainedLaw (R.run.fresh n hn).toMarkedDensity →
        (S.markedHistory 𝔇 β x (n + 1) hn).SameRetainedLaw
          (R.density (n + 1) hn).toMarkedDensity) :
    S.HasRetainedLaws 𝔇 β x R := by
  intro n hn
  induction n with
  | zero => exact hW.sameRetainedLaw_zero 𝔇 β
  | succ n ih => exact hoperation n hn (hstep n hn (ih (Nat.le_of_succ_le hn)))

/-! ### The laws of a run with the identities -/

namespace HistoryRun.IsWL

variable (hW : R.IsWL x K O) (hN : R.HasNumbersOf 𝔇) (hR : S.IsRunData 𝔇)
  (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
  (hnum : ∀ n < S.k, 𝔇.IsStepNumbers (S.parameterSystem x).coupling n)
  (hE : R.HasRetainedIdentities) (hreg : S.HasRegularHistories 𝔇)
  (hβ : ∀ n < S.k, R.β n + R.βc n = β n x)
  (hD : ∀ n (hn : n < S.k), 𝔇.HasROperationData (S.historyForm 𝔇 β x n hn.le) hn
    (S.historyMarks 𝔇 β x n hn.le) (historyCoeff β x n))
include hW hN hR hop hx hnum hE hreg hβ hD

/-- **The retained laws of a history and of a run of the Core agree at every order** (Core
`thm:step-density`, `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`, the induction in
the proof of `thm:inductive`; [WL] `thm:densities`).  The hypotheses are those of `hasJointLaws`. -/
theorem hasRetainedLaws : S.HasRetainedLaws 𝔇 β x R :=
  hasRetainedLaws_of_step hW
    (fun n hn h ↦ hW.sameRetainedLaw_fresh hN hR hop hx (fun _ hj ↦ hnum _ (hj.trans_lt hn))
      (hE.step n hn) h hreg (hβ n hn))
    fun n hn h ↦ hW.sameRetainedLaw_succ_of_hasROperationData hN hR hop hx
      (fun _ hj ↦ hnum _ (hj.trans_lt hn)) (hE.operation n hn) h (hD n hn)

/-- **The joint laws of a history and of a run of the Core agree at every order** (Core
`thm:step-density`, `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`, the proof of
`thm:inductive`; [WL] `thm:densities`), from the clauses `isWL`, `hasNumbersOf`, `β_eq` and `βc_eq`
of `IsHistoryCoreRun`, the numbers of the history, and two assumptions.  The clause
`IsHistoryCoreRun.hasPendingLaws` is stronger: it also compares the pending family.

* `hE`: the identities of the steps and the operations for functions of the retained state
  (`HasRetainedIdentities`).  They do not follow from the clauses of a run.  They are expected of
  the run which the Core constructs, if it makes the choices which the clauses leave free: the
  cut-off `φ_{n+1}` of each step is `Label.cutoff`, its new terms are those of Core
  `lem:step-term` on the supports `Label.stepSupport`, and the measure of a term after an operation
  is the sum of the images of the measures of its parts on all the fields of its label, not only
  on `V_n`.  For another cut-off, or another integrand with the same integrals against functions
  of the block field, they can fail.
* `hD`: every term of a fresh density of the history has integrals over the old fields, so that the
  operation drops no term (Core `thm:r-operation`(i)).  For a connected group with
  `𝔤 ≠ 0` and couplings small against `a_⋆` (`TubeSetting.IsStageRoomNumbers`) this is
  `hasROperationData_historyDensity`; at an order at which the operation treats nothing it is
  `hasROperationData_of_not_isActive`, which needs neither. -/
theorem hasJointLaws : S.HasJointLaws 𝔇 β x R :=
  (hW.hasRetainedLaws hN hR hop hx hnum hE hreg hβ hD).hasJointLaws hN

end HistoryRun.IsWL

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
