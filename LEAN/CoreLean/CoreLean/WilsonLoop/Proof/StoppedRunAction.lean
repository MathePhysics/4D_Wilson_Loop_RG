module

public import CoreLean.WilsonLoop.Proof.StoppedActionData
public import CoreLean.WilsonLoop.Proof.StoppedCounterterms
public import CoreLean.WilsonLoop.Proof.StoppedDensityRate
import CoreLean.WilsonLoop.Proof.StoppedLayers

/-!
# Action cancellation for the densities of two stopped runs

## Main definitions

* `DensityCouplings.lateAction` combines the negative Wilson action at order `n`
  with the action counterterms of orders `l + 1` through `n`.

## Main statements

* `DensityCouplings.neg_action_sub_sum_eq_lateAction_sub_sum` separates the early
  counterterms from the late action.
* `CoreTerm.IsDensityTerm.lateAction_eq` reduces this expression for any density term
  with empty large-field region at `l` to the negative action times the running inverse
  square at `l`, given the flow identities.
* `ParameterConstants.TubeSetting.IsHistoryCoreRun.lateAction_eq` is this reduction for the
  densities of a Core run along a flow.
* `StoppingTerms.Matching.PreservesHistory.empty_before_youngDepth` gives the two empty
  regions for a young pair, including the all-small-field pair.

## Implementation notes

The common order `l = K - H` is computed with the interval length of run A. Apply the
action identity to each representative of the matched histories at `K, n, l` in run A
and `K + 1, n + 1, l + 1` in run B. The shift includes the extra order of run B among
the unit cutoffs. Each identity holds on the run's own configuration space, before
taking real parts in the estimate of the difference.

## References

* Supplement `def:matched-terms`(iii), `lem:matched-terms`, `prop:two-run-stopping`,
  `eq:stopped-density`.
* [WL] `eq:position-coupling`, `eq:regular-part`, `thm:densities`, `def:construction`,
  `eq:history-factor`, `eq:young-old`.
* Core `eq:coupling-defect`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

namespace DensityCouplings

variable {N : ℕ} {C : CubeSystem} (D : DensityCouplings N C)
  (φ : ℕ → Site C.size → ℝ) (l n : ℕ) (U : Config N C.size)

/-- The action contribution in Supplement `prop:two-run-stopping`. The counterterms
through `l` remain with the centred regular terms of [WL] `eq:regular-part`. -/
def lateAction : ℂ :=
  -weightedAction (invCouplingSq D.coupling φ n) U -
    ∑ j ∈ Ico l n, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) *
      weightedAction (φ (j + 1)) U

/-- In Supplement `eq:stopped-density`, the step indexed by `j` uses both coefficients
and the cutoff of order `j + 1` in [WL] `eq:regular-part`. -/
theorem lateAction_def :
    D.lateAction φ l n U =
      -weightedAction (invCouplingSq D.coupling φ n) U -
        ∑ j ∈ Ico l n, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) *
          weightedAction (φ (j + 1)) U :=
  rfl

/-- Split the action in `TermAction.eval` and the counterterm sum in `TermAction.regularPart`
([WL] `eq:regular-part`) at order `l`. Taking `φ` to be the term's cutoff leaves precisely
the orders through `l` outside the late action of Supplement `prop:two-run-stopping`. -/
theorem neg_action_sub_sum_eq_lateAction_sub_sum {l n : ℕ} (hl : l ≤ n) (U : Config N C.size) :
    -weightedAction (invCouplingSq D.coupling φ n) U -
        ∑ j : Fin n, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (φ (j + 1)) U =
      D.lateAction φ l n U -
        ∑ j ∈ range l, ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (φ (j + 1)) U := by
  rw [D.lateAction_def, Fin.sum_univ_eq_sum_range
    (fun j ↦ ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (φ (j + 1)) U) n,
    ← sum_range_add_sum_Ico _ hl, sub_add_eq_sub_sub, sub_right_comm]

end DensityCouplings

/-- The cancellation in Supplement `prop:two-run-stopping` for any term of Core
`def:density`. We assume the flow identities of [WL] `def:construction` for the couplings
through order `n`. No restriction on the large fields after `l` is needed. -/
theorem CoreTerm.IsDensityTerm.lateAction_eq
    {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {t : CoreTerm C G n} {c : DensityConstants C G}
    {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp)
    {x : ℕ → ℝ} (hz : ∀ j < n, D.couplingDefect j = 0)
    (hg : ∀ j ≤ n, (D.coupling j ^ 2)⁻¹ = x j) {l : ℕ} (hl : l ≤ n) (hZ : t.label.Z l = ∅)
    (U : Config N C.size) :
    D.lateAction t.action.cutoff l n U = -(x l : ℂ) * CoreLean.action U := by
  rw [DensityCouplings.lateAction_def, D.neg_action_sub_counterterms hl
    (ht.cutoff_eq_one_of_Z_eq_empty hl hZ) (fun j hj ↦ hz j (mem_Ico.mp hj).2), hg l hl]

/-- The cancellation in Supplement `prop:two-run-stopping` for the terms of the density of order
`n` of a Core run ([WL] `thm:densities`(ii)), if the history is a flow of the coefficients through
order `n` ([WL] `def:construction`). -/
theorem ParameterConstants.TubeSetting.IsHistoryCoreRun.lateAction_eq
    {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {K : DensityConstructionConstants} {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}
    {x : ℕ → ℝ} {R : S.HistoryRun G} (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hflow : ∀ j < n, historyCoeff (β₁ + βc) x j = 0)
    (i : (R.density n hn).density.Index) {l : ℕ} (hl : l ≤ n)
    (hZ : ((R.density n hn).density.term i).label.Z l = ∅)
    (U : Config N S.cubeSystem.size) :
    (R.density n hn).density.couplings.lateAction
      ((R.density n hn).density.term i).action.cutoff l n U = -(x l : ℂ) * action U :=
  ((h.isDensity n hn).term i).lateAction_eq (h.couplingDefect_eq_zero hx hn hflow)
    (h.inv_coupling_sq_eq hx hn) hl hZ U

/-- Recasting the stopping order preserves every property of the label at corresponding
indices. In Supplement `prop:two-run-stopping` this transports emptiness of the large-field
region from the matched index of run B back to its original index (`def:matched-terms`). -/
theorem StoppingTerms.label_castStep {W : ℂ} {L n n' : ℕ} (T : StoppingTerms W L n)
    (h : n = n') {i : (T.castStep h).expansion.Index} {j : T.expansion.Index} (hij : HEq i j)
    (p : ∀ {C : CubeSystem} {k : ℕ}, Label C k → Prop) :
    p ((T.castStep h).label i) ↔ p (T.label j) := by
  subst h
  cases hij
  rfl

/-- In Supplement `prop:two-run-stopping`, a pair young in the sense of [WL] `eq:young-old`
has empty large-field regions at the common cut, at orders `l` and `l + 1` respectively.
Here `n = K - j` and `l = K - H(K)`. We assume `4 (j + 1) ≤ H(K)`, which holds for fixed
`j` and large `K` by `ComparisonScales.eventually_four_mul_le_intervalLength`.
A history-preserving matching on shifted grids is assumed here (expected from Supplement
`def:matched-terms`(iii) and `lem:matched-terms`). -/
theorem StoppingTerms.Matching.PreservesHistory.empty_before_youngDepth
    {W W' : ℂ} {L n l j K : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
    {M : A.Matching B} {H : A.ComponentHistory} {J : B.ComponentHistory}
    (hM : M.PreservesHistory H J) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (S : ComparisonScales) (hK : n + j = K) (hl : l + S.intervalLength K = K)
    (hj : 4 * (j + 1) ≤ S.intervalLength K)
    {i : A.expansion.Index} (hy : H.IsYoung (n - S.youngDepth K) i) :
    l ≤ n ∧ (A.label i).Z l = ∅ ∧ (B.label (M i)).Z (l + 1) = ∅ := by
  have hlt : l < n - S.youngDepth K := by
    rw [S.youngDepth_eq]
    omega
  have hln := hlt.le.trans (Nat.sub_le _ _)
  have hy' := (hM.isYoung_succ_iff hC _ i).mpr hy
  exact ⟨hln, hy.Z_eq_empty hlt hln,
    hy'.Z_eq_empty (Nat.succ_lt_succ hlt) (Nat.succ_le_succ hln)⟩

end CoreLean.WilsonLoop
