module

public import CoreLean.WilsonLoop.Proof.RouteTransportTerms
import CoreLean.WilsonLoop.Proof.PendingLocalityRun
import CoreLean.WilsonLoop.Proof.RouteOperationParts

/-!
# The operation of a history pulls tests back — Supplement `prop:ensemble-operation`(ii)

The operation of Core `thm:r-operation` makes each term of `ϱ^h_{n+1}` from one fresh term. At each
fresh term this file pulls the tests at its children back to one test of the key and the
observables, the same for all fresh terms. The statement for the step is in
`Proof/RouteTransportStep.lean`.

## Main statements

* `TubeSetting.exists_routePullback_nextLoop_pending_of_hasROperationData`: the pullback along a
  history, if the operation drops no fresh term.
* `TubeSetting.exists_routePullback_nextLoop_pending`: the same for a connected group, where no
  fresh term is dropped.

## Implementation notes

The identity at one term is `MarkedDensity.finsum_integral_rCoreMeanCut`; here its hypotheses are
proved for the densities of a history. The second statement takes from
`hasROperationData_historyDensity` that no fresh term is dropped; this needs the conditions
`IsStageRoomNumbers` on the numbers of the run.

## References

Supplement `prop:ensemble-operation`(ii), [WL] `sec:old-regions`, `sec:assembly`,
`eq:carried-step`, Core `def:r-operation`, `lem:r-term` and `thm:r-operation`(i), (v).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The operations of a history -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The operation on one fresh term pulls tests back to key tests, if no fresh term is dropped**
([WL] `sec:assembly`, Supplement `prop:ensemble-operation`(ii); Core `lem:r-term`,
`thm:r-operation`(i), (v)).

This is `exists_routePullback_nextLoop_pending` for any compact group. That every fresh term has
integrals over the old fields (`hD`) is a hypothesis here (Core `thm:r-operation`(i)).
`hasROperationData_historyDensity` derives it for a connected group and numbers of the run with
`IsStageRoomNumbers`, and `hasROperationData_of_not_isActive` at the orders at which nothing is
treated. -/
theorem exists_routePullback_nextLoop_pending_of_hasROperationData (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hD : 𝔇.HasROperationData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n))
    (p : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark)) → Prop)
    (h : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark)) → MarkedDensity.RouteObs S.cubeSystem G (n + 1) ×
        PendingFamily G S.cubeSystem → ℂ)
    (hh : TermExpansion.IsKeyTest h) :
    ∃ g : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
        Density.HistoryMark)) → MarkedDensity.RouteObs S.cubeSystem G (n + 1) ×
          PendingFamily G S.cubeSystem → ℂ,
      TermExpansion.IsKeyTest g ∧
      ((∀ j ω a b, h j (ω, a) = h j (ω, b)) → ∀ j ω a b, g j (ω, a) = g j (ω, b)) ∧
      ∀ v, (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
          v → ∀ i,
        ∑ᶠ q : {q // S.nextFreshParent 𝔇 β x n hn q = i ∧
            p ((S.markedHistory 𝔇 β x (n + 1) hn).key q)},
            ∫ y, h ((S.markedHistory 𝔇 β x (n + 1) hn).key q.1)
                ((S.markedHistory 𝔇 β x (n + 1) hn).routeObsWith
                  (S.pendingReading 𝔇 β x (n + 1) hn) q.1 y) *
              S.nextLoop 𝔇 β x n hn v q.1 y
              ∂((S.markedHistory 𝔇 β x (n + 1) hn).density.term q.1).toExpansionTerm.weighted =
          ∫ y, g ((S.markedFresh 𝔇 β x n hn).key i)
              ((S.markedFresh 𝔇 β x n hn).routeObsWith (S.freshPending 𝔇 β x n hn) i y) *
              v i y ∂((S.markedFresh 𝔇 β x n hn).density.term i).toExpansionTerm.weighted := by
  have H : ∀ (ℓ : Label S.cubeSystem (n + 1)) (X : Finset (S.cubeSystem.pi (n + 1) ℓ.ord_le).Idx),
      ℓ.IsSmallOld (𝔇.op (n + 1)).toOperationParams X → ∀ R,
        ℓ.IsBoxMeasurable (𝔇.op (n + 1)) X
          (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) R 𝔇.s :=
    fun _ _ hX R ↦ hop.hasCoreNumbers.isBoxMeasurable (hnum n le_rfl).minimiserSetting hX _ R
  refine ⟨(𝔇.op (n + 1)).obsKernel 𝔇.hL
      (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) 𝔇.s 𝔇.c 𝔇.c.𝔱 p h,
    ROperationParams.isKeyTest_obsKernel H hh,
    fun hab ↦ ROperationParams.obsKernel_congr hab, fun v hv i ↦ ?_⟩
  have hpr : S.pendingReading 𝔇 β x (n + 1) hn =
      𝔇.nextPending (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
        (historyCoeff β x n) (fun q ↦ ((S.markedFresh 𝔇 β x n hn).density.term q).fluct)
        (S.pendingReading 𝔇 β x n hn.le) :=
    𝔇.pendingReading_succ_eq _ _ (fun _ _ ↦ rfl) n hn
  rw [hpr]
  exact MarkedDensity.finsum_integral_rCoreMeanCut (d := S.markedFresh 𝔇 β x n hn)
    (D := 𝔇.nextData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n)) (c := 𝔇.c) (𝔱 := 𝔇.c.𝔱) (A := S.freshPending 𝔇 β x n hn) i hD
    (hR.oldComponents_retainedMarks _ _ hn _).symm
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (S.isIntegratedOutSetting_fresh_historyDensity 𝔇 β x hR hop hx hn hnum)
    (𝔇.componentLocal_freshForm (S.componentLocal_historyForm 𝔇 β x n _) hn _ i)
    (𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n _) hn _ i)
    (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n _) _ i).separated
    (S.hasLatticeRecord_fresh_historyDensity 𝔇 β x n hn i)
    (𝔇.isIndexedRecord_fluct_fresh _ hn _
      (𝔇.isIndexedRecord_fluct_run _ _ (fun _ _ ↦ rfl) n hn.le) i) H
    (𝔇.isPositive_fresh (S.isPositive_historyDensity 𝔇 β x n hn.le) hn _ i)
    (𝔇.hasTrivialPending_fresh _ hn _ (S.hasTrivialPending_historyDensity 𝔇 β x n hn.le) i)
    (𝔇.backgroundHasData_fresh _ hn _ i)
    (𝔇.hasAveragedData_term_fresh (𝔇.hasAveragedData_run _ _ (Density.hasAveragedData_initial _ _)
      n hn.le) _ i)
    (S.measurable_freshPending 𝔇 β x n hn i)
    (Density.pendingLocal_stepOptPending _ (𝔇.stepData _ hn)
      (fun _ hσ i ↦ 𝔇.componentForm_eq_of_mem_stepData hσ i ▸
        S.pendingLocal_pendingReading 𝔇 β x n hn.le i) i)
    (hv.1 i) (hv.2.imp fun _ hB ↦ hB i) p hh

/-- **The operation on one fresh term pulls tests back to key tests** ([WL] `sec:assembly`,
Supplement `prop:ensemble-operation`(ii); Core `def:r-operation`, `lem:r-term` and
`thm:r-operation`(i), (v)).

Fix a predicate `p` on the keys and a test `h` at the order `n + 1`. For each fresh term `i`, sum
over its parts with key in `p`, one for each choice of the orientations and the classes, the
integrals of `h` against the loop which the operation carries. The sum is the integral of `v i`
against `g` at the key and the observables of `i`. The test `g` depends on neither `v` nor `i`. If
`h` does not read the pending family, neither does `g`.

The test `g` is `ROperationParams.obsKernel`. At a new relic region the operation records the live
data and the outer fields of the fresh term on the bonds meeting the region. Where the integrand of
the fresh term does not vanish, the observables determine these data
(`MarkedDensity.stateOfObs_routeObs`). At a relic region of the fresh term, or a region absorbed in
one, the new family has the entry of `freshPending`, unless the region lies in the first class,
where the entry is trivial (`Label.RChoice.pendingFamily_of_not_subset_firstRegion`,
`Label.RChoice.pendingFamily_of_subset_firstRegion`).

`RunData.next` drops a fresh term without `RunData.HasROperationData`, and then its sum is zero. If
it had the key of a term which is kept, there could be no common `g`. For a connected group no term
of a history is dropped (`hasROperationData_historyDensity`, under the conditions
`IsStageRoomNumbers` on the numbers of the run), hence the assumptions on `G` and `hroom`. The
statement with the hypothesis that no fresh term is dropped, in the place of the connectedness of
`G`, `hroom` and `hreg`, is `exists_routePullback_nextLoop_pending_of_hasROperationData`. -/
theorem exists_routePullback_nextLoop_pending [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (p : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark)) → Prop)
    (h : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark)) → MarkedDensity.RouteObs S.cubeSystem G (n + 1) ×
        PendingFamily G S.cubeSystem → ℂ)
    (hh : TermExpansion.IsKeyTest h) :
    ∃ g : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
        Density.HistoryMark)) → MarkedDensity.RouteObs S.cubeSystem G (n + 1) ×
          PendingFamily G S.cubeSystem → ℂ,
      TermExpansion.IsKeyTest g ∧
      ((∀ j ω a b, h j (ω, a) = h j (ω, b)) → ∀ j ω a b, g j (ω, a) = g j (ω, b)) ∧
      ∀ v, (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
          v → ∀ i,
        ∑ᶠ q : {q // S.nextFreshParent 𝔇 β x n hn q = i ∧
            p ((S.markedHistory 𝔇 β x (n + 1) hn).key q)},
            ∫ y, h ((S.markedHistory 𝔇 β x (n + 1) hn).key q.1)
                ((S.markedHistory 𝔇 β x (n + 1) hn).routeObsWith
                  (S.pendingReading 𝔇 β x (n + 1) hn) q.1 y) *
              S.nextLoop 𝔇 β x n hn v q.1 y
              ∂((S.markedHistory 𝔇 β x (n + 1) hn).density.term q.1).toExpansionTerm.weighted =
          ∫ y, g ((S.markedFresh 𝔇 β x n hn).key i)
              ((S.markedFresh 𝔇 β x n hn).routeObsWith (S.freshPending 𝔇 β x n hn) i y) *
              v i y ∂((S.markedFresh 𝔇 β x n hn).density.term i).toExpansionTerm.weighted :=
  S.exists_routePullback_nextLoop_pending_of_hasROperationData 𝔇 β x hR hop hx hn hnum
    (S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg hn) p h hh

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
