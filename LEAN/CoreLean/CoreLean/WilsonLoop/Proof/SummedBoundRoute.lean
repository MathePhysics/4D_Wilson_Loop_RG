module

public import CoreLean.WilsonLoop.Proof.SummedBoundShape
public import CoreLean.WilsonLoop.Proof.SummedEndpointContinuity

/-!
# Routes and families of summed loops with groups bound to relic regions

## Main definitions

* `ChainRunSetting.SameBoundLaw` and `ChainRunSetting.SameBoundFreshLaw` compare the laws of two
  loops against tests which read also the pending variables, on the terms of the run and on the
  fresh terms.
* `ChainRunSetting.IsBoundRoute` is a route of summed loops in which each collection preserves
  this law.
* `ChainRunSetting.IsSummedBoundFamily` adds the sums of the carried loop to the shape with
  bound groups.

## Main statements

* `IsBoundRoute.sameBoundLaw` compares a route with the carried ensemble, and
  `IsBoundRoute.isSummedLoop_boundObs` gives the sums tested on everything the forms read.
* `IsBoundRoute.isSummedBoundFamily` takes the family at one order.
* `IsSummedReadingFamily.isSummedBoundFamily` embeds the families without bound groups.
* `IsSummedBoundFamily.ae_flatNumerator_eq` and `IsSummedBoundFamily.conditionalWord_eq_value`
  evaluate the loop on flat terms, where no group is bound.

## Implementation notes

A bound group reads the pending variables of its regions, so the form determines the loop only
from the key and the observables `boundObs`. A law which does not test them would leave the
loop undetermined. Transport of the law uses `TubeSetting.exists_transports_fresh_pending` and
`TubeSetting.exists_transports_next_pending`. The second needs a connected group and the conditions
`IsStageRoomNumbers` on the numbers of the run (the field `isStageRoomNumbers`).

## References

[WL] `sec:old-regions`, `thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`,
`eq:flat-value-ratio`. Supplement `prop:ensemble-operation`(ii), `prop:operation-groups`(v).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) {c : DressedRunConstants Λ PC.A₁ PC.p₀}

/-! ### The law with the pending variables -/

/-- The loops `v` and `v'` on `ϱ^h_n` have the same law with the block field, the background, the
outer fields and the pending variables (Supplement `prop:ensemble-operation`(ii),
[WL] `sec:old-regions`). -/
abbrev SameBoundLaw (n : ℕ) (hn : n ≤ Z.k)
    (v v' : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ) : Prop :=
  (Z.marked n hn).SameRouteLawWith (Z.pendingReading n hn) v v'

/-- The same law on the fresh terms, before the operation of order `m + 1`. -/
abbrev SameBoundFreshLaw (m : ℕ) (hm : m < Z.k)
    (w w' : ∀ p, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).density.term p).Field →
      ℂ) : Prop :=
  (Z.setting.markedFresh Z.runData Z.run.β Z.run.x m hm).SameRouteLawWith (Z.freshPending m hm) w w'

/-- The step preserves equality of the laws with the pending variables ([WL] `sec:assembly`),
by the transport `TubeSetting.exists_transports_fresh_pending`. -/
theorem sameBoundFreshLaw_freshLoop {n : ℕ} (hn : n < Z.k)
    {v v' : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ}
    (hv : Z.IsBoundedLoop n hn.le v) (hv' : Z.IsBoundedLoop n hn.le v')
    (h : Z.SameBoundLaw n hn.le v v') :
    Z.SameBoundFreshLaw n hn (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)
      (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v') :=
  have ⟨_, t, _⟩ := Z.setting.exists_transports_fresh_pending Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory Z.hasRegularHistories hn
    (fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn))
  TermExpansion.SameKeyLaw.transport t t hv hv' h

/-- The operation preserves equality of the laws with the pending variables (Supplement
`prop:ensemble-operation`(ii)), by the transport
`TubeSetting.exists_transports_next_pending`. -/
theorem sameBoundLaw_nextLoop [ConnectedSpace G.carrier] {n : ℕ} (hn : n < Z.k)
    {w w' : ∀ i, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).density.term i).Field → ℂ}
    (hw : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w)
    (hw' : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w')
    (h : Z.SameBoundFreshLaw n hn w w') :
    Z.SameBoundLaw (n + 1) hn (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn w)
      (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn w') :=
  have ⟨_, t, _⟩ := Z.setting.exists_transports_next_pending Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isStageRoomNumbers Z.isHistory Z.hasRegularHistories hn
    (fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn))
  TermExpansion.SameKeyLaw.transport t t hw hw' h

/-- The loop in the collection clause of `IsSummedRoute`, obtained by [WL]
`prop:step-identity` followed by Supplement `prop:ensemble-operation`. -/
abbrev stepLoop (n : ℕ) (hn : n < Z.k)
    (v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ) :
    ∀ i, ((Z.marked (n + 1) hn).density.term i).Field → ℂ :=
  Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn
    (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)

variable {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)

/-- If a bounded loop has the law of the carried ensemble, with the pending variables, so does
its image at the next order ([WL] `eq:carried-step`, `cor:dressed-every-step`). -/
theorem sameBoundLaw_ensembleLoop_succ [ConnectedSpace G.carrier] {n : ℕ} (hn : n < Z.k)
    {v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ} (hv : Z.IsBoundedLoop n hn.le v)
    (h : Z.SameBoundLaw n hn.le (Z.ensembleLoop hq E n hn.le) v) :
    Z.SameBoundLaw (n + 1) hn (Z.ensembleLoop hq E (n + 1) hn) (Z.stepLoop n hn v) :=
  have hb := Z.isBoundedLoop_ensembleLoop hq E n hn.le
  Z.sameBoundLaw_nextLoop hn (Z.isBoundedLoop_freshLoop hn hb) (Z.isBoundedLoop_freshLoop hn hv)
    (Z.sameBoundFreshLaw_freshLoop hn hb hv h)

/-! ### Routes -/

/-- **A route of summed loops with the pending variables** ([WL] `sec:assembly`, Supplement
`prop:ensemble-operation`(ii)). As `IsSummedRoute`, but each collection preserves the joint law
also with the pending variables, which the insertions of bound groups read. -/
structure IsBoundRoute (v : ∀ n (hn : n ≤ Z.k), ∀ i, ((Z.marked n hn).density.term i).Field → ℂ) :
    Prop where
  /-- Each loop is bounded and measurable. -/
  isBoundedLoop : ∀ n hn, Z.IsBoundedLoop n hn (v n hn)
  /-- At order zero the given ensemble is used. -/
  start : v 0 (Nat.zero_le _) = Z.ensembleLoop hq E 0 (Nat.zero_le _)
  /-- Collection preserves the joint law including the pending variables. -/
  collect : ∀ n (hn : n < Z.k), Z.SameBoundLaw (n + 1) hn (Z.stepLoop n hn (v n hn.le))
    (v (n + 1) hn)

/-- The carried ensemble of [WL] `eq:carried-step` gives a route without any replacement. -/
theorem isBoundRoute_ensembleLoop : Z.IsBoundRoute hq E (Z.ensembleLoop hq E) where
  isBoundedLoop := Z.isBoundedLoop_ensembleLoop hq E
  start := rfl
  collect _ _ := TermExpansion.SameKeyLaw.refl

variable {Z hq E}
  {v : ∀ n (hn : n ≤ Z.k), ∀ i, ((Z.marked n hn).density.term i).Field → ℂ}

/-- Without the tests of the pending variables one has a route in the sense of `IsSummedRoute`
(Supplement `prop:ensemble-operation`(ii)). -/
theorem IsBoundRoute.isSummedRoute (h : Z.IsBoundRoute hq E v) : Z.IsSummedRoute hq E v where
  isBoundedLoop := h.isBoundedLoop
  start := h.start
  collect n hn := (h.collect n hn).sameRouteLaw

/-- Along a route each loop has the law of the carried ensemble with the pending variables
([WL] `cor:dressed-every-step`), using the two transports. -/
theorem IsBoundRoute.sameBoundLaw [ConnectedSpace G.carrier] (h : Z.IsBoundRoute hq E v) (n : ℕ)
    (hn : n ≤ Z.k) :
    Z.SameBoundLaw n hn (Z.ensembleLoop hq E n hn) (v n hn) := by
  induction n with
  | zero =>
    rw [← h.start]
    exact TermExpansion.SameKeyLaw.refl
  | succ j ih =>
    have hj : j < Z.k := hn
    exact (Z.sameBoundLaw_ensembleLoop_succ hq E hj (h.isBoundedLoop j hj.le) (ih hj.le)).trans
      (h.collect j hj)

/-- **The sums of the carried loop, tested on everything the forms read** (Supplement
`prop:ensemble-operation`(ii)): a bounded loop with its law has the same sums over each key
against the tests of `boundObs`. With `IsBoundReadingShape.eq_of_boundObs_eq` the loop is the
conditional mean of the carried loop on the supports. -/
theorem SameBoundLaw.isSummedLoop_boundObs {n : ℕ} {hn : n ≤ Z.k}
    {w w' : ∀ i, ((Z.marked n hn).density.term i).Field → ℂ} (hb : Z.IsBoundedLoop n hn w')
    (h : Z.SameBoundLaw n hn w w') :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.boundObs n hn) w w' := by
  have e := TermExpansion.SameKeyLaw.comp_obs
    (fun o : MarkedDensity.RouteObs Z.setting.cubeSystem G n ×
      PendingFamily G Z.setting.cubeSystem ↦ ((o.1.1, o.1.2.1), o.2))
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd) h
  have hobs : Z.boundObs n hn = fun i y ↦
      ((((Z.density n hn).term i).blockBackground y, ((Z.density n hn).term i).fluct y),
        Z.pendingReading n hn i y) :=
    funext fun i ↦ funext fun y ↦
      Prod.ext (Prod.ext rfl (congrFun (Z.outerReading_eq_fluct n hn i) y)) rfl
  rw [hobs]
  exact TermExpansion.isSummedLoop_iff_sameKeyLaw.2 ⟨hb.1, hb.2, e.symm⟩

/-- On a route the sums agree with those of the carried loop against the tests of `boundObs`
([WL] `cor:dressed-every-step`, Supplement `prop:ensemble-operation`(ii)). -/
theorem IsBoundRoute.isSummedLoop_boundObs [ConnectedSpace G.carrier] (h : Z.IsBoundRoute hq E v)
    (n : ℕ) (hn : n ≤ Z.k) :
    (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.boundObs n hn) (Z.ensembleLoop hq E n hn) (v n hn) :=
  (h.sameBoundLaw n hn).isSummedLoop_boundObs (h.isBoundedLoop n hn)

/-! ### Families at one order -/

section Family

variable (Z c hq E) (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ)
  (hn : n ≤ Z.k)

/-- A summed loop of [WL] `cor:dressed-every-step` at one order, with forms whose groups may be
bound to relic regions ([WL] `sec:old-regions`). The sums of Supplement
`prop:ensemble-operation`(ii) are tested here only on the retained key, the block field and the
background. For a route they hold also with the outer fields and the pending variables
(`IsBoundRoute.isSummedLoop_boundObs`). -/
structure IsSummedBoundFamily
    (F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem))
    (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ) : Prop
    extends Z.IsBoundReadingShape c hq E hG κ₀ n hn F W' where
  /-- The sums over each retained key, tested on the block field and background. -/
  isSummedLoop : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
    (Z.retainedKey n hn) (Z.blockBackground n hn) (Z.ensembleLoop hq E n hn) W'

end Family

variable {hG : G.LieInput} {κ₀ : ℂ} {n : ℕ} {hn : n ≤ Z.k}

/-- A family of [WL] `cor:dressed-every-step` without bound groups is one with bound groups, none
of which is bound. -/
theorem IsSummedReadingFamily.isSummedBoundFamily
    {F : ∀ i, FullDressedLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim)} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedReadingFamily c hq E hG κ₀ n hn F W') :
    Z.IsSummedBoundFamily c hq E hG κ₀ n hn (fun i ↦ (F i).toBound _) W' :=
  ⟨h.toIsReadingShape.isBoundReadingShape, h.isSummedLoop⟩

variable {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim) (PendingValue G Z.setting.cubeSystem)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- From a route of [WL] `cor:dressed-every-step`, take the loop at one order and project its
law to the observables used for summation. -/
theorem IsBoundRoute.isSummedBoundFamily [ConnectedSpace G.carrier] (h : Z.IsBoundRoute hq E v)
    (hF : Z.IsBoundReadingShape c hq E hG κ₀ n hn F (v n hn)) :
    Z.IsSummedBoundFamily c hq E hG κ₀ n hn F (v n hn) :=
  ⟨hF, TermExpansion.IsSummedLoop.coarsen
    (𝔈 := (Z.density n hn).toDensityExpansion.toTermExpansion) (k := Z.retainedKey n hn)
    (obs := Z.boundObs n hn) (k' := Z.retainedKey n hn) (o := fun o ↦ o.1.1) (fun _ _ h ↦ h)
    measurable_fst.fst (h.isSummedLoop_boundObs n hn)⟩

/-- Forget the locality of the forms, for the estimates of [WL] `lem:term-bound` and
`lem:old-component`. Groups may still be bound to relic regions. -/
theorem IsSummedBoundFamily.isSummedEndpointFamily
    (h : Z.IsSummedBoundFamily c hq E hG κ₀ n hn F W') :
    Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W' :=
  ⟨h.toIsSummedShape, h.isSummedLoop⟩

/-- The numerator of [WL] `eq:flat-value-ratio` factors at almost every block field. -/
theorem IsSummedBoundFamily.ae_flatNumerator_eq
    (h : Z.IsSummedBoundFamily c hq E hG κ₀ n hn F W') (i : (Z.density n hn).FlatIndex hn) :
    ∀ᵐ V ∂haarField G (Z.setting.cubeSystem.cellNum n),
      (Z.density n hn).flatNumerator hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn)
          (Z.ensembleLoop hq E n hn) V =
        (Z.density n hn).flatSum hn (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) V *
          W' i ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) :=
  ae_flatNumerator_eq_of_isSummedLoop h.isSummedLoop h.eq_on_flat i

/-- Evaluate a form with bound groups in [WL] `eq:flat-value-ratio`, `lem:flat-values`. The
family is assumed here (expected from Supplement `prop:ensemble-operation`(ii)), as is the
continuity of the density of the flat part, as in
`IsSummedEndpointFamily.conditionalWord_eq_summedLoop`. No group of the form is bound on a flat
term. -/
theorem IsSummedBoundFamily.conditionalWord_eq_value [ConnectedSpace G.carrier]
    (h : Z.IsSummedBoundFamily c hq E hG κ₀ n hn F W')
    (hc : Z.setting.HasContinuousFlatSum Z.runData Z.run.β Z.run.x n hn)
    (i : (Z.density n hn).FlatIndex hn)
    (hs : ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
      (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) ≠ 0) :
    Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn =
        (F i).toFullDressedLoopForm.value (fun j ↦ E.loops[j].2.toUnitaryRep)
          (Z.scales.spacing 0) hG κ₀ ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i 1) :=
  (h.isSummedEndpointFamily.conditionalWord_eq_summedLoop hc i).trans
    ((h.isEndpointFormOf_of_flat i).value_eq _ hs)

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
