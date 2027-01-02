module

public import CoreLean.WilsonLoop.Proof.SummedStep
import CoreLean.WilsonLoop.Proof.ChainRunTori

/-!
# The inductive step in terms of canonical loops

## Main definitions

* `ChainRunSetting.HasCanonicalLoop` and `ChainRunSetting.HasCanonicalFreshLoop`: at one order of a
  run there is a dressed loop with the law of the carried ensemble, on the terms of the run or on
  the fresh terms.
* `TubeSetting.CanonicalLoops`: at one run, the first at each order `n ≤ k` and the second at each
  order `n < k`.
* `TubeSetting.CanonicalLoopsFor`: the same for all the runs of `TubeSetting.ForallRunsBelow`.

## Main statements

* `TubeSetting.FreshStep.hasCanonicalFreshLoop` and
  `TubeSetting.OperationStep.hasCanonicalLoop_succ`: each step carries a canonical loop on.
* `TubeSetting.CanonicalLoops.freshStep` and `TubeSetting.CanonicalLoops.operationStep`: at one run,
  canonical loops give the two halves of the inductive step.
* `TubeSetting.canonicalLoops_of_freshStep_of_operationStep`: the converse at one run.
* `TubeSetting.fresh_and_operation_of_canonical`, `TubeSetting.canonical_of_fresh_of_operation` and
  `TubeSetting.canonicalLoopsFor_iff`: the same for all runs.
* `TubeSetting.CanonicalLoopsFor.summedBoundLoopFor`: canonical loops are summed families.
* `TubeSetting.exists_canonicalLoops`: **open**; the loops exist, with one choice of constants.
* `TubeSetting.exists_summedSteps`, `TubeSetting.exists_summedDressFor` and
  `TubeSetting.exists_summedLoopFor`: the two steps, the dressed routes and the summed families,
  from `TubeSetting.exists_canonicalLoops`. The families do not use the transports below.

## Implementation notes

The input of each step has the law of the carried ensemble, and the two transports carry equal
laws to equal laws. So the output may be the canonical loop of its order, whatever the input is.
A proof of the inductive step may therefore construct one family of loops and carry any stronger
induction hypothesis about it, for instance the comparison of two tori of
[WL] `def:dressed-loop`(vi), which the steps do not give for an arbitrary input.

The statements at one run do not mention the premise of `TubeSetting.ForallRunsAt`.

The laws are carried by `ChainRunSetting.sameBoundFreshLaw_freshLoop` and
`ChainRunSetting.sameBoundLaw_nextLoop`. The first uses
`TubeSetting.exists_routePullback_freshLoop_pending` and the second
`TubeSetting.exists_routePullback_nextLoop_pending`, both proved. Since no fresh term may be dropped
by the operation (`TubeSetting.hasROperationData_historyDensity`), the second needs the conditions
`IsStageRoomNumbers` on the numbers of the run, which the runs of `ChainRunSetting` have. Before
the section on existence nothing that is open is used.

## References

[WL] `def:dressed-loop`, `thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`,
`eq:regrouped`. Supplement `prop:ensemble-operation`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

/-! ### At one order of a run -/

namespace ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}
  (Z : PC.ChainRunSetting G P eMc O Hc) (c : DressedRunConstants Λ PC.A₁ PC.p₀)
  {q : ℕ} (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
  (hG : G.LieInput)

/-- **The ensemble is dressed at the order `n` of the run** ([WL] `def:dressed-loop`): there is a
bounded loop with the law of the carried ensemble, the numerator of the definition, and with
dressed forms whose normalisation is the product of the step factors up to `n`. The law includes
the pending variables, which the groups bound to relic regions read. The comparison of two tori
(clause (vi) of the definition) is not part of the forms. -/
def HasCanonicalLoop (n : ℕ) (hn : n ≤ Z.k) : Prop :=
  ∃ v F, Z.IsBoundedLoop n hn v ∧ Z.SameBoundLaw n hn (Z.ensembleLoop hq E n hn) v ∧
    Z.IsBoundReadingShape c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F v

/-- **The ensemble is dressed on the fresh terms of the step `n + 1`**, before the operation: there
is a bounded loop with the law of the carried ensemble and with the regrouped forms of [WL]
`eq:regrouped`, the input of Supplement `prop:ensemble-operation`. The normalisation is still that
of the order `n`. -/
def HasCanonicalFreshLoop (n : ℕ) (hn : n < Z.k) : Prop :=
  ∃ w F₁, (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w ∧
    Z.SameBoundFreshLaw n hn
      (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn (Z.ensembleLoop hq E n hn.le)) w ∧
    Z.IsBoundFreshShape c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F₁ w

/-- At order zero the observable itself is dressed ([WL], remark after `def:dressed-loop`). -/
theorem hasCanonicalLoop_zero [NeZero L] (h : 0 ≤ Z.k) : Z.HasCanonicalLoop c hq E rg hG 0 h :=
  ⟨_, _, Z.isBoundedLoop_ensembleLoop hq E 0 h, TermExpansion.SameKeyLaw.refl,
    Z.isBoundReadingShape_zero c hq E hG rg h⟩

end ChainRunSetting

namespace TubeSetting

variable {C : PreCouplingConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

/-- **The canonical loops of a run** ([WL] `cor:dressed-every-step`, `sec:assembly`): the carried
ensemble is dressed at each order `n ≤ k`, and on the fresh terms at each order `n < k`. The loops
of different orders are not related to each other. -/
def CanonicalLoops (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : RunProperty C P eMc O Hc :=
  fun Z _ hq E rg hG ↦
    (∀ (n : ℕ) (hn : n ≤ Z.k), Z.HasCanonicalLoop (c E.repConst) hq E rg hG n hn) ∧
      ∀ (n : ℕ) (hn : n < Z.k), Z.HasCanonicalFreshLoop (c E.repConst) hq E rg hG n hn

/-- Canonical loops for the runs of [WL] `cor:dressed-every-step` at small coupling, below some
bound on the stopping coupling (`ForallRunsBelow`). The data of the runs are those of a construction
on all the tori which the recovery of the step factors reads (`ChainRunSetting.HasDataOnTori`). That
a run with these data exists at positive orders is not proved here. -/
def CanonicalLoopsFor [NeZero L] (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (c : ℝ → DressedRunConstants Λ C.A₁ C.p₀) : Prop :=
  ForallRunsBelow C P eMc O Hc Λ J I (CanonicalLoops c)

/-! ### At one run -/

section Run

variable {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀} {γ : ℝ} {hγ : C.IsSmallCoupling γ}
  {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
  {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {rg : RGConstruction G L}
  {hG : G.LieInput}

/-- The ordinary step carries a canonical loop to one on the fresh terms ([WL]
`prop:step-identity`, `eq:regrouped`). -/
theorem FreshStep.hasCanonicalFreshLoop (h : FreshStep c Z q hq E rg hG) {n : ℕ} (hn : n < Z.k)
    (hv : Z.HasCanonicalLoop (c E.repConst) hq E rg hG n hn.le) :
    Z.HasCanonicalFreshLoop (c E.repConst) hq E rg hG n hn := by
  obtain ⟨v, F, hb, he, hF⟩ := hv
  obtain ⟨w, F₁, hw, hl, hF₁⟩ := h n hn v F hb he hF
  have hens := Z.isBoundedLoop_ensembleLoop hq E n hn.le
  exact ⟨w, F₁, hw, (Z.sameBoundFreshLaw_freshLoop hn hens hb he).trans hl, hF₁⟩

/-- The operation carries a canonical loop on the fresh terms to one of the next order
(Supplement `prop:ensemble-operation`(ii), [WL] `sec:assembly`). -/
theorem OperationStep.hasCanonicalLoop_succ [ConnectedSpace G.carrier]
    (h : OperationStep c Z q hq E rg hG) {n : ℕ} (hn : n < Z.k)
    (hw : Z.HasCanonicalFreshLoop (c E.repConst) hq E rg hG n hn) :
    Z.HasCanonicalLoop (c E.repConst) hq E rg hG (n + 1) hn := by
  obtain ⟨w, F₁, hw, hl, hF₁⟩ := hw
  obtain ⟨v, F, hb, hv, hF⟩ := h n hn w F₁ hw hl hF₁
  have hens := Z.isBoundedLoop_freshLoop hn (Z.isBoundedLoop_ensembleLoop hq E n hn.le)
  exact ⟨v, F, hb, (Z.sameBoundLaw_nextLoop hn hens hw hl).trans hv, hF⟩

/-- Canonical loops give the ordinary step of [WL] `prop:step-identity` and `eq:regrouped`. The
step carries the law of the input to that of the carried ensemble on the fresh terms, so the
canonical loop there is an output. -/
theorem CanonicalLoops.freshStep (h : CanonicalLoops c Z q hq E rg hG) :
    FreshStep c Z q hq E rg hG := by
  intro n hn v F hb he _
  obtain ⟨w, F₁, hw, hl, hF₁⟩ := h.2 n hn
  have hens := Z.isBoundedLoop_ensembleLoop hq E n hn.le
  exact ⟨w, F₁, hw, (Z.sameBoundFreshLaw_freshLoop hn hb hens he.symm).trans hl, hF₁⟩

/-- Canonical loops give the operation of Supplement `prop:ensemble-operation`(ii), followed by
[WL] `sec:assembly`. The operation carries the law of the input to that of the carried ensemble of
order `n + 1`, so the canonical loop of this order is an output. -/
theorem CanonicalLoops.operationStep [ConnectedSpace G.carrier]
    (h : CanonicalLoops c Z q hq E rg hG) : OperationStep c Z q hq E rg hG := by
  intro n hn w F₁ hw hl _
  obtain ⟨v, F, hb, he, hF⟩ := h.1 (n + 1) hn
  have hens := Z.isBoundedLoop_freshLoop hn (Z.isBoundedLoop_ensembleLoop hq E n hn.le)
  exact ⟨v, F, hb, (Z.sameBoundLaw_nextLoop hn hw hens hl.symm).trans he, hF⟩

/-- The induction of [WL] `cor:dressed-every-step` at one run: the two steps give canonical loops,
starting from the observable at order zero. -/
theorem canonicalLoops_of_freshStep_of_operationStep [NeZero L]
    [ConnectedSpace G.carrier] (h₁ : FreshStep c Z q hq E rg hG)
    (h₂ : OperationStep c Z q hq E rg hG) :
    CanonicalLoops c Z q hq E rg hG := by
  have main (n : ℕ) (hn : n ≤ Z.k) : Z.HasCanonicalLoop (c E.repConst) hq E rg hG n hn := by
    induction n with
    | zero => exact Z.hasCanonicalLoop_zero _ hq E rg hG hn
    | succ n ih =>
      exact h₂.hasCanonicalLoop_succ hn (h₁.hasCanonicalFreshLoop hn (ih (Nat.le_of_succ_le hn)))
  exact ⟨main, fun n hn ↦ h₁.hasCanonicalFreshLoop hn (main n hn.le)⟩

end Run

/-! ### For all runs -/

section ForallRuns

variable [NeZero L] {J : DensityConstructionConstants → Prop} {I : FixedNumbers G L → Prop}
  {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}

/-- **The two halves of [WL] `thm:inductive-step` follow from canonical loops**, with the same
constants and the same bound on the stopping coupling. -/
theorem fresh_and_operation_of_canonical [ConnectedSpace G.carrier]
    (h : CanonicalLoopsFor C P eMc O Hc Λ J I c) :
    FreshStepFor C P eMc O Hc Λ J I c ∧ OperationStepFor C P eMc O Hc Λ J I c :=
  ⟨h.mono fun _ _ _ _ _ _ h ↦ h.freshStep, h.mono fun _ _ _ _ _ _ h ↦ h.operationStep⟩

/-- **The converse**: the two halves of [WL] `thm:inductive-step` give canonical loops below the
smaller of their stopping bounds ([WL] `cor:dressed-every-step`). -/
theorem canonical_of_fresh_of_operation [ConnectedSpace G.carrier]
    (h₁ : FreshStepFor C P eMc O Hc Λ J I c) (h₂ : OperationStepFor C P eMc O Hc Λ J I c) :
    CanonicalLoopsFor C P eMc O Hc Λ J I c :=
  (ForallRunsBelow.and h₁ h₂).mono fun _ _ _ _ _ _ h ↦
    canonicalLoops_of_freshStep_of_operationStep h.1 h.2

/-- Canonical loops are equivalent to the two halves of [WL] `thm:inductive-step`, with the same
constants. -/
theorem canonicalLoopsFor_iff [ConnectedSpace G.carrier] :
    CanonicalLoopsFor C P eMc O Hc Λ J I c ↔
      FreshStepFor C P eMc O Hc Λ J I c ∧ OperationStepFor C P eMc O Hc Λ J I c :=
  ⟨fresh_and_operation_of_canonical, fun h ↦ canonical_of_fresh_of_operation h.1 h.2⟩

/-- **Canonical loops at the level of bound families** ([WL] `cor:dressed-every-step`): the
canonical loops on the terms of the run are summed families with bound groups, with the same
constants and a stopping bound for which they exist. The transports of laws are not used. -/
theorem CanonicalLoopsFor.summedBoundLoopFor (hc : MonotoneOn c (Set.Ici 0))
    (h : CanonicalLoopsFor C P eMc O Hc Λ J I c) : SummedBoundLoopFor C P eMc O Hc Λ J I := by
  obtain ⟨s, h⟩ := h
  refine ⟨c, hc, s, (h s le_rfl).mono fun Z q hq E rg hG hZ n hn ↦ ?_⟩
  obtain ⟨v, F, hb, hl, hF⟩ := hZ.1 n hn
  have key : (Z.density n hn).toDensityExpansion.toTermExpansion.IsSummedLoop
      (Z.retainedKey n hn) (Z.boundObs n hn) (Z.ensembleLoop hq E n hn) v :=
    ChainRunSetting.SameBoundLaw.isSummedLoop_boundObs hb hl
  exact ⟨F, v, hF, TermExpansion.IsSummedLoop.coarsen
    (𝔈 := (Z.density n hn).toDensityExpansion.toTermExpansion) (k := Z.retainedKey n hn)
    (obs := Z.boundObs n hn) (k' := Z.retainedKey n hn) (o := fun o ↦ o.1.1) (fun _ _ h ↦ h)
    measurable_fst.fst key⟩

end ForallRuns

/-! ### Existence -/

section Existence

variable [NeZero L] [ConnectedSpace G.carrier] (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L)
include hΛ hL

/-- **Tentative: the canonical loops exist**, with one monotone choice of constants (expected from
[WL] `thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly` and Supplement
`prop:operation-groups`). On every run there is at each order a loop with the law of the carried
ensemble and with dressed forms, on the terms of the run and, before the operation, on the fresh
terms. By the transports of laws, which are proved, this is equivalent to the two halves of the
inductive step (`canonicalLoopsFor_iff`); a proof may carry any stronger induction hypothesis, for
instance the comparison of two tori of `def:dressed-loop`(vi).

Groups of the forms may be bound to relic regions. Their insertions read the pending variables
of the regions and obey the gauge law only for transformations fixing the anchors, as in
Supplement `prop:operation-groups`(v). The laws of the loops include the pending variables.
At a component `X` of the second class the recorded family determines the field `B'`, the
coordinates `B_j` and the outer variables `A'_j`, `h ≤ j ≤ n`, of `X` itself
(`RunData.nextPending_congr`). An insertion of the source may also read the pending variables of a
relic region absorbed by `X` ([WL] `sec:old-regions`, Core `thm:r-operation`(v)). The family keeps
the entry at such a region (`RunData.nextPending_of_isAbsorbedIn`), and the insertion and the domain
of a group bound to `X` may read it (`BoundLoopForm.IsBoundDressed`).

The normalisation is the product of the step factors recovered from the run (`eq:recover-step`).
These are read off the words on the covers and the dilations of the torus. The premise
`ChainRunSetting.HasDataOnTori K p` gives there the clauses of a construction, and two runs with
equal data on these tori recover the same step factors
(`ChainRunSetting.recoveredStepFactor_congr`): the recovery reads no data outside these tori. The
clauses (`ChainRunSetting.HasDataOn`) fix `K_m`, `a_⋆`, `s`, `M₀`, the widths, the numbers of
`thm:minimiser`, `M_c`, the numbers `O` and the constants of the densities, and ask the conditions
of the Core on the numbers of each step (`RunData.IsStepNumbers`), which they do not fix.
They do not fix the radii (`TubeSetting.HasFixedRadii`), the range `r_m` of the mean, the transport
rule of the constants, the integrals over the old fields, the coefficients, nor one Core run for all
tori.

The statement has content only for chain runs with a step (`0 < k`). Their densities, in the
premise, are on each torus those of a run of Core `thm:inductive` with the constants `K` and the
numbers `p.core`. The constants `c` are chosen after `K` and `p` and may depend on them
([WL] `app:constants`). The step of the chain run itself keeps the action of the old term; it is
compared with the Core run only by the laws of the key, the retained state and the pending family
(`TubeSetting.IsHistoryCoreRun.hasPendingLaws`, assumed in the premise). These contain the outer
fields and the recorded pending variables, which the forms read, so a loop which is a function of
them can be moved to the Core run (`TubeSetting.HasPendingLaws.exists_sameKeyLaw`).

The proof also needs a polymer expansion for the sum over each key. The premise supplies the
density data of the Core run term by term, and the terms of the Core run differ from those of the
chain run at the operation. -/
theorem exists_canonicalLoops :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀,
        MonotoneOn c (Set.Ici 0) ∧ CanonicalLoopsFor C P e O H Λ (· = K) (· = p) c := by
  -- Apply the order-by-order bound once the flat part supplies the common shift.
  have _ := @ChainRunSetting.IsBoundFreshShape.norm_constant_add_le
  -- The step factors of the normalisation depend only on the data in the premise.
  have _ := @ChainRunSetting.recoveredStepFactor_congr
  -- Move the loops to the Core run of the premise, by its laws with the pending family.
  have _ := @TubeSetting.HasPendingLaws.exists_sameKeyLaw
  sorry

/-- **The two halves of the inductive step with one monotone choice of constants** ([WL]
`thm:inductive-step`, `sec:assembly`, Supplement `prop:operation-groups`), from the canonical loops
(`exists_canonicalLoops`) by `fresh_and_operation_of_canonical`. -/
theorem exists_summedSteps :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀,
        MonotoneOn c (Set.Ici 0) ∧ FreshStepFor C P e O H Λ (· = K) (· = p) c ∧
          OperationStepFor C P e O H Λ (· = K) (· = p) c :=
  (exists_canonicalLoops Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ ⟨h₀, c, hc, h⟩ ↦
    ⟨h₀, c, hc, fresh_and_operation_of_canonical h⟩

/-- The dressed route of [WL] `cor:dressed-every-step` for all fixed numbers
beyond the threshold, from `exists_summedSteps`, hence conditional on the open
`exists_canonicalLoops`. -/
theorem exists_summedBoundDressFor :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧
        SummedBoundDressFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedSteps Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ ⟨h₀, _, hc, h₁, h₂⟩ ↦
    ⟨h₀, summedBoundDressFor_of_summedStepFor hc (summedStepFor_of_fresh_of_operation h₁ h₂)⟩

@[deprecated (since := "2027-01-02")]
alias exists_summedReadingDressFor := exists_summedBoundDressFor

/-- **Dressed routes of summed loops along the runs** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, `sec:assembly`, Supplement `prop:ensemble-operation`(ii)), conditional
on the open `exists_canonicalLoops` (through `exists_summedSteps`).

The summed loop at each step has the law of (V, U, A′, pending) of the loop carried from the
previous step, for each label and each set of marks (`ChainRunSetting.IsSummedRoute.collect`,
`MarkedDensity.SameRouteLaw`). Supplement `prop:ensemble-operation` reads the outer fields and the
pending variables, so equality of the laws of (V, U) is not enough. This statement gives endpoint
families by `summedLoopFor_of_summedDressFor`. For the locality and
measurability clauses of the forms use `exists_summedBoundDressFor` directly. -/
theorem exists_summedDressFor :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ SummedDressFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedBoundDressFor Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ h ↦
    ⟨h.1, summedDressFor_of_summedBoundDressFor h.2⟩

/-- **The summed loops of the construction are dressed at every step** ([WL] `thm:inductive-step`,
`cor:dressed-every-step`, Supplement `S-prop:ensemble-operation`), for all constants of the
construction beyond a threshold and the runs with its densities and with given numbers `K_m`, large,
and `a_⋆`, `s`, `M₀ > 0` (Core `def:step-regions`(vi), `eq:a-star`, `sec:constants`). The threshold
may depend on `K_m`, and the constants of the class on all the fixed numbers, including those
of Core `thm:inductive` (`ForallFixedNumbersBeyond`). At the step `0` it is
`ChainRunSetting.isSummedReadingFamily_zero`.

It rests on the open `exists_canonicalLoops` alone: the canonical loop of each order is a summed
family (`CanonicalLoopsFor.summedBoundLoopFor`), and neither a route nor a transport of laws is
needed. -/
theorem exists_summedLoopFor :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧
        SummedBoundLoopFor C P e O H Λ (· = K) (· = p) :=
  (exists_canonicalLoops Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ ⟨h₀, _, hc, h⟩ ↦
    ⟨h₀, h.summedBoundLoopFor hc⟩

/-- The endpoint conclusion of [WL] `cor:dressed-every-step`, without the locality of the forms,
under the same restrictions as `exists_summedLoopFor`. -/
theorem exists_summedEndpointLoopFor :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ SummedLoopFor C P e O H Λ (· = K) (· = p) :=
  (exists_summedLoopFor Λ hΛ hL).mono fun _ _ _ _ _ _ _ _ _ h ↦ ⟨h.1, h.2.summedLoopFor⟩

end Existence

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
