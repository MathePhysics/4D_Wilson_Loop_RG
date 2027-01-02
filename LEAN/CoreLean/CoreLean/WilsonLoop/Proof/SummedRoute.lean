module

public import CoreLean.WilsonLoop.Proof.JointLawTransport
public import CoreLean.WilsonLoop.Proof.StepOuterVariable
public import CoreLean.WilsonLoop.Proof.RouteTransportOperation
public import CoreLean.WilsonLoop.Proof.RouteTransportStep
public import CoreLean.WilsonLoop.Proof.SummedEndpointFamily

/-!
# The route of summed loops along a run

## Main definitions

* `ChainRunSetting.IsSummedRoute` allows the loop after each operation to be replaced by
  another loop with the same joint law. The intended replacement is the quotient `Ξ^𝒞 / Ξ`
  of Supplement `prop:ensemble-operation`(ii).
* `TubeSetting.SummedDressFor` asks for a route with forms of the shape
  `ChainRunSetting.IsSummedShape` at every step.

## Main statements

* `ChainRunSetting.IsSummedRoute.sameJointLaw` compares a route with the carried ensemble.
* `TubeSetting.summedLoopFor_of_summedDressFor` gives the summed families along the run.

## Implementation notes

The induction uses transport of tests along the run of the history, which records `A′` before the
collar tests (`RunData.fresh`, `RunData.next`). Transport through each of the two maps
(`TubeSetting.freshLoop`, `TubeSetting.nextLoop`) is reduced to a statement at one term:
`TubeSetting.exists_routePullback_freshLoop_pending`, proved in `RouteTransportStep`, and
`TubeSetting.exists_routePullback_nextLoop_pending`, proved in `RouteTransportOperation`. The tests
read also the pending variables of the relic regions and of the regions absorbed in them, and the
transport without them follows. For the operation the group is connected and the numbers of the
run have room for the stages (`IsStageRoomNumbers`), so that no term is dropped
(`hasROperationData_historyDensity`). The existence of dressed routes with uniform constants is
reduced to canonical loops in `CanonicalLoops` (`TubeSetting.exists_summedDressFor`).

## References

[WL] `thm:inductive-step`, `cor:dressed-every-step`, `sec:assembly`, Supplement
`prop:ensemble-operation`, Core `thm:step-density` and `thm:r-operation`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace TubeSetting

variable {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- The composite is the factor carried through one step ([WL] `eq:carried-step`). -/
theorem nextLoop_freshLoop (n : ℕ) (hn : n < S.k)
    (W : ∀ i, ((S.markedHistory 𝔇 β x n hn.le).density.term i).Field → ℂ) :
    S.nextLoop 𝔇 β x n hn (S.freshLoop 𝔇 β x n hn W) =
      𝔇.nextFactor (S.historyForm 𝔇 β x n hn.le) W hn (S.historyMarks 𝔇 β x n hn.le)
        (historyCoeff β x n) := rfl

/-- The loop carried to order `n + 1` is the image of that at `n` ([WL] `eq:carried-step`). -/
theorem carriedLoop_succ_eq_nextLoop_freshLoop
    (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)
    (n : ℕ) (hn : n < S.k) :
    S.carriedLoop 𝔇 β x W hW (n + 1) hn =
      S.nextLoop 𝔇 β x n hn (S.freshLoop 𝔇 β x n hn (S.carriedLoop 𝔇 β x W hW n hn.le)) := rfl

@[deprecated (since := "2027-01-01")]
alias carriedLoop_succ' := carriedLoop_succ_eq_nextLoop_freshLoop

/-- **Transport through the step of the run, with the pending variables** ([WL]
`sec:assembly`, Supplement `prop:ensemble-operation`(ii); Core `thm:step-density`, `lem:step-term`
and `lem:step-gluing`), from `exists_routePullback_freshLoop_pending` at each old term.

The tests read the block field, the background, the outer field, the pending value stored in the
state and the pending family of the relic regions and of the regions absorbed in them
(`pendingReading`, `freshPending`), which the insertions of bound groups read ([WL]
`sec:old-regions`). The step keeps the relic regions and
carries both pending values at its base point.
The second part says that the pullback of a test reads the pending family only if the test does. -/
theorem exists_transports_fresh_pending (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ K, (S.markedHistory 𝔇 β x n hn.le).density.toDensityExpansion.toTermExpansion.Transports
        (S.markedHistory 𝔇 β x n hn.le).key
        ((S.markedHistory 𝔇 β x n hn.le).routeObsWith (S.pendingReading 𝔇 β x n hn.le))
        (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion
        (S.markedFresh 𝔇 β x n hn).key
        ((S.markedFresh 𝔇 β x n hn).routeObsWith (S.freshPending 𝔇 β x n hn))
        (S.freshLoop 𝔇 β x n hn) K ∧
      ∀ (p : _ → Prop) (h : _ → MarkedDensity.RouteObs S.cubeSystem G (n + 1) → ℂ),
        TermExpansion.IsKeyTest h → ∃ g, TermExpansion.IsKeyTest g ∧
          K p (fun j ω ↦ h j ω.1) = fun j ω ↦ g j ω.1 :=
  have : Nonempty (PendingFamily G S.cubeSystem) := ⟨fun _ ↦ .trivial⟩
  TermExpansion.Transports.of_parent_prod (S.freshParent 𝔇 β x n hn)
    (fun _ ↦ isBoundedLoop_freshLoop hR hop hx hn hnum)
    (S.exists_routePullback_freshLoop_pending 𝔇 β x hR hop hx hreg hn hnum)

/-- **Transport through the step of the run** ([WL] `sec:assembly`, Supplement
`prop:ensemble-operation`(ii)), from the same with the pending variables of the relic regions
(`exists_transports_fresh_pending`).

The test includes the new outer field as well as the block field, background and pending
value. The step carries the old pending value at the base point (`CoreTerm.pending_stepTerm`). -/
theorem exists_transports_fresh (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ K, (S.markedHistory 𝔇 β x n hn.le).Transports (S.markedFresh 𝔇 β x n hn)
      (S.freshLoop 𝔇 β x n hn) K :=
  have ⟨_, t, h⟩ := S.exists_transports_fresh_pending 𝔇 β x hR hop hx hreg hn hnum
  t.exists_comp_obs Prod.fst measurable_fst h

/-- **Transport through the operation of the run, with the pending variables** ([WL]
`sec:assembly`, Supplement `prop:ensemble-operation`(ii); Core `lem:r-term`, `thm:r-operation`),
from `exists_routePullback_nextLoop_pending` at each fresh term. The group is connected, as in [WL]:
the proof that no fresh term is dropped (`hasROperationData_historyDensity`) uses it, with the
conditions `IsStageRoomNumbers` on the numbers of the run.

The tests read the block field, the background, the outer field, the pending value stored in the
state and the pending family of the relic regions and of the regions absorbed in them
(`pendingReading`, `freshPending`), which the insertions of bound groups read ([WL]
`sec:old-regions`). At a new relic region the operation
records the live data and the outer fields of the fresh term on the bonds meeting the region. On a
bond where the label has no data it records nothing.
The second part says that the pullback of a test reads the pending family only if the test does. -/
theorem exists_transports_next_pending [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ K, (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion.Transports
        (S.markedFresh 𝔇 β x n hn).key
        ((S.markedFresh 𝔇 β x n hn).routeObsWith (S.freshPending 𝔇 β x n hn))
        (S.markedHistory 𝔇 β x (n + 1) hn).density.toDensityExpansion.toTermExpansion
        (S.markedHistory 𝔇 β x (n + 1) hn).key
        ((S.markedHistory 𝔇 β x (n + 1) hn).routeObsWith (S.pendingReading 𝔇 β x (n + 1) hn))
        (S.nextLoop 𝔇 β x n hn) K ∧
      ∀ (p : _ → Prop) (h : _ → MarkedDensity.RouteObs S.cubeSystem G (n + 1) → ℂ),
        TermExpansion.IsKeyTest h → ∃ g, TermExpansion.IsKeyTest g ∧
          K p (fun j ω ↦ h j ω.1) = fun j ω ↦ g j ω.1 :=
  have : Nonempty (PendingFamily G S.cubeSystem) := ⟨fun _ ↦ .trivial⟩
  TermExpansion.Transports.of_parent_prod (S.nextFreshParent 𝔇 β x n hn)
    (fun _ ↦ isBoundedLoop_nextLoop hn)
    (S.exists_routePullback_nextLoop_pending 𝔇 β x hR hop hroom hx hreg hn hnum)

/-- **Transport through the operation of the run** (Supplement `prop:ensemble-operation`(ii)),
from the same with the pending variables of the relic regions (`exists_transports_next_pending`).
The group is connected, as there.

The collar tests of Core `def:preparatory-tests`(iv) read the actual outer variable.
The input and output tests include it and the pending value. The current operation
copies the latter at the base point (`pending_rCoreTerm`), so it is still trivial on a
history from `Density.initial`. This does not add the second-class fields of `rNewTerm`. -/
theorem exists_transports_next [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ K, (S.markedFresh 𝔇 β x n hn).Transports (S.markedHistory 𝔇 β x (n + 1) hn)
      (S.nextLoop 𝔇 β x n hn) K :=
  have ⟨_, t, h⟩ := S.exists_transports_next_pending 𝔇 β x hR hop hroom hx hreg hn hnum
  t.exists_comp_obs Prod.fst measurable_fst h

end TubeSetting

namespace ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} (Z : PC.ChainRunSetting G P eMc O Hc)
  {Λ : ℝ} (c : DressedRunConstants Λ PC.A₁ PC.p₀) {q : ℕ}
  (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)

/-- The density of a chain run with retained marks for Supplement `prop:ensemble-operation`. -/
abbrev marked (n : ℕ) (hn : n ≤ Z.k) :=
  Z.setting.markedHistory Z.runData Z.run.β Z.run.x n hn

/-- **A route of summed loops** (the induction of [WL] `sec:assembly`, Supplement
`prop:ensemble-operation`(ii)). The bounded Borel loops `v n` on `ϱ^h_n` start at the carried loop.
The image of `v n` under the step and the operation has the law of `v (n + 1)`. -/
structure IsSummedRoute (v : ∀ n (hn : n ≤ Z.k), ∀ i, ((Z.marked n hn).density.term i).Field → ℂ) :
    Prop where
  /-- Each loop is bounded and measurable. -/
  isBoundedLoop : ∀ n hn, (Z.marked n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
    (v n hn)
  /-- At order zero the given ensemble is used. -/
  start : v 0 (Nat.zero_le _) = Z.ensembleLoop hq E 0 (Nat.zero_le _)
  /-- Collection preserves the joint law including fluctuations and pending variables. -/
  collect : ∀ n (hn : n < Z.k), (Z.marked (n + 1) hn).SameRouteLaw
    (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn
      (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn (v n hn.le)))
    (Z.marked (n + 1) hn) (v (n + 1) hn)

/-- The carried loop of [WL] `eq:carried-step` is measurable and bounded by one. -/
theorem isBoundedLoop_ensembleLoop (n : ℕ) (hn : n ≤ Z.k) :
    (Z.marked n hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
      (Z.ensembleLoop hq E n hn) :=
  ⟨Z.setting.measurable_carriedLoop _ _ _ _ _ n hn, 1, Z.norm_ensembleLoop_le_one hq E n hn⟩

/-- The carried ensemble of [WL] `eq:carried-step` gives a route without any replacement. -/
theorem isSummedRoute_ensembleLoop : Z.IsSummedRoute hq E (Z.ensembleLoop hq E) where
  isBoundedLoop := Z.isBoundedLoop_ensembleLoop hq E
  start := rfl
  collect _ _ := TermExpansion.SameKeyLaw.refl

/-- The step maps bounded loops to bounded loops on the fresh terms (Core `thm:step-density`,
`TubeSetting.isBoundedLoop_freshLoop`). -/
theorem isBoundedLoop_freshLoop {n : ℕ} (hn : n < Z.k)
    {v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ}
    (hv : (Z.marked n hn.le).density.toDensityExpansion.toTermExpansion.IsBoundedLoop v) :
    (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
        (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v) :=
  TubeSetting.isBoundedLoop_freshLoop Z.isRunData Z.isOperationNumbers Z.isHistory hn
    (fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn)) hv

/-- The step preserves equality of the laws of two bounded loops ([WL] `sec:assembly`),
by the transport `TubeSetting.exists_transports_fresh`. -/
theorem sameRouteLaw_freshLoop {n : ℕ} (hn : n < Z.k)
    {v v' : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ}
    (hv : (Z.marked n hn.le).density.toDensityExpansion.toTermExpansion.IsBoundedLoop v)
    (hv' : (Z.marked n hn.le).density.toDensityExpansion.toTermExpansion.IsBoundedLoop v')
    (h : (Z.marked n hn.le).SameRouteLaw v (Z.marked n hn.le) v') :
    (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).SameRouteLaw
      (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn)
      (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v') :=
  have ⟨_, t⟩ := Z.setting.exists_transports_fresh Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isHistory Z.hasRegularHistories hn
    (fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn))
  TermExpansion.SameKeyLaw.transport t t hv hv' h

/-- The operation preserves equality of the laws of two bounded loops (Supplement
`prop:ensemble-operation`(ii)), by the transport `TubeSetting.exists_transports_next`. -/
theorem sameRouteLaw_nextLoop [ConnectedSpace G.carrier] {n : ℕ} (hn : n < Z.k)
    {w w' : ∀ i, ((Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).density.term i).Field → ℂ}
    (hw : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w)
    (hw' : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n
      hn).density.toDensityExpansion.toTermExpansion.IsBoundedLoop w')
    (h : (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn).SameRouteLaw w
      (Z.setting.markedFresh Z.runData Z.run.β Z.run.x n hn) w') :
    (Z.marked (n + 1) hn).SameRouteLaw (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn w)
      (Z.marked (n + 1) hn) (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn w') :=
  have ⟨_, t⟩ := Z.setting.exists_transports_next Z.runData Z.run.β Z.run.x Z.isRunData
    Z.isOperationNumbers Z.isStageRoomNumbers Z.isHistory Z.hasRegularHistories hn
    (fun i hi ↦ Z.isStepNumbers i (hi.trans_lt hn))
  TermExpansion.SameKeyLaw.transport t t hw hw' h

/-- If a bounded loop has the law of the carried ensemble, so does its image under the step
and the operation at the next order ([WL] `eq:carried-step`, `cor:dressed-every-step`). -/
theorem sameRouteLaw_ensembleLoop_succ [ConnectedSpace G.carrier] {n : ℕ} (hn : n < Z.k)
    {v : ∀ i, ((Z.marked n hn.le).density.term i).Field → ℂ}
    (hv : (Z.marked n hn.le).density.toDensityExpansion.toTermExpansion.IsBoundedLoop v)
    (h : (Z.marked n hn.le).SameRouteLaw (Z.ensembleLoop hq E n hn.le) (Z.marked n hn.le) v) :
    (Z.marked (n + 1) hn).SameRouteLaw (Z.ensembleLoop hq E (n + 1) hn) (Z.marked (n + 1) hn)
      (Z.setting.nextLoop Z.runData Z.run.β Z.run.x n hn
        (Z.setting.freshLoop Z.runData Z.run.β Z.run.x n hn v)) :=
  have hb := Z.isBoundedLoop_ensembleLoop hq E n hn.le
  Z.sameRouteLaw_nextLoop hn (Z.isBoundedLoop_freshLoop hn hb) (Z.isBoundedLoop_freshLoop hn hv)
    (Z.sameRouteLaw_freshLoop hn hb hv h)

/-- Along a route each loop has the joint law of the carried ensemble. This is the induction
of [WL] `cor:dressed-every-step` for the laws, using the two transports. -/
theorem IsSummedRoute.sameRouteLaw [ConnectedSpace G.carrier]
    {v : ∀ n (hn : n ≤ Z.k), ∀ i, ((Z.marked n hn).density.term i).Field → ℂ}
    (h : Z.IsSummedRoute hq E v) (n : ℕ) (hn : n ≤ Z.k) :
    (Z.marked n hn).SameRouteLaw (Z.ensembleLoop hq E n hn) (Z.marked n hn) (v n hn) := by
  induction n with
  | zero =>
    rw [← h.start]
    exact TermExpansion.SameKeyLaw.refl
  | succ j ih =>
    have hj : j < Z.k := hn
    exact (Z.sameRouteLaw_ensembleLoop_succ hq E hj (h.isBoundedLoop j hj.le) (ih hj.le)).trans
      (h.collect j hj)

/-- Forgetting the recorded fields and pending data gives the law for the endpoint
families of [WL] `cor:dressed-every-step`. -/
theorem IsSummedRoute.sameJointLaw [ConnectedSpace G.carrier]
    {v : ∀ n (hn : n ≤ Z.k), ∀ i, ((Z.marked n hn).density.term i).Field → ℂ}
    (h : Z.IsSummedRoute hq E v) (n : ℕ) (hn : n ≤ Z.k) :
    (Z.marked n hn).SameJointLaw (Z.ensembleLoop hq E n hn) (Z.marked n hn) (v n hn) :=
  TermExpansion.SameKeyLaw.comp_obs Prod.fst measurable_fst
    (IsSummedRoute.sameRouteLaw Z hq E h n hn)

variable (hG : G.LieInput) (κ₀ : ℂ) (n : ℕ) (hn : n ≤ Z.k)

variable {Z c hq E hG κ₀ n hn}

/-- A bounded Borel loop with the law of the carried ensemble and the shape of
[WL] `def:dressed-loop` gives a summed endpoint family. -/
theorem isSummedEndpointFamily_of_sameKeyLaw
    {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
      (d := fun j ↦ E.loops[j].2.dim) (PendingValue G Z.setting.cubeSystem)}
    {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (hm : ∀ i, Measurable (W' i)) (hb : ∃ B, ∀ i y, ‖W' i y‖ ≤ B)
    (e : (Z.density n hn).toDensityExpansion.toTermExpansion.SameKeyLaw
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground) W'
      (Z.density n hn).toDensityExpansion.toTermExpansion
      (Z.retainedKey n hn) (fun i ↦ ((Z.density n hn).term i).blockBackground)
      (Z.ensembleLoop hq E n hn))
    (h : IsSummedShape Z c hq E hG κ₀ n hn F W') :
    Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W' :=
  ⟨h, TermExpansion.isSummedLoop_iff_sameKeyLaw.2 ⟨hm, hb, e⟩⟩

/-- At step zero the leading forms give the shape of [WL] `cor:dressed-every-step`. -/
theorem isSummedShape_zero [NeZero L] (rg : RGConstruction G L) (h : 0 ≤ Z.k) :
    Z.IsSummedShape c hq E hG (rg.ensembleStepFactor Z.setting.K q Z.gbar E 0) 0 h
      (fun _ ↦ (FullDressedLoopForm.leading _ _).toBound _) (Z.ensembleLoop hq E 0 h) :=
  (Z.isSummedEndpointFamily_zero c hq E hG rg h).toIsSummedShape

end ChainRunSetting

namespace TubeSetting

variable [NeZero L]

/-- **Dressed routes** for [WL] `thm:inductive-step` and `cor:dressed-every-step`. With the
quantifiers of `SummedLoopFor`, a single route for the run has the prescribed shape at every
step. Its constants and the bound on the stopping coupling are chosen before the coupling. -/
def SummedDressFor (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λ : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
      (∀ K, J K → ∀ p, I p → Z.HasDataOnTori K p) → ∀ (q : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
      (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput), ∃ v, Z.IsSummedRoute hZ.isLevel.le E v ∧ ∀ (n : ℕ) (hn : n ≤ Z.k), ∃ F,
        Z.IsSummedShape (c E.repConst) hZ.isLevel.le E hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F (v n hn)

/-- Dressed routes supply the families of [WL] `cor:dressed-every-step` for the summed loops
with the same constants and normalisation. -/
theorem summedLoopFor_of_summedDressFor [ConnectedSpace G.carrier]
    {C : PreCouplingConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop} (h : SummedDressFor C P eMc O Hc Λ J I) :
    SummedLoopFor C P eMc O Hc Λ J I := by
  obtain ⟨c, hc, γs, hγ⟩ := h
  refine ⟨c, hc, γs, hγ.mono fun γ hd hγ Z hT q E rg hZ hrec hG n hn ↦ ?_⟩
  obtain ⟨v, hv, hs⟩ := hd hγ Z hT q E rg hZ hrec hG
  obtain ⟨F, hF⟩ := hs n hn
  exact ⟨F, v n hn, ChainRunSetting.isSummedEndpointFamily_of_sameKeyLaw
    ((hv.isBoundedLoop n hn).1) ((hv.isBoundedLoop n hn).2)
    (ChainRunSetting.IsSummedRoute.sameJointLaw Z hZ.isLevel.le E hv n hn).symm hF⟩

end TubeSetting

end CoreLean.WilsonLoop.ParameterConstants
