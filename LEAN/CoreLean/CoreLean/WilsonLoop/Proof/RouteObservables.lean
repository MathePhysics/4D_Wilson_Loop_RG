module

public import CoreLean.WilsonLoop.Proof.RetainedOperationState

/-!
# The route observables and the retained state — Supplement `prop:ensemble-operation`(ii)

The tests of Supplement `prop:ensemble-operation`(ii) read of a term the block field, the
background, the outer fields and the pending value which it stores (`MarkedDensity.routeObs`). The
laws of the step and of the operation are stated for the retained state, that is the block field,
the live data and the outer fields on the outer bonds of the label (`CoreTerm.retainedState`). This
file converts one into the other.

## Main definitions

* `Label.stateOfObs`: the retained state read off the route observables.
* `Label.obsOfState`: the route observables from the retained state and the record of outer fields.
* `CoreTerm.HasTrivialPending`: the pending value which the term stores is trivial.

## Main statements

* `MarkedDensity.stateOfObs_routeObs`: `Label.stateOfObs` gives the retained state wherever the
  integrand does not vanish.
* `MarkedDensity.routeObs_eq_obsOfState`: `Label.obsOfState` gives the route observables at every
  field, for a term with the background of its label and with trivial pending value.
* `TubeSetting.hasTrivialPending_historyDensity`: the terms of a history have trivial pending value.
* `Label.outerFluct_step_update_self`: the label of a step keeps the whole new entry of the record.

## Implementation notes

The live data are the averages of the background (`CoreTerm.BackgroundHasData.liveData_averages`),
and the background is a function of the live data (`CoreTerm.backgroundField_eq_liveData`). The
retained state contains the outer fields on the outer bonds only, so `Label.obsOfState` takes the
whole record as a second argument.

The spaces of the pending values vary with the term, so `CoreTerm.HasTrivialPending` is an equality
in `Σ T : MeasCat, T`, which contains the equality of the spaces.

## References

Supplement `prop:ensemble-operation`(ii), Core `def:density`(i), `def:regular-fields`(ii),
`lem:step-term` and `thm:r-operation`(i), (v).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### Terms with trivial pending value -/

/-- The point of the space with one point: the value of the last coordinate of
`MarkedDensity.routeObs` on the terms of a history (`TubeSetting.hasTrivialPending_historyDensity`).
-/
def trivialPending : Σ T : MeasCat.{0}, T :=
  ⟨MeasCat.of PUnit, PUnit.unit⟩

/-- **The term stores no pending variable** (Core `def:density`, `thm:r-operation`(v)): at every
field the pending value in its state is the point of `PUnit`. The equality includes the space of the
pending values.

For such a term the last coordinate of `MarkedDensity.routeObs` carries no information. This holds
along a history, since the operation is `ROperationData.rCoreTerm`, which keeps the pending space of
the old term. It would fail for a run which records the fields of the second class, as
`ROperationData.rNewTerm` does. The pending variables of the relic regions are read by
`TubeSetting.pendingReading` instead. -/
def CoreTerm.HasTrivialPending (t : CoreTerm C G n) : Prop :=
  ∀ x, (⟨MeasCat.of t.Pending, t.pending x⟩ : Σ T : MeasCat.{0}, T) = trivialPending

/-! ### The record of a fresh term -/

/-- **The label of a step keeps the whole new entry of the record** (Core `lem:step-term`): the
outer variable of the step vanishes off the outer bonds of order `n + 1` of the new label. With
`Label.outerFluct_step_outerFluct`, the record of a fresh term is a function of the old record and
of the new retained state. -/
theorem Label.outerFluct_step_update_self {hk : n < C.k} {ℓ : Label C n} {hG : G.LieInput}
    (q : ℓ.StepTermIndex hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (A : ScaleForms N C.size)
    (Aout : q.choice.outerBonds q.newΛ → GaugeGroup.LieSpace hG) :
    (ℓ.step q.choice hLR).outerFluct
        (Function.update A (n + 1) (CoreTerm.fluctForm hk _ Aout)) (n + 1) =
      CoreTerm.fluctForm hk _ Aout := by
  funext μ x
  by_cases hb : (ℓ.step q.choice hLR).IsOuterBond (n + 1) μ x
  · rw [hb.outerFluct_apply, Function.update_self]
  rw [outerFluct_apply_of_not_isOuterBond hb]
  -- The new label has no relic region of order `n + 1`, so both ends of the bond lie in `Λ_{n+1}`.
  have hrel : ¬∃ r ∈ (ℓ.step q.choice hLR).relicsAt (n + 1),
      x ∈ r.2 ∨ x + C.L ^ n • unit _ μ ∈ r.2 := by
    simp [relicsAt_step]
  have hΛ : x ∈ (ℓ.step q.choice hLR).Λ (n + 1) ∧
      x + C.L ^ n • unit _ μ ∈ (ℓ.step q.choice hLR).Λ (n + 1) := by
    by_contra h
    exact hb ⟨⟨by omega, le_rfl⟩, h, hrel⟩
  rw [step_Λ_succ, q.newΛ_choice] at hΛ
  exact (CoreTerm.fluctForm_eq_zero hk Aout hΛ.1 hΛ.2).symm

/-! ### The dictionary -/

variable [CompactSpace G.carrier]

namespace Label

variable (ℓ : Label C n)

/-- **The retained state read off the route observables** (Core `def:regular-fields`(ii)): the block
field, the live data of the averages of the background, and the outer fields on the outer bonds of
the label. See `MarkedDensity.stateOfObs_routeObs`. -/
def stateOfObs {r : ℝ} (hr : G.IsLogRadius r) (ω : MarkedDensity.RouteObs C G n) :
    RetainedSpace N C G n :=
  (ω.1.1, ℓ.liveData (Data.averages hr ω.1.2), ℓ.outerFluct ω.2.1)

/-- The retained state is a measurable function of the observables of Supplement
`prop:ensemble-operation`(ii). -/
theorem measurable_stateOfObs {r : ℝ} (hr : G.IsLogRadius r) : Measurable (ℓ.stateOfObs hr) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((ℓ.measurable_liveData.comp ((Data.measurable_averages hr).comp
      (measurable_snd.comp measurable_fst))).prodMk
        (ℓ.measurable_outerFluct.comp (measurable_fst.comp measurable_snd)))

/-- **The route observables from the retained state `σ` and the record `A` of outer fields** (Core
`def:density`(i)): the background is that of the label at the live data, and the pending value is
trivial. See `MarkedDensity.routeObs_eq_obsOfState`. -/
def obsOfState (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (σ : RetainedSpace N C G n) (A : ScaleForms N C.size) : MarkedDensity.RouteObs C G n :=
  ((σ.1, ℓ.backgroundField P 𝔱 σ.2.1), A, trivialPending)

/-- The observables of Supplement `prop:ensemble-operation`(ii) are a measurable function of the
retained state and the record. -/
theorem measurable_obsOfState (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) :
    Measurable fun p : RetainedSpace N C G n × ScaleForms N C.size ↦ ℓ.obsOfState P 𝔱 p.1 p.2 :=
  ((measurable_fst.comp measurable_fst).prodMk ((ℓ.measurable_backgroundField P 𝔱).comp
    (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
      (measurable_snd.prodMk measurable_const)

end Label

namespace MarkedDensity

variable {hn : n ≤ C.k} (s : MarkedDensity C G n hn) (i : s.density.Index)

/-- **The route observables determine the retained state** (Core `def:density`(i),
`def:regular-fields`(ii)) wherever the integrand does not vanish, since the averages of the
background are the data there. That the background has the data is a hypothesis here. -/
theorem stateOfObs_routeObs {r : ℝ} {hr : G.IsLogRadius r}
    (h : (s.density.term i).BackgroundHasData hr) (ha : (s.density.term i).HasAveragedData hr)
    {x : (s.density.term i).Field} (hx : (s.density.term i).integrand x ≠ 0) :
    (s.density.term i).label.stateOfObs hr (s.routeObs i x) = (s.density.term i).retainedState x :=
  Prod.ext rfl (Prod.ext (h.liveData_averages ha hx) rfl)

/-- **The retained state and the record determine the route observables** (Core `def:density`(i),
`thm:r-operation`(i)) at every field, for a term with the background of its label and with trivial
pending value. -/
theorem routeObs_eq_obsOfState {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales}
    {x : (s.density.term i).Field}
    (hb : (s.density.term i).background x =
      (s.density.term i).label.background P 𝔱 ((s.density.term i).data x))
    (hp : (s.density.term i).HasTrivialPending) :
    s.routeObs i x = (s.density.term i).label.obsOfState P 𝔱 ((s.density.term i).retainedState x)
      ((s.density.term i).fluct x) :=
  Prod.ext (Prod.ext rfl (CoreTerm.backgroundField_eq_liveData hb)) (Prod.ext rfl (hp x))

end MarkedDensity

/-! ### The pending value along a run -/

/-- The term of `ϱ₀` stores no pending variable (Core `def:density`). -/
theorem Density.hasTrivialPending_initial (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    ((initial (C := C) (G := G) g).term i).HasTrivialPending :=
  fun _ ↦ rfl

variable [NeZero N]

namespace DensityTerm.ComponentForm.ROperationData

/-- The term `rCoreTerm` of the operation stores no pending variable if the old term stores none: it
has the pending value of the old term at the base point. Core `thm:r-operation`(v) makes the fields
of the second class pending variables, which `rNewTerm` records and `rCoreTerm` does not. -/
theorem hasTrivialPending_rCoreTerm {t : CoreTerm C G n} {f : t.ComponentForm}
    {P : ROperationParams} (h : t.HasTrivialPending) (D : f.ROperationData P) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).HasTrivialPending := fun y ↦
  (congrArg (fun z : t.Pending ↦ (⟨MeasCat.of t.Pending, z⟩ : Σ T : MeasCat.{0}, T))
    (D.pending_rCoreTerm hL 𝔫 r s c 𝔱 ρ y)).trans (h (D.basePoint y))

end DensityTerm.ComponentForm.ROperationData

namespace Density

variable {ϱ : Density C G n}

/-- The terms of the step store no pending variable if the old terms store none (Core
`lem:step-term`). -/
theorem hasTrivialPending_term_stepOpt {c : DensityConstants C G} {hk : n < C.k}
    (h : ∀ i, (ϱ.term i).HasTrivialPending) (σ : Option (ϱ.StepData c hk))
    (p : (ϱ.stepOptWithFluct σ).Index) :
    ((ϱ.stepOptWithFluct σ).term p).HasTrivialPending := by
  cases σ with
  | none => exact p.elim
  | some σ => exact fun y ↦ h p.1 _

/-- The terms of the mean `rCoreMeanOn` of the operation store no pending variable if the old terms
store none (`ROperationData.hasTrivialPending_rCoreTerm`). -/
theorem hasTrivialPending_term_rCoreMeanOn {c : DensityConstants C G} {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    (S : ϱ.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (𝔱 : TransportRule G C.toScales) (h : ∀ i, (ϱ.term i).HasTrivialPending)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).HasTrivialPending :=
  DensityTerm.ComponentForm.ROperationData.hasTrivialPending_rCoreTerm (h p.1) (D p.1) hL 𝔫
    p.2.1.extend s c 𝔱 p.2.2.choice

end Density

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n}

/-- The fresh terms of a run store no pending variable if the old terms store none (Core
`lem:step-term`). -/
theorem hasTrivialPending_fresh (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (a : ℝ)
    (h : ∀ i, (ϱ.term i).HasTrivialPending) (p : (𝔇.fresh f hk a).Index) :
    ((𝔇.fresh f hk a).term p).HasTrivialPending :=
  Density.hasTrivialPending_term_stepOpt h (𝔇.stepData f hk) p

/-- A step and an operation of a run make terms which store no pending variable from such terms
(`hasTrivialPending_fresh`, `Density.hasTrivialPending_term_rCoreMeanOn`). -/
theorem hasTrivialPending_next (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k)
    (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) (h : ∀ i, (ϱ.term i).HasTrivialPending)
    (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).HasTrivialPending :=
  Density.hasTrivialPending_term_rCoreMeanOn (ϱ := 𝔇.fresh f hk a) (c := 𝔇.c)
    (𝔇.nextData f hk 𝔥 a) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
    (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c.𝔱 (𝔇.hasTrivialPending_fresh f hk a h) p

/-- **The terms of a run store no pending variable** if those of `ϱ₀` store none
(`hasTrivialPending_next`). -/
theorem hasTrivialPending_run {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
    (a : ℕ → ℝ) (h₀ : ∀ i, (ϱ₀.term i).HasTrivialPending) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).HasTrivialPending
  | 0, _ => h₀
  | n + 1, h => 𝔇.hasTrivialPending_next _ h _ (a n)
      (hasTrivialPending_run f₀ a h₀ n (Nat.le_of_succ_le h))

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The terms of the densities `ϱ^h_n` store no pending variable**. So the pending value in the
observables of Supplement `prop:ensemble-operation`(ii) is constant on a history; see
`CoreTerm.HasTrivialPending` for what this rests on. -/
theorem hasTrivialPending_historyDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasTrivialPending :=
  𝔇.hasTrivialPending_run _ _ (Density.hasTrivialPending_initial _) n hn i

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
