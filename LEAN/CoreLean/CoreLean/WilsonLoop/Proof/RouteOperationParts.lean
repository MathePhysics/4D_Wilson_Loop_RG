module

public import CoreLean.WilsonLoop.Proof.RouteOperationKernel
import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.FinprodSigma
import CoreLean.WilsonLoop.Proof.OperationReadingKernel
import CoreLean.WilsonLoop.Proof.StoppingTermsBasic

/-!
# The sum over the parts of an operation against a test — Supplement `prop:ensemble-operation`(ii)

The operation of Core `def:r-operation` makes several terms, its parts, from one old term. This file
sums over them the integrals of a test of the key, the route observables and the pending family
against the loop which the operation carries. The sum is the integral of the old loop against one
test of the key, the observables and the pending family of the old term.

## Main definitions

* `MarkedDensity.rCoreMeanCut`: the operation on a density with its marks, with the record of the
  fluctuations cut to the outer bonds.
* `MarkedDensity.partPending`: the pending family of a part, read at the base point.

## Main statements

* `ROperationData.IsConstruction.integral_rCarried_partObs`: `lem:r-term` for the loop and a test of
  the observables and the pending family of a part.
* `MarkedDensity.partObsKernel_routeObsWith`: the pullback through one part is the kernel of the
  part, where the observables of the old term determine its retained state.
* `MarkedDensity.integral_partPending_mul_rCoreMeanFactorOn`: the identity for one part.
* `MarkedDensity.finsum_integral_rCoreMeanCut`: the identity at one old term.

## Implementation notes

* The pullback is `ROperationParams.obsKernel`. It reads the key, the observables and the numbers of
  the operation, so it is the same test for all old terms.
* A part reads the pending family of the old term at the base point, while the integral of Core
  `lem:r-term` runs over all old fields. The two agree since the family after the operation is the
  same at all old fields over a new one (`ROperationData.pendingFamily_oldPoint`).

## References

Supplement `prop:ensemble-operation`(ii), [WL] `sec:old-regions`, `eq:carried-step`, Core
`def:treated-components`, `def:r-operation`, `lem:r-term` and `thm:r-operation`(i), (v).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {hn : n ≤ C.k}

/-! ### One part of the operation on a term -/

section Carried

-- The unifier must not unfold the pending family after the operation.
attribute [local irreducible] Label.RChoice.pendingFamily

/-- **The operation carries a loop against a test of the observables and the pending family** (Core
`lem:r-term`, `thm:r-operation`(i), (v); Supplement `prop:ensemble-operation`(ii)). This is
`integral_rCarried_operationKernel` for a test `h` of the observables of the part
(`Label.partObs`) and of its pending family, which is the same at all old fields over a field of the
new term (`pendingFamily_oldPoint`). -/
theorem DensityTerm.ComponentForm.ROperationData.IsConstruction.integral_rCarried_partObs
    {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {c : DensityConstants C G} {ρ : t.label.RChoice}
    (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hS : t.IsIntegratedOutSetting P S 𝔫 r s c)
    (hpos : t.IsPositive) (hf : f.ComponentLocal) (hs : f.StateLocal) (hsep : t.label.Separated)
    (hA : t.HasLatticeRecord) (hi : ∀ x, C.IsIndexedRecord n (t.fluct x))
    (H : ∀ X ∈ ρ.treatable, t.label.IsSmallOld P.toOperationParams X →
      t.label.IsBoxMeasurable P X 𝔫 (r X) s)
    (𝔱 : TransportRule G C.toScales) {A : t.Field → PendingFamily G C} (hAm : Measurable A)
    (hAl : f.PendingLocal A) {v : t.Field → ℂ} (hv : Measurable v) (hvb : ∃ b, ∀ x, ‖v x‖ ≤ b)
    {h : MarkedDensity.RouteObs C G n × PendingFamily G C → ℂ} (hh : Measurable h)
    (hhb : ∃ B, ∀ ω, ‖h ω‖ ≤ B) :
    ∫ y, h ((t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).partObs c.cubeTest 𝔱
          ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).retainedState y,
            ρ.pendingFamily (C.lt_L_mul_R_of_le_L hL n) (t.data (D.basePoint y))
              (t.fluct (D.basePoint y)) (A (D.basePoint y)))) *
        D.rCarried hL 𝔫 r s v y ∂(D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).weighted =
      ∫ x, t.label.operationKernel P hL 𝔫 r s ρ hρ
          (fun σ ↦ h ((t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).partObs c.cubeTest 𝔱
            (σ, ρ.pendingFamily (C.lt_L_mul_R_of_le_L hL n) (t.data x) (t.fluct x) (A x))))
          (t.retainedState x) * v x ∂t.weighted :=
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have hE : Measurable fun x ↦ ρ.pendingFamily hLR (t.data x) (t.fluct x) (A x) :=
    (ρ.measurable_pendingFamily hLR).comp
      (t.measurable_data.prodMk (t.measurable_fluct.prodMk hAm))
  have hEo (y : f.RSpace P hL ρ) (β : D.RCoord ρ) :=
    pendingFamily_oldPoint hf hs hA hi hAl hLR y β
  have hg : Measurable fun q ↦ h ((t.label.rLabel ρ hLR).partObs c.cubeTest 𝔱 q) :=
    hh.comp (Label.measurable_partObs _ c.cubeTest 𝔱)
  hc.integral_rCarried_operationKernel hρS hρ hS hpos hf hs hsep hA H 𝔱 hv hvb hE hEo hg
    (hhb.imp fun _ hB _ ↦ hB _)

end Carried

namespace MarkedDensity

/-! ### The density after the operation -/

section Definitions

variable (d : MarkedDensity C G n hn) {P : ROperationParams}
  {F : ∀ i, (d.density.term i).ComponentForm} {J : Set d.density.Index}
  (D : ∀ i : J, (F i).ROperationData P) (S : d.density.ComponentSets) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The operation on a density with retained marks, with the cut of the record** (Core
`def:r-operation`, `thm:r-operation`(v)): `MarkedDensity.rCoreMeanOn`, where the fluctuations are
recorded on the outer bonds of the new label only. This is the density which a run keeps
(`RunData.next`). -/
def rCoreMeanCut : MarkedDensity C G n hn :=
  ⟨(Density.rCoreMeanOn D S hL 𝔫 s c 𝔱).cutOuter, (d.rCoreMeanOn D S hL 𝔫 s c 𝔱).marks⟩

/-- **The key of a part is a function of the key of the old term and of the choice** (Core
`lem:operation-gluing`). The cut of the record does not change it. -/
theorem key_rCoreMeanCut (i : J) (a : (d.density.term i).label.Orientations (S i) ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    (d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key ⟨i, a⟩ = (d.key i).1.partKey hL (d.key i).2 a :=
  rfl

/-- **The pending family of a part of the operation** ([WL] `sec:old-regions`, Core
`thm:r-operation`(v)), from the family `A` of the old terms: `Label.RChoice.pendingFamily` at the
base point of the old fields. Along a run it is `RunData.nextPending`
(`RunData.nextPending_eq_pendingFamily`). -/
def partPending (A : ∀ i, (d.density.term i).Field → PendingFamily G C)
    (q : (d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.Index)
    (y : ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.term q).Field) : PendingFamily G C :=
  q.2.2.choice.pendingFamily (C.lt_L_mul_R_of_le_L hL n)
    ((d.density.term q.1).data ((D q.1).basePoint y))
    ((d.density.term q.1).fluct ((D q.1).basePoint y)) (A q.1 ((D q.1).basePoint y))

end Definitions

variable {d : MarkedDensity C G n hn} {P : ROperationParams} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}
  {A : ∀ i, (d.density.term i).Field → PendingFamily G C}
  {v : ∀ i, (d.density.term i).Field → ℂ}

/-! ### The pullback at the observables of a term -/

/-- **The pullback through one part, at the observables of a field of the old term**, is the kernel
of the part at the retained state of the field (Core `lem:r-term`), if the observables determine
this state. They do so where the integrand does not vanish (`MarkedDensity.stateOfObs_routeObs`). -/
theorem partObsKernel_routeObsWith (i : d.density.Index)
    {S : Finset (Finset (C.pi n (d.density.term i).label.ord_le).Idx)}
    (a : (d.density.term i).label.Orientations S ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams S)
    (h : RouteObs C G n × PendingFamily G C → ℂ) {x : (d.density.term i).Field}
    (hx : (d.density.term i).label.stateOfObs c.hr (d.routeObs i x) =
      (d.density.term i).retainedState x) :
    P.partObsKernel hL 𝔫 s c 𝔱 (d.density.term i).label a h (d.routeObsWith A i x) =
      ((d.density.term i).label.orientationWeight S : ℂ) *
        (d.density.term i).label.operationKernel P hL 𝔫 a.1.extend s a.2.choice a.2.treatsSmallOld
          (fun σ ↦ h (((d.density.term i).label.rLabel a.2.choice
            (C.lt_L_mul_R_of_le_L hL n)).partObs c.cubeTest 𝔱
              (σ, a.2.choice.pendingFamily (C.lt_L_mul_R_of_le_L hL n) ((d.density.term i).data x)
                ((d.density.term i).fluct x) (A i x))))
          ((d.density.term i).retainedState x) := by
  have hx' : (d.density.term i).label.stateOfObs c.hr (d.routeObsWith A i x).1 = _ := hx
  rw [ROperationParams.partObsKernel, hx',
    ← Label.RChoice.pendingFamily_liveData _ _ ((d.density.term i).data x)]
  rfl

/-- **The integral of the pullback through one part against a loop** is that of the kernel of the
part, with the weight of the orientations (Core `lem:r-term`). Where the integrand of the old term
does not vanish, the observables determine the retained state. -/
theorem integral_partObsKernel_mul (i : d.density.Index)
    {S : Finset (Finset (C.pi n (d.density.term i).label.ord_le).Idx)}
    (a : (d.density.term i).label.Orientations S ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams S)
    (h : RouteObs C G n × PendingFamily G C → ℂ) (hb : (d.density.term i).BackgroundHasData c.hr)
    (ha : (d.density.term i).HasAveragedData c.hr) (w : (d.density.term i).Field → ℂ) :
    ∫ x, P.partObsKernel hL 𝔫 s c 𝔱 (d.density.term i).label a h (d.routeObsWith A i x) * w x
        ∂(d.density.term i).toExpansionTerm.weighted =
      ((d.density.term i).label.orientationWeight S : ℂ) *
        ∫ x, (d.density.term i).label.operationKernel P hL 𝔫 a.1.extend s a.2.choice
          a.2.treatsSmallOld (fun σ ↦ h (((d.density.term i).label.rLabel a.2.choice
            (C.lt_L_mul_R_of_le_L hL n)).partObs c.cubeTest 𝔱
              (σ, a.2.choice.pendingFamily (C.lt_L_mul_R_of_le_L hL n) ((d.density.term i).data x)
                ((d.density.term i).fluct x) (A i x))))
          ((d.density.term i).retainedState x) * w x
        ∂(d.density.term i).toExpansionTerm.weighted := by
  have hst : ∀ᵐ x ∂(d.density.term i).toExpansionTerm.weighted,
      (d.density.term i).label.stateOfObs c.hr (d.routeObs i x) =
        (d.density.term i).retainedState x :=
    ExpansionTerm.ae_weighted_of_integrand_ne_zero fun x hx ↦ d.stateOfObs_routeObs i hb ha hx
  rw [← integral_const_mul]
  exact integral_congr_ae (hst.mono fun x hx ↦
    (congrArg (· * w x) (partObsKernel_routeObsWith i a h hx)).trans (mul_assoc _ _ _))

open scoped Classical in
/-- **The integral of the pullback of a test against a loop is the sum over the parts** (Core
`lem:r-term`) whose key satisfies `p`, for a term of finite mass. -/
theorem integral_obsKernel_mul (i : d.density.Index)
    [IsFiniteMeasure (d.density.term i).toExpansionTerm.weighted]
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (hAm : Measurable (A i)) (hv : Measurable (v i)) (hvb : ∃ b, ∀ x, ‖v i x‖ ≤ b)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      RouteObs C G n × PendingFamily G C → ℂ} (hh : TermExpansion.IsKeyTest h) :
    ∫ x, P.obsKernel hL 𝔫 s c 𝔱 p h (d.key i) (d.routeObsWith A i x) * v i x
        ∂(d.density.term i).toExpansionTerm.weighted =
      ∑ a : (d.key i).1.Orientations
            ((d.key i).1.markedOldComponents .historyMark P.toOperationParams (d.key i).2) ×
          (d.key i).1.SmallOldChoice P.toOperationParams
            ((d.key i).1.markedOldComponents .historyMark P.toOperationParams (d.key i).2),
        if p ((d.key i).1.partKey hL (d.key i).2 a) then
          ∫ x, P.partObsKernel hL 𝔫 s c 𝔱 (d.key i).1 a (h ((d.key i).1.partKey hL (d.key i).2 a))
              (d.routeObsWith A i x) * v i x ∂(d.density.term i).toExpansionTerm.weighted
        else 0 := by
  have hobs : Measurable (d.routeObsWith A i) := (d.measurable_routeObs i).prodMk hAm
  obtain ⟨b, hb⟩ := hvb
  unfold ROperationParams.obsKernel
  simp_rw [Finset.sum_mul]
  refine (integral_finsetSum _ fun a _ ↦ ?_).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  · split_ifs
    · obtain ⟨B, hB⟩ := ROperationParams.exists_norm_partObsKernel_le (hL := hL) (𝔫 := 𝔫) (s := s)
        (c := c) (𝔱 := 𝔱) a (hh ((d.key i).1.partKey hL (d.key i).2 a)).2
      exact (Integrable.of_bound ((ROperationParams.measurable_partObsKernel (H _) a
        (hh _).1).comp hobs).aestronglyMeasurable B (.of_forall fun _ ↦ hB _)).mul_bdd
          hv.aestronglyMeasurable (.of_forall hb)
    · simp
  · split_ifs
    · rfl
    · simp

/-! ### The identity at one term -/

section Parts

variable {F : ∀ i, (d.density.term i).ComponentForm} {J : Set d.density.Index}
  {D : ∀ i : J, (F i).ROperationData P} {S : d.density.ComponentSets}

open scoped Classical in
/-- **The sum over the parts of one old term** (Core `def:r-operation`) whose key satisfies `p` is a
sum over the orientations and the sets `𝒳₁ ⊆ 𝒳`. -/
theorem finsum_rCoreMeanCut_eq_sum (i : J)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    (f : (d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.Index → ℂ) :
    ∑ᶠ q : {q : (d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.Index //
        q.1.1 = i ∧ p ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key q)}, f q =
      ∑ a : (d.density.term i).label.Orientations (S i) ×
          (d.density.term i).label.SmallOldChoice P.toOperationParams (S i),
        if p ((d.key i).1.partKey hL (d.key i).2 a) then f ⟨i, a⟩ else 0 := by
  let κ : J → Type := fun i ↦ (d.density.term i).label.Orientations (S i) ×
    (d.density.term i).label.SmallOldChoice P.toOperationParams (S i)
  refine (finsum_comp_equiv (f := fun q : {q : Σ i, κ i //
      q.1 = i ∧ p ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key q)} ↦ f q.1)
    (Equiv.subtypeEquivRight fun q : Σ i, κ i ↦ and_congr_left'
      (Subtype.ext_iff (a1 := q.1) (a2 := i)).symm)).trans ?_
  refine (finsum_sigma_fst_eq (κ := κ) i
    (fun q ↦ p ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key q)) f).trans ?_
  refine (finsum_subtype_eq_finsum_cond (f := fun a ↦ f ⟨i, a⟩)
    fun a ↦ p ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key ⟨i, a⟩)).trans ?_
  refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  exact finsum_eq_if

/-- **One part of the operation pulls a test of the observables back** (Core `lem:r-term`,
`thm:r-operation`(i), (v); Supplement `prop:ensemble-operation`(ii)). The integral of a test `h` of
the observables and the pending family of the part against the carried loop is the integral of `v i`
against the pullback `ROperationParams.partObsKernel` at the observables of the old term.

The hypotheses on the old term are proved along a history
(`TubeSetting.exists_routePullback_nextLoop_pending_of_hasROperationData`). -/
theorem integral_partPending_mul_rCoreMeanFactorOn (i : J)
    (a : (d.density.term i).label.Orientations (S i) ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams (S i))
    (hD : (D i).IsConstruction (S i) hL 𝔫 s)
    (hset : d.density.IsIntegratedOutSetting P S 𝔫 s c) (hF : (F i).ComponentLocal)
    (hFs : (F i).StateLocal) (hsep : (d.density.term i).label.Separated)
    (hA : (d.density.term i).HasLatticeRecord)
    (hi : ∀ x, C.IsIndexedRecord n ((d.density.term i).fluct x))
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (hpos : (d.density.term i).IsPositive) (hpend : (d.density.term i).HasTrivialPending)
    (hb : (d.density.term i).BackgroundHasData c.hr) (ha : (d.density.term i).HasAveragedData c.hr)
    (hAm : Measurable (A i)) (hAl : (F i).PendingLocal (A i))
    (hv : Measurable (v i)) (hvb : ∃ b, ∀ x, ‖v i x‖ ≤ b)
    {h : RouteObs C G n × PendingFamily G C → ℂ} (hh : Measurable h) (hhb : ∃ B, ∀ ω, ‖h ω‖ ≤ B) :
    ∫ y, h ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).routeObsWith (d.partPending D S hL 𝔫 s c 𝔱 A)
          ⟨i, a⟩ y) * Density.rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 v ⟨i, a⟩ y
        ∂((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.term ⟨i, a⟩).toExpansionTerm.weighted =
      ∫ x, P.partObsKernel hL 𝔫 s c 𝔱 (d.density.term i).label a h (d.routeObsWith A i x) * v i x
        ∂(d.density.term i).toExpansionTerm.weighted := by
  have key := hD.integral_rCarried_partObs a.2.treated_subset a.2.treatsSmallOld (hset i a.1)
    hpos hF hFs hsep hA hi (fun X _ hX ↦ H _ X hX _) 𝔱 hAm hAl hv hvb hh hhb
  have hpull := integral_partObsKernel_mul (d := d) (A := A) (hL := hL) (𝔫 := 𝔫) (s := s) (c := c)
    (𝔱 := 𝔱) i.1 a h hb ha (v i)
  refine Eq.trans ?_ hpull.symm
  rw [← key, ← integral_const_mul]
  refine Eq.trans ?_ (CoreTerm.integral_weighted_mulIntegrand_const
    ((D i).isPositive_rIntegratedTerm hL 𝔫 a.1.extend s a.2.choice hpos)
    (Label.orientationWeight_nonneg _ _) _)
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  -- the observables of the part are a function of its retained state
  have hob := CoreTerm.obs_cutOuter (t := (D i).rCoreTerm hL 𝔫 a.1.extend s c 𝔱 a.2.choice)
    (DensityTerm.ComponentForm.ROperationData.hasTrivialPending_rCoreTerm hpend (D i) hL 𝔫
      a.1.extend s c 𝔱 a.2.choice)
    ((D i).background_rCoreTerm hL 𝔫 a.1.extend s c 𝔱 a.2.choice y)
  have hpart : (d.rCoreMeanCut D S hL 𝔫 s c 𝔱).routeObsWith (d.partPending D S hL 𝔫 s c 𝔱 A)
      ⟨i, a⟩ y = ((d.density.term i).label.rLabel a.2.choice
        (C.lt_L_mul_R_of_le_L hL n)).partObs c.cubeTest 𝔱
          (((D i).rCoreTerm hL 𝔫 a.1.extend s c 𝔱 a.2.choice).retainedState y,
            d.partPending D S hL 𝔫 s c 𝔱 A ⟨i, a⟩ y) := Prod.ext hob rfl
  exact congrArg (· * (D i).rCarried hL 𝔫 a.1.extend s (ρ := a.2.choice) (v i) y)
    (congrArg h hpart)

/-- **The operation pulls a test of the observables back through one old term** (Supplement
`prop:ensemble-operation`(ii), [WL] `eq:carried-step`, Core `def:r-operation`, `lem:r-term`): sum
over the parts of the term `i` with key in `p` the integrals of `h` against the carried loop. The
sum is the integral of `v i` against the pullback `ROperationParams.obsKernel` of `h` at the key and
the observables of `i`. The components which may be treated are those which the marks give (`hS`,
Core `def:treated-components`), and no term is dropped (`hJ`).

The hypotheses on the old terms are proved along a history
(`TubeSetting.exists_routePullback_nextLoop_pending_of_hasROperationData`). -/
theorem finsum_integral_rCoreMeanCut (i : d.density.Index) (hJ : ∀ i, i ∈ J)
    (hS : S = d.density.markedOldComponents .historyMark P.toOperationParams d.marks)
    (hD : ∀ i : J, (D i).IsConstruction (S i) hL 𝔫 s)
    (hset : d.density.IsIntegratedOutSetting P S 𝔫 s c) (hF : (F i).ComponentLocal)
    (hFs : (F i).StateLocal) (hsep : (d.density.term i).label.Separated)
    (hA : (d.density.term i).HasLatticeRecord)
    (hi : ∀ x, C.IsIndexedRecord n ((d.density.term i).fluct x))
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (hpos : (d.density.term i).IsPositive) (hpend : (d.density.term i).HasTrivialPending)
    (hb : (d.density.term i).BackgroundHasData c.hr) (ha : (d.density.term i).HasAveragedData c.hr)
    (hAm : Measurable (A i)) (hAl : (F i).PendingLocal (A i))
    (hv : Measurable (v i)) (hvb : ∃ b, ∀ x, ‖v i x‖ ≤ b)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      RouteObs C G n × PendingFamily G C → ℂ} (hh : TermExpansion.IsKeyTest h) :
    ∑ᶠ q : {q : (d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.Index //
          q.1.1 = i ∧ p ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key q)},
        ∫ y, h ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).key q.1)
            ((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).routeObsWith (d.partPending D S hL 𝔫 s c 𝔱 A) q.1 y) *
          Density.rCoreMeanFactorOn D S hL 𝔫 s c 𝔱 v q.1 y
          ∂((d.rCoreMeanCut D S hL 𝔫 s c 𝔱).density.term q.1).toExpansionTerm.weighted =
      ∫ x, P.obsKernel hL 𝔫 s c 𝔱 p h (d.key i) (d.routeObsWith A i x) * v i x
        ∂(d.density.term i).toExpansionTerm.weighted := by
  classical
  subst hS
  have : IsFiniteMeasure (d.density.term i).toExpansionTerm.weighted :=
    ExpansionTerm.isFiniteMeasure_weighted _ (hpos.integrable_iff.1 (hset i fun _ ↦ 1).integrable)
  rw [integral_obsKernel_mul i H hAm hv hvb p hh]
  refine (finsum_rCoreMeanCut_eq_sum ⟨i, hJ i⟩ p fun q ↦
    ∫ y, h ((d.rCoreMeanCut D _ hL 𝔫 s c 𝔱).key q)
        ((d.rCoreMeanCut D _ hL 𝔫 s c 𝔱).routeObsWith (d.partPending D _ hL 𝔫 s c 𝔱 A) q y) *
      Density.rCoreMeanFactorOn D _ hL 𝔫 s c 𝔱 v q y
      ∂((d.rCoreMeanCut D _ hL 𝔫 s c 𝔱).density.term q).toExpansionTerm.weighted).trans
        (Finset.sum_congr rfl fun a _ ↦ ite_congr rfl (fun _ ↦ ?_) fun _ ↦ rfl)
  exact integral_partPending_mul_rCoreMeanFactorOn ⟨i, hJ i⟩ a (hD _) hset hF hFs hsep hA hi H hpos
    hpend hb ha hAm hAl hv hvb (hh _).1 (hh _).2

end Parts

end MarkedDensity

end CoreLean.WilsonLoop
