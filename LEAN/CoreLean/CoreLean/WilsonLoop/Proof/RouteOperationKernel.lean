module

public import CoreLean.WilsonLoop.Proof.PendingLocality
public import CoreLean.WilsonLoop.Proof.RetainedOperationLaw
public import CoreLean.WilsonLoop.Proof.RouteObservables
import CoreLean.WilsonLoop.Proof.FreshKernel
import CoreLean.WilsonLoop.Proof.OperationReadingKernel

/-!
# The pullback of a test of the observables through the operation

Supplement `prop:ensemble-operation`(ii) tests the loop after the operation of Core
`def:r-operation` with functions of the key, the route observables and the pending family of the
relic regions. The operation replaces one fresh term by its parts, one for each choice of the
orientations and of the sets `𝒳₁ ⊆ 𝒳`. This file defines the pullback of such a test to the key,
the observables and the pending family of the fresh term, as a sum over the parts, and shows that
it is again a test.

## Main definitions

* `Label.partObs`: the observables and the pending family of a part, from its retained state and
  its pending family.
* `ROperationParams.partObsKernel`: the pullback of a test through one part.
* `ROperationParams.obsKernel`: the pullback of a test, summed over the parts.

## Main statements

* `ROperationParams.isKeyTest_obsKernel`: the pullback is a test.
* `ROperationParams.obsKernel_congr`: the pullback reads the pending family only if the given test
  does.
* `CoreTerm.obs_cutOuter`: the observables of a term whose record is cut to the outer bonds are a
  function of its retained state.
* `Label.RChoice.measurable_pendingFamily` and `Label.RChoice.pendingFamily_liveData`: the pending
  family after an operation is a measurable function of the data, the record and the pending family
  of the old term. Of the data it reads the live data only.

## Implementation notes

* The pullback of `h` at the key `k` and the observables `(ω, a)` is the sum, over the parts whose
  key satisfies `p`, of the kernel `Label.operationKernel` of `σ' ↦ h (key, (obs σ', a'))` at the
  retained state `σ` which `ω` determines (`Label.stateOfObs`), with the weight of the orientations.
  Here `a'` is the pending family after the operation (`Label.RChoice.pendingFamily`), formed from
  `σ`, the record in `ω` and `a`. So the pullback reads the key, the observables and the numbers of
  the operation, and neither the component form nor the operation data of the term.
* For the step the same role is played by `Density.StepData.obsKernel`. For tests of the retained
  state alone, the operation has `ROperationParams.keyKernel`.

## References

Supplement `prop:ensemble-operation`(ii), Core `def:r-operation`, `def:treated-components`,
`lem:r-term` and `thm:r-operation`(i), (v), [WL] `sec:old-regions`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### A positive term with a further factor -/

open scoped ComplexOrder in
/-- **The integral of a complex function against a positive term multiplied by a nonnegative
function `f`** is that of `f` times the function against the term (Core `def:density`). -/
theorem ExpansionTerm.IsPositive.integral_weighted_mulIntegrand {V : Type*} [MeasurableSpace V]
    {t : ExpansionTerm V} (ht : t.IsPositive) {f : t.Field → ℂ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (F : t.Field → ℂ) :
    ∫ y, F y ∂(t.mulIntegrand f hf).weighted = ∫ y, f y * F y ∂t.weighted := by
  rw [ht.integral_weighted_eq_integral_mul]
  refine ((isPositive_mulIntegrand ht hf hf0).integral_weighted_eq_integral_mul F).trans
    (integral_congr_ae (.of_forall fun y ↦ ?_))
  change F y * (t.integrand y * f y) = f y * F y * t.integrand y
  ring

/-- **The weight of the orientations under the integral** (Core `def:r-operation`(iv)): the integral
of a function against a positive term multiplied by a constant `w ≥ 0` is that of `w` times the
function against the term. -/
theorem CoreTerm.integral_weighted_mulIntegrand_const {t : CoreTerm C G n} (ht : t.IsPositive)
    {w : ℝ} (hw : 0 ≤ w) (F : t.Field → ℂ) :
    ∫ y, F y ∂(t.mulIntegrand (fun _ ↦ (w : ℂ)) measurable_const).weighted =
      ∫ y, (w : ℂ) * F y ∂t.weighted :=
  ExpansionTerm.IsPositive.integral_weighted_mulIntegrand ht measurable_const
    (fun _ ↦ Complex.zero_le_real.2 hw) F

/-! ### The pending family as a function of the old fields -/

/-- Cutting to the live data twice is cutting once (Core `def:regular-fields`(ii)). -/
@[simp]
theorem Label.liveData_liveData (ℓ : Label C n) (V : Data G C.toScales) :
    ℓ.liveData (ℓ.liveData V) = ℓ.liveData V :=
  Label.liveData_eq_iff.2 fun _ hb ↦ Label.liveData_apply_of_mem V hb

namespace Label.RChoice

variable {ℓ : Label C n} (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- Of the data, the pending family after an operation reads the live data only (Core
`thm:r-operation`(v), [WL] `sec:old-regions`). -/
@[simp]
theorem pendingFamily_liveData (V : Data G C.toScales) (B : ScaleForms N C.size)
    (a : PendingFamily G C) :
    ρ.pendingFamily hLR (ℓ.liveData V) B a = ρ.pendingFamily hLR V B a := by
  unfold pendingFamily
  rw [liveData_liveData]

/-- The pending family after an operation is a measurable function of the data, the record and the
pending family of the old term (Core `thm:r-operation`(v), [WL] `sec:old-regions`). -/
theorem measurable_pendingFamily :
    Measurable fun p : Data G C.toScales × ScaleForms N C.size × PendingFamily G C ↦
      ρ.pendingFamily hLR p.1 p.2.1 p.2.2 :=
  (measurable_pendingUpdateWithRelics _ _ _).comp
    ((((measurable_liveData ℓ).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))

end Label.RChoice

/-! ### The observables of a part -/

variable [CompactSpace G.carrier]

/-- **The observables and the pending family of a part of the operation** with the label `ℓ`, from
its retained state and its pending family (Core `thm:r-operation`(i), (v)). The record of a part is
cut to the outer bonds, so it is the last component of the retained state. See
`CoreTerm.obs_cutOuter`. -/
def Label.partObs (ℓ : Label C n) (Q : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (p : RetainedSpace N C G n × PendingFamily G C) :
    MarkedDensity.RouteObs C G n × PendingFamily G C :=
  (ℓ.obsOfState Q 𝔱 p.1 p.1.2.2, p.2)

/-- The observables and the pending family of a part are a measurable function of its retained state
and its pending family (Core `thm:r-operation`(i), (v)). -/
theorem Label.measurable_partObs (ℓ : Label C n) (Q : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) : Measurable (ℓ.partObs Q 𝔱) :=
  ((ℓ.measurable_obsOfState Q 𝔱).comp (measurable_fst.prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk measurable_snd

/-- **The observables of a term whose record is cut to the outer bonds are a function of its
retained state** (Core `def:density`(i), `thm:r-operation`(i), (v)), at every field where the
background is that of the label at the data, for a term with trivial pending value. The left side is
`MarkedDensity.routeObs` for a density with the term `t.cutOuter`. -/
theorem CoreTerm.obs_cutOuter {t : CoreTerm C G n} {Q : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} (hp : t.HasTrivialPending) {y : t.Field}
    (hb : t.background y = t.label.background Q 𝔱 (t.data y)) :
    ((t.cutOuter.blockBackground y, t.cutOuter.fluct y,
        ⟨MeasCat.of t.cutOuter.Pending, t.cutOuter.pending y⟩) : MarkedDensity.RouteObs C G n) =
      t.label.obsOfState Q 𝔱 (t.retainedState y) (t.retainedState y).2.2 :=
  Prod.ext (Prod.ext rfl (CoreTerm.backgroundField_eq_liveData hb)) (Prod.ext rfl (hp y))

/-- **The background of a part is that of its label at its data** (Core `thm:r-operation`(i)), at
every order. At the orders `n ≥ 1` this is `hasAxialBackground_rCoreTerm`. -/
theorem DensityTerm.ComponentForm.ROperationData.background_rCoreTerm [NeZero N]
    {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams} (D : f.ROperationData P)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) (y : f.RSpace P hL ρ) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).background y =
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.background c.cubeTest 𝔱
        ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y) :=
  rfl

/-! ### The pullback of a test -/

namespace ROperationParams

variable [NeZero N] {hn : n ≤ C.k}

/-- **The pullback of a test through one part of the operation** (Core `def:r-operation`,
`lem:r-term`): the kernel of the part `a` at the label `ℓ`, with the weight of the orientations,
applied to the test `h` of the observables and the pending family of the part. -/
def partObsKernel (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (ℓ : Label C n)
    {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (a : ℓ.Orientations S × ℓ.SmallOldChoice P.toOperationParams S)
    (h : MarkedDensity.RouteObs C G n × PendingFamily G C → ℂ)
    (ω : MarkedDensity.RouteObs C G n × PendingFamily G C) : ℂ :=
  (ℓ.orientationWeight S : ℂ) *
    ℓ.operationKernel P hL 𝔫 a.1.extend s a.2.choice a.2.treatsSmallOld
      (fun σ ↦ h ((ℓ.rLabel a.2.choice (C.lt_L_mul_R_of_le_L hL n)).partObs c.cubeTest 𝔱
        (σ, a.2.choice.pendingFamily (C.lt_L_mul_R_of_le_L hL n) (ℓ.stateOfObs c.hr ω.1).2.1
          ω.1.2.1 ω.2)))
      (ℓ.stateOfObs c.hr ω.1)

open scoped Classical in
/-- **The pullback of a test of the observables through the operation** (Supplement
`prop:ensemble-operation`(ii), Core `def:r-operation`, `lem:r-term`): the sum of `partObsKernel`
over the orientations and the sets `𝒳₁ ⊆ 𝒳` whose new key satisfies `p`. The components which may be
treated are those which the label and the marks of the old key `k` give (Core
`def:treated-components`). -/
def obsKernel (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    (h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      MarkedDensity.RouteObs C G n × PendingFamily G C → ℂ)
    (k : Label C n × (C.HistorySlot n hn → Density.HistoryMark))
    (ω : MarkedDensity.RouteObs C G n × PendingFamily G C) : ℂ :=
  ∑ a : k.1.Orientations (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ×
      k.1.SmallOldChoice P.toOperationParams
        (k.1.markedOldComponents .historyMark P.toOperationParams k.2),
    if p (k.1.partKey hL k.2 a) then
      P.partObsKernel hL 𝔫 s c 𝔱 k.1 a (h (k.1.partKey hL k.2 a)) ω else 0

section Test

-- The unifier must not unfold the kernel and the new label.
attribute [local irreducible] Label.operationKernel Label.rLabel Label.partKey Label.partObs
  Label.stateOfObs Label.RChoice.pendingFamily Label.orientationWeight

variable {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}

section Part

variable {ℓ : Label C n} {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h : MarkedDensity.RouteObs C G n × PendingFamily G C → ℂ}

/-- The pullback of a Borel test through one part of the operation is Borel (Core, implicit in
`lem:r-term`), where the factors of the boxes are Borel (`Label.IsBoxMeasurable`). -/
theorem measurable_partObsKernel
    (H : ∀ X, ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (a : ℓ.Orientations S × ℓ.SmallOldChoice P.toOperationParams S) (hh : Measurable h) :
    Measurable (P.partObsKernel hL 𝔫 s c 𝔱 ℓ a h) := by
  have hst : Measurable fun ω : MarkedDensity.RouteObs C G n × PendingFamily G C ↦
      ℓ.stateOfObs c.hr ω.1 := (ℓ.measurable_stateOfObs c.hr).comp measurable_fst
  have hfam := (a.2.choice.measurable_pendingFamily (C.lt_L_mul_R_of_le_L hL n)).comp
    ((measurable_fst.comp (measurable_snd.comp hst)).prodMk
      (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
  exact ((Label.measurable_operationKernel_prod hL a.2.treatsSmallOld (fun X _ hX ↦ H X hX _)
    (hh.comp (Label.measurable_partObs _ c.cubeTest 𝔱))).comp (hst.prodMk hfam)).const_mul _

/-- The pullback of a bounded test through one part of the operation is bounded (Core, implicit in
`lem:r-term`). -/
theorem exists_norm_partObsKernel_le
    (a : ℓ.Orientations S × ℓ.SmallOldChoice P.toOperationParams S) (hb : ∃ B, ∀ ω, ‖h ω‖ ≤ B) :
    ∃ B, ∀ ω, ‖P.partObsKernel hL 𝔫 s c 𝔱 ℓ a h ω‖ ≤ B := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨b, hb⟩ := ℓ.exists_norm_operationKernel_le_mul (𝔫 := 𝔫) (r := a.1.extend) (s := s) hL
    a.2.treatsSmallOld
  refine ⟨‖(ℓ.orientationWeight S : ℂ)‖ * (b * max B 0), fun ω ↦ (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hb _ _ (le_max_right _ _)
    (fun _ ↦ (hB _).trans (le_max_left _ _)) _) (norm_nonneg _)

end Part

variable {p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop}
  {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
    MarkedDensity.RouteObs C G n × PendingFamily G C → ℂ}

/-- **The pullback of a test of the observables through the operation is a test** (Supplement
`prop:ensemble-operation`(ii), Core `lem:r-term`): it is Borel and bounded at each key, where the
factors of the boxes are Borel (`Label.IsBoxMeasurable`) at every small and old component of every
label. -/
theorem isKeyTest_obsKernel
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (hh : TermExpansion.IsKeyTest h) :
    TermExpansion.IsKeyTest (P.obsKernel hL 𝔫 s c 𝔱 p h) := by
  classical
  intro k
  choose B hB using fun a : k.1.Orientations
      (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ×
        k.1.SmallOldChoice P.toOperationParams
          (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ↦
    exists_norm_partObsKernel_le (hL := hL) (𝔫 := 𝔫) (s := s) (c := c) (𝔱 := 𝔱) a
      (hh (k.1.partKey hL k.2 a)).2
  refine ⟨Finset.measurable_fun_sum _ fun a _ ↦ ?_, ∑ a, |B a|, fun ω ↦
    norm_sum_le_of_le _ fun a _ ↦ ?_⟩
  · split_ifs
    · exact measurable_partObsKernel (H k.1) a (hh _).1
    · exact measurable_const
  · split_ifs
    · exact (hB a ω).trans (le_abs_self _)
    · simp

/-- If a test does not read the pending family, neither does its pullback through the operation
([WL] `sec:old-regions`). -/
theorem obsKernel_congr (hab : ∀ j ω a b, h j (ω, a) = h j (ω, b)) (j ω a' b') :
    P.obsKernel hL 𝔫 s c 𝔱 p h j (ω, a') = P.obsKernel hL 𝔫 s c 𝔱 p h j (ω, b') := by
  unfold obsKernel partObsKernel Label.partObs
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs
  · exact congrArg (_ * ·) (congrArg (Label.operationKernel _ P hL 𝔫 _ s _ _ · _)
      (funext fun σ ↦ hab _ _ _ _))
  · rfl

end Test

end ROperationParams

end CoreLean.WilsonLoop
