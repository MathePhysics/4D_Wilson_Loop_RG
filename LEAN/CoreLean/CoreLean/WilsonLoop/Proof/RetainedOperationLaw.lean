module

public import CoreLean.WilsonLoop.Proof.InactiveOperationLaw
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral
public import CoreLean.WilsonLoop.Proof.RawOperationLaw
public import CoreLean.WilsonLoop.Proof.RetainedState
import CoreLean.WilsonLoop.Proof.FreshKernel

/-!
# The law of the key and the retained state after an operation — Core `eq:r-exponentiation`

A part of the operation `𝐑` on a term of a density is given by the orientations of the components
which may be treated and by the sets `𝒳₁ ⊆ 𝒳` (Core `def:r-operation`).  Its key, the new label and
the retained marks, is a function of the key of the old term and of the choice, and the law of its
retained state is the image of that of the old term under a kernel which reads the same data
(`Label.operationKernel`).  This file sums over the parts: the law of the key and of the retained
state after the operation is the image of the law before it under one map of tests,
`ROperationParams.keyKernel`.

Applied to the densities `ϱ^h_n` of a history, this is the operation half of the comparison of the
retained laws of two runs, for the run which keeps every part as a term.  By
`TermExpansion.SameKeyLaw.of_kernel` it remains to show the same formula for the run in which the
parts with one key are summed, which is done in `Proof/RetainedOperationCore.lean`.

## Main definitions

* `Label.partKey`: the key of a part, from the key of the old term and the choice.
* `ROperationParams.keyKernel`: the sum over the parts with a selected key of the kernels of the
  parts, with the weight of the orientations.
* `MarkedDensity.rCoreMeanOn`: the operation on a density with retained marks.
* `ParameterConstants.TubeSetting.operationKeyKernel`: this map for the operation of the order
  `n + 1` on a history.

## Main statements

* `ROperationParams.isKeyTest_keyKernel`: the pullback of a test is a test.
* `MarkedDensity.key_rCoreMeanOn`: the key of a part is a function of the old key and the choice.
* `MarkedDensity.retainedIntegral_rCoreMeanOn`: the law of the key and of the retained state of
  `𝐑ϱ`; `MarkedDensity.retainedIntegral_rCoreMeanOn_eq_sum`: the same as a sum over the parts.
* `MarkedDensity.retainedIntegral_keyKernel`: the law of the pulled back tests as the same sum over
  the parts, for any density with marks.
* `MarkedDensity.sameRetainedLaw_cutOuter`: the cut of the record keeps the retained law.
* `ParameterConstants.TubeSetting.retainedIntegral_markedHistory_succ`: the law for `ϱ^h_{n+1}` from
  that of `F_{n+1} T ϱ^h_n`.
* `ParameterConstants.TubeSetting.retainedIntegral_markedHistory_succ_of_not_isActive`: the same at
  the orders at which nothing is treated, with no open input.

## Implementation notes

* An operation which may treat no component has one part, and the same formula holds.  No separate
  kernel is needed at these orders.
* The components which may be treated are read from the retained marks of the key
  (`Label.markedOldComponents`).  The run reads them from its own marks, and the two agree
  (`RunData.oldComponents_retainedMarks`).

## References

* Core, `def:treated-components`, `def:r-operation`, `lem:r-term`, `lem:r-integrals`,
  `lem:operation-gluing`, `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`,
  `thm:inductive`.
* [WL] `def:construction`, `thm:densities`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} {hn : n ≤ C.k}

/-! ### The key of a part -/

/-- **The key of a part of the operation** (Core `def:label`, `lem:operation-gluing`, the proof of
`thm:r-operation`(iii), (iv)): the new label and the retained marks (`Label.retainedMark`), for a
term with the label `ℓ` and the marks `𝔥` and a choice of the orientations and of `𝒳₁ ⊆ 𝒳`. -/
def Label.partKey (ℓ : Label C n) (hL : 28 ≤ C.L) (𝔥 : C.HistorySlot n hn → Density.HistoryMark)
    {P : OperationParams} {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (a : ℓ.Orientations S × ℓ.SmallOldChoice P S) :
    Label C n × (C.HistorySlot n hn → Density.HistoryMark) :=
  (ℓ.rLabel a.2.choice (C.lt_L_mul_R_of_le_L hL n), ℓ.retainedMark 𝔥 a)

variable [CompactSpace G.carrier]

/-! ### The sum of the kernels of the parts -/

namespace ROperationParams

variable {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
  {p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop}
  {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
    GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}

open scoped Classical in
/-- **The map of tests of the operation** (Core `def:r-operation`, `lem:r-term`,
`eq:r-exponentiation`): a test `h` of the new key and the new retained state, restricted to the keys
which satisfy `p`, is pulled back to the old key `k` and the old retained state `σ` as the sum over
the parts whose key satisfies `p` of the kernels of the parts (`Label.operationKernel`), with the
weight of the uniform average over the orientations.  The components which may be treated are those
which the label and the marks of `k` give (Core `def:treated-components`). -/
def keyKernel (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    (h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ)
    (k : Label C n × (C.HistorySlot n hn → Density.HistoryMark))
    (σ : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size) : ℂ :=
  ∑ a : k.1.Orientations (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ×
      k.1.SmallOldChoice P.toOperationParams
        (k.1.markedOldComponents .historyMark P.toOperationParams k.2),
    if p (k.1.partKey hL k.2 a) then
      (k.1.orientationWeight (k.1.markedOldComponents .historyMark P.toOperationParams k.2) : ℂ) *
        k.1.operationKernel P hL 𝔫 a.1.extend s a.2.choice a.2.treatsSmallOld
          (h (k.1.partKey hL k.2 a)) σ
    else 0

/-- **The pullback of a test of the new key and state is a test of the old ones** (Core
`lem:r-term`), where the factors of the boxes are Borel (`Label.IsBoxMeasurable`) at every small and
old component of every label. -/
theorem isKeyTest_keyKernel
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (hh : TermExpansion.IsKeyTest h) :
    TermExpansion.IsKeyTest (P.keyKernel hL 𝔫 s p h) := by
  classical
  intro k
  refine ⟨Finset.measurable_fun_sum _ fun a _ ↦ ?_, ?_⟩
  · split_ifs
    · exact (Label.measurable_operationKernel hL _ (fun X _ hX ↦ H k.1 X hX _)
        (hh _).1).const_mul _
    · exact measurable_const
  · choose B hB using fun a : k.1.Orientations
        (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ×
          k.1.SmallOldChoice P.toOperationParams
            (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ↦
      Label.exists_norm_operationKernel_le (𝔫 := 𝔫) (r := a.1.extend) (s := s) hL
        a.2.treatsSmallOld (hh (k.1.partKey hL k.2 a)).2
    refine ⟨∑ a, ‖(k.1.orientationWeight
      (k.1.markedOldComponents .historyMark P.toOperationParams k.2) : ℂ)‖ * B a,
      fun σ ↦ norm_sum_le_of_le _ fun a _ ↦ ?_⟩
    have hb := mul_le_mul_of_nonneg_left (hB a σ) (norm_nonneg (k.1.orientationWeight
      (k.1.markedOldComponents .historyMark P.toOperationParams k.2) : ℂ))
    split_ifs
    · rwa [norm_mul]
    · rw [norm_zero]
      exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hb

open scoped Classical in
/-- **The integral of the pullback of a test is the sum over the parts** of the integrals of their
kernels (Core `lem:r-term`), at the values of a measurable function against a finite measure. -/
theorem integral_keyKernel
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (hh : TermExpansion.IsKeyTest h)
    (k : Label C n × (C.HistorySlot n hn → Density.HistoryMark))
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size}
    (hf : Measurable f) :
    ∫ x, P.keyKernel hL 𝔫 s p h k (f x) ∂μ =
      ∑ a : k.1.Orientations (k.1.markedOldComponents .historyMark P.toOperationParams k.2) ×
          k.1.SmallOldChoice P.toOperationParams
            (k.1.markedOldComponents .historyMark P.toOperationParams k.2),
        if p (k.1.partKey hL k.2 a) then
          ∫ x, (k.1.orientationWeight
              (k.1.markedOldComponents .historyMark P.toOperationParams k.2) : ℂ) *
            k.1.operationKernel P hL 𝔫 a.1.extend s a.2.choice a.2.treatsSmallOld
              (h (k.1.partKey hL k.2 a)) (f x) ∂μ
        else 0 := by
  refine (integral_finsetSum _ fun a _ ↦ ?_).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
  · split_ifs
    · obtain ⟨B, hB⟩ := Label.exists_norm_operationKernel_le (𝔫 := 𝔫) (r := a.1.extend) (s := s) hL
        a.2.treatsSmallOld (hh (k.1.partKey hL k.2 a)).2
      exact (Integrable.of_bound ((Label.measurable_operationKernel hL _
        (fun X _ hX ↦ H k.1 X hX _) (hh _).1).comp hf).aestronglyMeasurable B
          (.of_forall fun _ ↦ hB _)).const_mul _
    · exact integrable_zero _ _ _
  · split_ifs
    · rfl
    · exact integral_zero _ _

end ROperationParams

/-! ### The law after the operation on a density -/

omit [CompactSpace G.carrier] in
/-- **The weight of the orientations in the law of a part** (Core `def:r-operation`(iv)): if the
integrals of a function `g` of the retained state of `u` are those of `K` for a positive term `t`,
then for the positive measures the term `u` with the constant factor `w` has those of `w K`. -/
theorem CoreTerm.integral_weighted_retainedState_mulIntegrand_const {t u : CoreTerm C G n} {w : ℂ}
    (ht : t.IsPositive) (hu : (u.mulIntegrand (fun _ ↦ w) measurable_const).IsPositive)
    {g K : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (h : ∫ y, u.integrand y * g (u.retainedState y) ∂u.measure =
      ∫ x, t.integrand x * K (t.retainedState x) ∂t.measure) :
    ∫ y, g ((u.mulIntegrand (fun _ ↦ w) measurable_const).retainedState y)
        ∂(u.mulIntegrand (fun _ ↦ w) measurable_const).weighted =
      ∫ x, w * K (t.retainedState x) ∂t.weighted := by
  rw [hu.integral_weighted_eq_integral_mul, integral_const_mul,
    ht.integral_weighted_eq_integral_mul]
  simp_rw [mul_comm _ (t.integrand _)]
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  exact ((mul_assoc _ _ _).symm.trans (mul_comm _ _)).trans (congrArg (_ * ·) (mul_comm _ _))

open scoped Classical in
/-- **The tested integral of the pullback of a test, as a sum over the parts** (Core
`def:r-operation`, `lem:r-term`): the terms of the density, and for each of them the orientations
and the sets `𝒳₁ ⊆ 𝒳` of the components which its marks give, for finitely many terms of finite
mass. -/
theorem MarkedDensity.retainedIntegral_keyKernel {d : MarkedDensity C G n hn} {P : ROperationParams}
    [Fintype d.density.Index] {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
    (hfin : ∀ i, (d.density.term i).mass ≠ ⊤)
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hh : TermExpansion.IsKeyTest h) :
    d.retainedIntegral (fun _ ↦ True) (P.keyKernel hL 𝔫 s p h) =
      ∑ i, ∑ a : (d.key i).1.Orientations
            ((d.key i).1.markedOldComponents .historyMark P.toOperationParams (d.key i).2) ×
          (d.key i).1.SmallOldChoice P.toOperationParams
            ((d.key i).1.markedOldComponents .historyMark P.toOperationParams (d.key i).2),
        if p ((d.key i).1.partKey hL (d.key i).2 a) then
          ∫ x, ((d.key i).1.orientationWeight
              ((d.key i).1.markedOldComponents .historyMark P.toOperationParams (d.key i).2) : ℂ) *
            (d.key i).1.operationKernel P hL 𝔫 a.1.extend s a.2.choice a.2.treatsSmallOld
              (h ((d.key i).1.partKey hL (d.key i).2 a)) ((d.density.term i).retainedState x)
            ∂(d.density.term i).weighted
        else 0 := by
  rw [retainedIntegral_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : IsFiniteMeasure (d.density.term i).weighted :=
    ExpansionTerm.isFiniteMeasure_weighted _ (hfin i)
  rw [ite_eq_left trivial]
  exact ROperationParams.integral_keyKernel H hh (d.key i) (d.density.term i).weighted
    (d.density.term i).measurable_retainedState

section Density

variable [NeZero N] {d : MarkedDensity C G n hn} {P : ROperationParams}
  {F : ∀ i, (d.density.term i).ComponentForm} {J : Set d.density.Index}

/-- **The operation on a density with retained marks** (Core `def:r-operation`,
`lem:operation-gluing`, the proof of `thm:r-operation`(iii), (iv)): the operation with the first
class integrated out (`Density.rCoreMeanOn`), one term for each part, with the retained marks of the
parts (`Density.retainedMark`).  Different parts may have the same key. -/
def MarkedDensity.rCoreMeanOn (d : MarkedDensity C G n hn)
    {F : ∀ i, (d.density.term i).ComponentForm} {J : Set d.density.Index}
    (D : ∀ i : J, (F i).ROperationData P) (S : d.density.ComponentSets) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) :
    MarkedDensity C G n hn :=
  ⟨Density.rCoreMeanOn D S hL 𝔫 s c 𝔱, fun q ↦ d.density.retainedMark hn d.marks P S q.1.1 q.2⟩

/-- **The key of a part is a function of the key of the old term and of the choice** (Core
`lem:operation-gluing`, `def:label`). -/
theorem MarkedDensity.key_rCoreMeanOn (D : ∀ i : J, (F i).ROperationData P)
    (S : d.density.ComponentSets) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (i : J)
    (a : (d.density.term i).label.Orientations (S i) ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    (d.rCoreMeanOn D S hL 𝔫 s c 𝔱).key ⟨i, a⟩ = (d.key i).1.partKey hL (d.key i).2 a :=
  rfl

variable {D : ∀ i : J, (F i).ROperationData P}
  {S : d.density.ComponentSets} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
  {c : DensityConstants C G} (hD : ∀ i : J, (D i).IsConstruction (S i) hL 𝔫 s)
  (hset : d.density.IsIntegratedOutSetting P S 𝔫 s c)
  (hF : ∀ i, (F i).ComponentLocal) (hFs : ∀ i, (F i).StateLocal)
  (hsep : ∀ i, (d.density.term i).label.Separated)
  (hA : ∀ i, (d.density.term i).HasLatticeRecord)
  (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
    ℓ.IsSmallOld P.toOperationParams X → ∀ R, ℓ.IsBoxMeasurable P X 𝔫 R s)
  (hpos : d.density.toDensityExpansion.IsPositive) (𝔱 : TransportRule G C.toScales)
include hD hset hF hFs hsep hA H hpos

/-- **The law of the retained state of one term of `𝐑ϱ`** (Core `lem:r-term`, `eq:r-term`,
`thm:r-operation`(i), (v)) is the image of that of the old term under the kernel of the part, with
the weight of the orientations, for the integrals of the construction and a positive fresh density
with local states, separated labels and lattice records. -/
theorem MarkedDensity.integral_weighted_retainedState_rCoreMeanOn (i : J)
    (a : (d.density.term i).label.Orientations (S i) ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams (S i))
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hg : Measurable g) (hgb : ∃ k, ∀ σ, ‖g σ‖ ≤ k) :
    ∫ y, g (((d.rCoreMeanOn D S hL 𝔫 s c 𝔱).density.term ⟨i, a⟩).retainedState y)
        ∂((d.rCoreMeanOn D S hL 𝔫 s c 𝔱).density.term ⟨i, a⟩).weighted =
      ∫ x, ((d.density.term i).label.orientationWeight (S i) : ℂ) *
          (d.density.term i).label.operationKernel P hL 𝔫 a.1.extend s a.2.choice
            a.2.treatsSmallOld g ((d.density.term i).retainedState x)
        ∂(d.density.term i).weighted :=
  CoreTerm.integral_weighted_retainedState_mulIntegrand_const (hpos i.1)
    (Density.isPositive_rCoreMeanOn D S hL 𝔫 s c 𝔱 hpos ⟨i, a⟩)
    ((hD i).integral_retainedState_rCoreTerm_eq_operationKernel a.2.treated_subset
      a.2.treatsSmallOld (hset i a.1) (hF i) (hFs i) (hsep i) (hA i)
      (fun X _ hX ↦ H _ X hX _) 𝔱 hg hgb)

open scoped Classical in
/-- **The tested integral of `𝐑ϱ` as a sum over the parts** (Core `def:r-operation`, `lem:r-term`,
`thm:r-operation`(i), (v)): the terms of the density, and for each of them the orientations and the
sets `𝒳₁ ⊆ 𝒳`, each part with the kernel of `Label.operationKernel`.  The sets of the components
which may be treated are arbitrary here. -/
theorem MarkedDensity.retainedIntegral_rCoreMeanOn_eq_sum [Fintype J]
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hh : TermExpansion.IsKeyTest h) :
    (d.rCoreMeanOn D S hL 𝔫 s c 𝔱).retainedIntegral p h =
      ∑ i : J, ∑ a : (d.density.term i).label.Orientations (S i) ×
          (d.density.term i).label.SmallOldChoice P.toOperationParams (S i),
        if p ((d.key i).1.partKey hL (d.key i).2 a) then
          ∫ x, ((d.density.term i).label.orientationWeight (S i) : ℂ) *
              (d.density.term i).label.operationKernel P hL 𝔫 a.1.extend s a.2.choice
                a.2.treatsSmallOld (h ((d.key i).1.partKey hL (d.key i).2 a))
                ((d.density.term i).retainedState x) ∂(d.density.term i).weighted
        else 0 := by
  let _ : Fintype (d.rCoreMeanOn D S hL 𝔫 s c 𝔱).density.Index :=
    inferInstanceAs (Fintype (Σ i : J, (d.density.term i).label.Orientations (S i) ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams (S i)))
  rw [retainedIntegral_eq_sum]
  refine (Fintype.sum_sigma (ι := J) (M := ℂ)
    (α := fun i ↦ (d.density.term i).label.Orientations (S i) ×
      (d.density.term i).label.SmallOldChoice P.toOperationParams (S i)) _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [key_rCoreMeanOn]
  exact ite_congr rfl (fun _ ↦ integral_weighted_retainedState_rCoreMeanOn hD hset hF hFs hsep hA H
    hpos 𝔱 i a (hh _).1 (hh _).2) fun _ ↦ rfl

/-- **The law of the key and the retained state after the operation** (Core `def:r-operation`,
`lem:r-term`, `lem:operation-gluing`, `thm:r-operation`(i), (iii), (iv), (v)) is the image of that
before it under `ROperationParams.keyKernel`: for every predicate `p` of the new keys and every test
`h`, for the integrals of the construction at every term of a positive fresh density with finitely
many terms, local states, separated labels and lattice records.  The components which the operation
may treat are those which the marks of the density give. -/
theorem MarkedDensity.retainedIntegral_rCoreMeanOn [Finite d.density.Index] (hJ : ∀ i, i ∈ J)
    (hS : S = d.density.markedOldComponents .historyMark P.toOperationParams d.marks)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    {h : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hh : TermExpansion.IsKeyTest h) :
    (d.rCoreMeanOn D S hL 𝔫 s c 𝔱).retainedIntegral p h =
      d.retainedIntegral (fun _ ↦ True) (P.keyKernel hL 𝔫 s p h) := by
  classical
  subst hS
  have := Fintype.ofFinite d.density.Index
  have := Fintype.ofFinite J
  rw [retainedIntegral_rCoreMeanOn_eq_sum hD hset hF hFs hsep hA H hpos 𝔱 p hh,
    retainedIntegral_keyKernel (fun i ↦ (hpos i).integrable_iff.1
      (hset i fun _ ↦ 1).integrable) H p hh]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hJ) _ _ fun i ↦ rfl

end Density

/-! ### The cut of the record -/

omit [CompactSpace G.carrier] in
/-- The cut of the record to the outer bonds keeps the retained state, which reads the record on
these bonds only (Core `thm:r-operation`(v)). -/
theorem CoreTerm.retainedState_cutOuter (t : CoreTerm C G n) (y : t.Field) :
    t.cutOuter.retainedState y = t.retainedState y :=
  Prod.ext rfl (Prod.ext rfl (t.label.outerFluct_outerFluct (t.fluct y)))

omit [CompactSpace G.carrier] in
/-- The cut of the record after an operation keeps the law of the key and the retained state (Core
`thm:r-operation`(v)). -/
theorem MarkedDensity.sameRetainedLaw_cutOuter (d : MarkedDensity C G n hn) :
    (MarkedDensity.mk d.density.cutOuter d.marks).SameRetainedLaw d :=
  (SameRetainedLaw.refl (s := d)).congr_obs
    (fun i y ↦ ((d.density.term i).retainedState_cutOuter y).symm) fun _ _ ↦ rfl

/-! ### The operations of a history -/

namespace ParameterConstants.TubeSetting

variable [NeZero N] {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The map of tests of the operation of the order `n + 1` on a history** (Core `thm:r-operation`,
`eq:r-exponentiation`; [WL] `def:construction`): `ROperationParams.keyKernel` for the operation
`𝔇.op (n + 1)`, the numbers of the stages at the couplings of the history, which are those of
`ϱ^h_n` (`coupling_historyDensity`), and the number `s` of the box backgrounds. -/
def operationKeyKernel {n : ℕ} (hn : n < S.k)
    (p : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark) → Prop)
    (h : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark) → GField G (S.cubeSystem.cellNum (n + 1)) ×
        Data G S.cubeSystem.toScales × ScaleForms N S.cubeSystem.size → ℂ) :
    Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn → Density.HistoryMark) →
      GField G (S.cubeSystem.cellNum (n + 1)) ×
        Data G S.cubeSystem.toScales × ScaleForms N S.cubeSystem.size → ℂ :=
  (𝔇.op (n + 1)).keyKernel 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling) 𝔇.s p h

variable {S 𝔇 x} {n : ℕ} {hn : n < S.k}
  {p : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
    Density.HistoryMark) → Prop}
  {h : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
    Density.HistoryMark) → GField G (S.cubeSystem.cellNum (n + 1)) ×
      Data G S.cubeSystem.toScales × ScaleForms N S.cubeSystem.size → ℂ}

/-- **The pullback of a test along the operation of a history is a test** (Core `lem:r-term`), for
the Core's numbers of the operation. -/
theorem isKeyTest_operationKeyKernel (hop : S.IsOperationNumbers 𝔇)
    (hnum : 𝔇.IsStepNumbers (S.parameterSystem x).coupling n) (hh : TermExpansion.IsKeyTest h) :
    TermExpansion.IsKeyTest (S.operationKeyKernel 𝔇 x hn p h) :=
  ROperationParams.isKeyTest_keyKernel (fun _ _ hX R ↦
    hop.hasCoreNumbers.isBoxMeasurable hnum.minimiserSetting hX _ R) hh

/-- **The law of the key and the retained state after an operation on a history, if no term is
dropped** (Core `def:r-operation`, `eq:r-exponentiation`, `thm:r-operation`(i), (iii), (iv), (v)):
for every predicate `p` of the new keys and every test `h`, the integral over the terms of
`ϱ^h_{n+1}` with a key in `p` is that over the terms of `F_{n+1} T ϱ^h_n` against the pullback of
`h`.  That every term of `F_{n+1} T ϱ^h_n` has integrals over the old fields is assumed here
(expected from `thm:r-operation`(i)); `retainedIntegral_markedHistory_succ` and
`retainedIntegral_markedHistory_succ_of_not_isActive` derive it. -/
theorem retainedIntegral_markedHistory_succ_of_hasROperationData (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hD : 𝔇.HasROperationData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n)) (hh : TermExpansion.IsKeyTest h) :
    (S.markedHistory 𝔇 β x (n + 1) hn).retainedIntegral p h =
      (S.markedFresh 𝔇 β x n hn).retainedIntegral (fun _ ↦ True)
        (S.operationKeyKernel 𝔇 x hn p h) := by
  have : Finite (S.markedFresh 𝔇 β x n hn).density.Index :=
    have := Density.instFiniteIndexStepOpt _
      (𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn)
    Density.instFiniteIndexMulFactor _ _
  have key := MarkedDensity.retainedIntegral_rCoreMeanOn (d := S.markedFresh 𝔇 β x n hn)
    (D := 𝔇.nextData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n))
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (S.isIntegratedOutSetting_fresh_historyDensity 𝔇 β x hR hop hx hn hnum)
    (𝔇.componentLocal_freshForm (S.componentLocal_historyForm 𝔇 β x n _) hn _)
    (𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n _) hn _)
    (fun i ↦ (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n _) _
      i).separated)
    (S.hasLatticeRecord_fresh_historyDensity 𝔇 β x n hn)
    (fun _ _ hX R ↦ hop.hasCoreNumbers.isBoxMeasurable (hnum n le_rfl).minimiserSetting hX _ R)
    (𝔇.isPositive_fresh (S.isPositive_historyDensity 𝔇 β x n hn.le) hn _) 𝔇.c.𝔱 hD
    (hR.oldComponents_retainedMarks _ _ hn _).symm p hh
  rw [operationKeyKernel, ← S.coupling_historyDensity 𝔇 β x n hn.le]
  -- the run cuts the record after the operation
  exact (MarkedDensity.sameRetainedLaw_iff.1
    (MarkedDensity.sameRetainedLaw_cutOuter _) p h hh).trans key

/-- **The law of the key and the retained state after the operation of the order `n + 1` on a
history** (Core `def:r-operation`, `lem:r-term`, `eq:r-exponentiation`, `thm:r-operation`(i), (iii),
(iv), (v); [WL] `def:construction`) is the image of that of `F_{n+1} T ϱ^h_n`, with its retained
marks, under `operationKeyKernel`, for a history of the tube with regular histories and the Core's
numbers.  Nothing is asked of the densities beyond this.

That no term is dropped by the operation is the theorem `hasROperationData_historyDensity`.  It
uses the conditions `hroom` on the numbers, with which the masses of the integrals over the old
fields do not vanish; the Core does not state that clause. -/
theorem retainedIntegral_markedHistory_succ [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hh : TermExpansion.IsKeyTest h) :
    (S.markedHistory 𝔇 β x (n + 1) hn).retainedIntegral p h =
      (S.markedFresh 𝔇 β x n hn).retainedIntegral (fun _ ↦ True)
        (S.operationKeyKernel 𝔇 x hn p h) :=
  retainedIntegral_markedHistory_succ_of_hasROperationData β hR hop hx hnum
    (S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg hn) hh

/-- **The same formula at an order at which the operation treats nothing** (Core
`def:treated-components`), for instance at every order up to `3`
(`OperationParams.not_isActive_of_le_three`).  Here no term can be dropped, and the formula rests on
no open statement and needs no regularity of the histories. -/
theorem retainedIntegral_markedHistory_succ_of_not_isActive (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (ha : ¬ (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1)) (hh : TermExpansion.IsKeyTest h) :
    (S.markedHistory 𝔇 β x (n + 1) hn).retainedIntegral p h =
      (S.markedFresh 𝔇 β x n hn).retainedIntegral (fun _ ↦ True)
        (S.operationKeyKernel 𝔇 x hn p h) :=
  retainedIntegral_markedHistory_succ_of_hasROperationData β hR hop hx hnum
    (S.hasROperationData_of_not_isActive 𝔇 β x hn ha) hh

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
