module

public import CoreLean.WilsonLoop.Proof.OperationLabelMass
public import CoreLean.WilsonLoop.Proof.RetainedOperationLaw
import CoreLean.WilsonLoop.Core.SecondClassDensitySmall
import CoreLean.WilsonLoop.Proof.FreshKernel

/-!
# The retained law of a run of the Core after an operation — Core `eq:r-exponentiation`

In a run of the Core the parts of the operation `𝐑` with one index are summed into one term (Core
`thm:r-operation`(iii), (iv), `eq:r-exponentiation`).  The concrete history of [WL]
`def:construction` keeps every part as a term.  This file shows that the operation keeps the
equality of the retained laws of the two (`MarkedDensity.SameRetainedLaw`), the operation half of an
induction over the orders.

On both sides the law after the operation is the image of the law before it under one map of tests,
`ParameterConstants.TubeSetting.operationKeyKernel`.  For the history this is
`retainedIntegral_markedHistory_succ`.  For the run of the Core it is derived here from the identity
of the operation for functions of the retained state.

## Main definitions

* `StepFrame.HasRetainedOperationIdentity`: the integral of a function of the retained state against
  a new term is the sum of its integrals against the parts with the index of the term.  It is a
  hypothesis of the results below.

## Main statements

* `StepFrame.IsOperationOf.key_termOfPart`: the key of the term of a part is the key of the part.
* `StepFrame.HasRetainedOperationIdentity.retainedIntegral_eq`: the law of the key and the retained
  state after the operation, through `ROperationParams.keyKernel`.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.operationKeyKernel_eq`: the operation of the run
  and that of the history have the same map of tests.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.sameRetainedLaw_succ`: equal retained laws of the
  fresh densities give equal retained laws after the operation.

## Implementation notes

* The main theorems ask for `HistoryRun.IsWL` and `HistoryRun.HasNumbersOf` and not for
  `IsHistoryCoreRun`, which contains laws stronger than those that the induction is to prove.
* Neither the normalisation of the laws of the boxes nor Core `lem:r-decomposition` is used.  The
  latter holds for functions of `V_n` only.

## References

* Core, `def:treated-components`, `def:r-operation`, `lem:r-term`, `lem:labels-separated`,
  `lem:operation-gluing`, `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`,
  `thm:inductive`.
* [WL] `def:construction`, `thm:densities`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace StepFrame

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

/-! ### The identity of the operation on the retained states -/

/-- **The identity of the operation for functions of the retained state** (Core
`thm:r-operation`(iii), (iv), `eq:r-exponentiation`, and the sentence on positivity in the proof of
`thm:inductive`: the measure of a term of `𝐑ϱ` on the fields of its label is the sum of the images
of the measures of the parts).  For every term of `ϱ'` and every bounded Borel function of the block
field, the live data and the outer variables on the outer bonds (`CoreTerm.retainedState`), the
integral against the term is the sum of the integrals against the parts of the operation on `ϱ` with
the index of the term.

It is `StepFrame.IsOperationOf.integral_eq` with a function of the retained state in place of one of
`V_n`.  The Core proves it, and `IsOperationOf` records it for functions of `V_n` only.  It does not
follow from `IsOperationOf`, whose new integrand is otherwise free, so it is a hypothesis where it
is used (upstream issue 112, item 9). -/
def HasRetainedOperationIdentity (Φ : StepFrame C G) (hL : 28 ≤ C.L) (op : ℕ → ROperationParams)
    (ν : LumpedNumbers) (ϱ ϱ' : IndexedDensity C G n hn) : Prop :=
  ∀ i' (g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ), Measurable g →
    (∃ b, ∀ σ, ‖g σ‖ ≤ b) →
    ∫ y, (ϱ'.density.term i').integrand y * g ((ϱ'.density.term i').retainedState y)
        ∂(ϱ'.density.term i').measure =
      ∑ᶠ q ∈ {q : (Φ.operationParts op hL ν ϱ).Index | operationIndex ϱ (op n) q = ϱ'.index i'},
        ∫ y, ((Φ.operationParts op hL ν ϱ).term q).integrand y *
          g (((Φ.operationParts op hL ν ϱ).term q).retainedState y)
          ∂((Φ.operationParts op hL ν ϱ).term q).measure

variable {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {ν : LumpedNumbers}
  {K : StepConsts G} {ϱ ϱ' : IndexedDensity C G n hn}

/-- The identity of the operation for the positive measures of the terms (Core
`eq:r-exponentiation`, the proof of `thm:inductive`), for positive densities. -/
theorem HasRetainedOperationIdentity.integral_weighted_eq
    (h : Φ.HasRetainedOperationIdentity hL op ν ϱ ϱ')
    (hϱ : ϱ.density.toDensityExpansion.IsPositive) (hϱ' : ϱ'.density.toDensityExpansion.IsPositive)
    (i' : ϱ'.density.Index)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ σ, ‖g σ‖ ≤ b) :
    ∫ y, g ((ϱ'.density.term i').retainedState y) ∂(ϱ'.density.term i').weighted =
      ∑ᶠ q ∈ {q : (Φ.operationParts op hL ν ϱ).Index | operationIndex ϱ (op n) q = ϱ'.index i'},
        ∫ y, g (((Φ.operationParts op hL ν ϱ).term q).retainedState y)
          ∂((Φ.operationParts op hL ν ϱ).term q).weighted := by
  have key {t : CoreTerm C G n} (ht : t.IsPositive) : ∫ y, g (t.retainedState y) ∂t.weighted =
      ∫ y, t.integrand y * g (t.retainedState y) ∂t.measure :=
    (ht.integral_weighted_eq_integral_mul _).trans
      (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))
  exact (key (hϱ' i')).trans ((h i' g hg hgb).trans (finsum_congr fun q ↦ finsum_congr fun _ ↦
    (key (ϱ.density.isPositive_rOperationMean _ _ _ _ _ _ _ hϱ q)).symm))

/-! ### The law after the operation -/

/-- **The key of the term of a part is the key of the part** (Core `lem:operation-gluing`, the proof
of `thm:r-operation`(iii), (iv)), a function of the key of the old term and of the choice
(`Label.partKey`), for a fresh density which is local with a width of at most that of the
operation. -/
theorem IsOperationOf.key_termOfPart (H : Φ.IsOperationOf hL K op ν ϱ ϱ') {w : ℕ}
    (hd : Φ.IsConstructed w ϱ) (hw : w ≤ (op n).width)
    (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark)
    (q : (Φ.operationParts op hL ν ϱ).Index) :
    ϱ'.toMarkedDensity.key (H.termOfPart q) =
      (ϱ.toMarkedDensity.key q.1).1.partKey hL (ϱ.toMarkedDensity.key q.1).2 q.2 :=
  Prod.ext (H.label_termOfPart hd hw hF q) (H.index_termOfPart q)

/-- **The law of the retained state of one part of the operation of a run** (Core `lem:r-term`,
`eq:r-term`, `thm:r-operation`(i), (v)) is the image of that of the old term under the kernel of the
part, with the weight of the orientations, for a density of the construction with separated labels
and where the factors of the boxes are Borel. -/
theorem integral_weighted_retainedState_operationParts {w : ℕ} (hd : Φ.IsConstructed w ϱ)
    (hsep : ∀ i, (ϱ.density.term i).label.Separated)
    (H : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld (op n).toOperationParams X →
        ∀ R, ℓ.IsBoxMeasurable (op n) X (Φ.c.stageNumbers Φ.s.g) R ν)
    (q : (Φ.operationParts op hL ν ϱ).Index)
    {g : GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ σ, ‖g σ‖ ≤ b) :
    ∫ y, g (((Φ.operationParts op hL ν ϱ).term q).retainedState y)
        ∂((Φ.operationParts op hL ν ϱ).term q).weighted =
      ∫ x, ((ϱ.density.term q.1).label.orientationWeight (ϱ.oldComponents (op n) q.1) : ℂ) *
          (ϱ.density.term q.1).label.operationKernel (op n) hL (Φ.c.stageNumbers Φ.s.g)
            q.2.1.extend ν q.2.2.choice q.2.2.treatsSmallOld g
            ((ϱ.density.term q.1).retainedState x)
        ∂(ϱ.density.term q.1).weighted :=
  CoreTerm.integral_weighted_retainedState_mulIntegrand_const (hd.isPositive q.1)
    (ϱ.density.isPositive_rOperationMean _ _ _ _ _ _ _ hd.isPositive q)
    (CoreTerm.integral_retainedState_rOperationCoreTerm_eq_operationKernel q.2.2.treatsSmallOld
      (hsep q.1) (hd.isStepDensity.integrable q.1) (fun X _ hX ↦ H _ X hX _) _ hg hgb)

/-- **The law of the key and the retained state after an operation of a run** (Core
`def:r-operation`, `lem:r-term`, `lem:operation-gluing`, `thm:r-operation`(i), (iii), (iv), (v),
`eq:r-exponentiation`) is the image of that before it under `ROperationParams.keyKernel`, if the
identity of the operation holds for functions of the retained state.  The density operated on is
fresh, local with a width of at most that of the operation, and has separated labels. -/
theorem HasRetainedOperationIdentity.retainedIntegral_eq
    (h : Φ.HasRetainedOperationIdentity hL op ν ϱ ϱ') (H : Φ.IsOperationOf hL K op ν ϱ ϱ')
    {w v : ℕ} (hd : Φ.IsConstructed w ϱ) (hd' : Φ.IsConstructed v ϱ') (hw : w ≤ (op n).width)
    (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark)
    (hsep : ∀ i, (ϱ.density.term i).label.Separated)
    (hB : ∀ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld (op n).toOperationParams X →
        ∀ R, ℓ.IsBoxMeasurable (op n) X (Φ.c.stageNumbers Φ.s.g) R ν)
    (p : Label C n × (C.HistorySlot n hn → Density.HistoryMark) → Prop)
    {f : Label C n × (C.HistorySlot n hn → Density.HistoryMark) →
      GField G (C.cellNum n) × Data G C.toScales × ScaleForms N C.size → ℂ}
    (hf : TermExpansion.IsKeyTest f) :
    ϱ'.toMarkedDensity.retainedIntegral p f =
      ϱ.toMarkedDensity.retainedIntegral (fun _ ↦ True)
        ((op n).keyKernel hL (Φ.c.stageNumbers Φ.s.g) ν p f) := by
  classical
  let _ : Fintype ϱ.density.Index := Fintype.ofFinite _
  let _ : Fintype ϱ'.density.Index := Fintype.ofFinite _
  let _ : Fintype ϱ.toMarkedDensity.density.Index := inferInstanceAs (Fintype ϱ.density.Index)
  let _ : Fintype ϱ'.toMarkedDensity.density.Index := inferInstanceAs (Fintype ϱ'.density.Index)
  let _ : Fintype (Φ.operationParts op hL ν ϱ).Index :=
    inferInstanceAs (Fintype (Σ i : ϱ.density.Index,
      (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op n) i) ×
        (ϱ.density.term i).label.SmallOldChoice (op n).toOperationParams
          (ϱ.oldComponents (op n) i)))
  -- the tested integral of a part, with the key of the part
  let J (q : (Φ.operationParts op hL ν ϱ).Index) : ℂ :=
    if p ((ϱ.toMarkedDensity.key q.1).1.partKey hL (ϱ.toMarkedDensity.key q.1).2 q.2) then
      ∫ y, f ((ϱ.toMarkedDensity.key q.1).1.partKey hL (ϱ.toMarkedDensity.key q.1).2 q.2)
          (((Φ.operationParts op hL ν ϱ).term q).retainedState y)
        ∂((Φ.operationParts op hL ν ϱ).term q).weighted
    else 0
  have hterm (i' : ϱ'.density.Index) : (if p (ϱ'.toMarkedDensity.key i') then
      ∫ y, f (ϱ'.toMarkedDensity.key i') ((ϱ'.density.term i').retainedState y)
        ∂(ϱ'.density.term i').weighted else 0) = ∑ q with H.termOfPart q = i', J q := by
    have hkey (q) (hq : q ∈ univ.filter (H.termOfPart · = i')) :=
      (congrArg ϱ'.toMarkedDensity.key (mem_filter.1 hq).2).symm.trans
        (H.key_termOfPart hd hw hF q)
    split_ifs with hp
    · rw [h.integral_weighted_eq hd.isPositive hd'.isPositive i' (hf _).1 (hf _).2,
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
      refine sum_congr (Finset.ext fun q ↦ ?_) fun q hq ↦ ?_
      · rw [Set.Finite.mem_toFinset, mem_filter_univ, H.termOfPart_eq_iff]
        exact eq_comm
      · have hk := hkey q hq
        rw [hk] at hp ⊢
        exact (ite_eq_left hp).symm
    · exact (sum_eq_zero fun q hq ↦ ite_eq_right (hkey q hq ▸ hp)).symm
  rw [MarkedDensity.retainedIntegral_eq_sum, MarkedDensity.retainedIntegral_keyKernel
    (ϱ.density.toDensityExpansion.toTermExpansion.mass_ne_top hd.totalMass_ne_top) hB p hf]
  calc _ = ∑ i', ∑ q with H.termOfPart q = i', J q := sum_congr rfl fun i' _ ↦ hterm i'
    _ = ∑ q, J q := sum_fiberwise _ _ _
    _ = ∑ i, ∑ a, J ⟨i, a⟩ := Fintype.sum_sigma _
    _ = _ := sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ ite_congr rfl
      (fun _ ↦ integral_weighted_retainedState_operationParts hd hsep hB ⟨i, a⟩
        (hf _).1 (hf _).2) fun _ ↦ rfl

/-- **The labels of the fresh densities of a run are separated** (Core `lem:labels-separated`), as
those of the densities after the operations (`Run.separated_after`). -/
theorem Run.separated_fresh {m : ℕ} {hm : m ≤ C.k} (𝓡 : Φ.Run op hL ν K m hm) {j : ℕ} (hj : j < m)
    (i : (𝓡.fresh j hj).density.Index) : ((𝓡.fresh j hj).density.term i).label.Separated := by
  obtain ⟨π, hπ, -⟩ := (𝓡.isStepOf j hj).exists_index
  obtain ⟨hLR, hl⟩ := (hπ i).exists_label_eq
  have hl' : ((𝓡.fresh j hj).density.term i).label = _ := hl
  exact hl' ▸ Label.step_separated _ hLR (𝓡.separated_after j hj.le _)

end StepFrame

/-! ### The run and the history -/

namespace DensityConstants

/-- The numbers of the stages depend on the numbers of the tests of the histories and on the
couplings only (Core `def:density`, `sec:preparatory`). -/
theorem stageNumbers_congr {C : CubeSystem} {c c' : DensityConstants C G}
    (h : c.historyTests = c'.historyTests) (g : ℕ → ℝ) : c.stageNumbers g = c'.stageNumbers g := by
  simp only [stageNumbers, h]

end DensityConstants

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {R : S.HistoryRun G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {K : DensityConstructionConstants}
  {O : ROperationConstants} {n : ℕ} {hn : n < S.k}

namespace HistoryRun

namespace IsWL

variable (h : R.IsWL x K O) (hN : R.HasNumbersOf 𝔇)
include h hN

/-- The stages of the operations have the same numbers in the run and in the history (Core
`def:density`, `def:history`; [WL] `def:construction`): the same tests, and the couplings of
`x`. -/
theorem stageNumbers_eq :
    R.Φ.c.stageNumbers R.Φ.s.g = 𝔇.c.stageNumbers (S.parameterSystem x).coupling := by
  rw [DensityConstants.stageNumbers_congr
    (congrArg HistoryNumbers.toHistoryTests hN.historyNumbers_eq), h.isFor.s_eq,
    funext (ParameterSystem.stepNumbers_g _ _)]

/-- The boxes have the same smallness in the run and in the history (Core `def:box-background`). -/
theorem smallness_eq : R.s₀.smallness = 𝔇.s :=
  h.boxSmallness_eq.symm.trans (congrArg HistoryNumbers.boxSmallness hN.historyNumbers_eq)

/-- **The operation of the run and that of the history have the same map of tests** (Core
`def:r-operation`, `eq:r-exponentiation`; [WL] `def:construction`): the parameters of the operation,
the numbers of the stages with the couplings, and the smallness of the boxes agree. -/
theorem operationKeyKernel_eq
    (p : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark) → Prop)
    (f : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark) → GField G (S.cubeSystem.cellNum (n + 1)) ×
        Data G S.cubeSystem.toScales × ScaleForms N S.cubeSystem.size → ℂ) :
    S.operationKeyKernel 𝔇 x hn p f =
      (R.op (n + 1)).keyKernel R.hL (R.Φ.c.stageNumbers R.Φ.s.g) R.s₀ p f := by
  rw [operationKeyKernel, h.stageNumbers_eq hN,
    h.op_eq.symm.trans (congrArg HistoryNumbers.op hN.historyNumbers_eq), h.smallness_eq hN]
  rfl

end IsWL

/-- **The law of the key and the retained state after the operation of the order `n + 1` of a run**
(Core `lem:r-term`, `eq:r-exponentiation`, `thm:r-operation`(i), (iii), (iv), (v)) is the image of
that of its fresh density under the map of tests of the history (`operationKeyKernel`), if the
operation has the identity for functions of the retained state. -/
theorem retainedIntegral_density_succ (hW : R.IsWL x K O) (hN : R.HasNumbersOf 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hnum : 𝔇.IsStepNumbers (S.parameterSystem x).coupling n)
    (hE2 : R.Φ.HasRetainedOperationIdentity R.hL R.op R.s₀ (R.run.fresh n hn)
      (R.density (n + 1) hn))
    (p : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark) → Prop)
    {f : Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark) → GField G (S.cubeSystem.cellNum (n + 1)) ×
        Data G S.cubeSystem.toScales × ScaleForms N S.cubeSystem.size → ℂ}
    (hf : TermExpansion.IsKeyTest f) :
    (R.density (n + 1) hn).toMarkedDensity.retainedIntegral p f =
      (R.run.fresh n hn).toMarkedDensity.retainedIntegral (fun _ ↦ True)
        (S.operationKeyKernel 𝔇 x hn p f) := by
  rw [hW.operationKeyKernel_eq hN]
  refine hE2.retainedIntegral_eq (R.run.isOperationOf n hn) (R.run.fresh_isConstructed n hn)
    (R.isConstructed (n + 1) hn) le_rfl (R.run.isStepOf n hn).isFresh_indexing
    (R.run.separated_fresh hn) ?_ p hf
  rw [hW.stageNumbers_eq hN,
    hW.op_eq.symm.trans (congrArg HistoryNumbers.op hN.historyNumbers_eq), hW.smallness_eq hN]
  exact fun _ _ hX r ↦ hop.hasCoreNumbers.isBoxMeasurable hnum.minimiserSetting hX _ r

variable (hW : R.IsWL x K O) (hN : R.HasNumbersOf 𝔇) (hR : S.IsRunData 𝔇)
  (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
  (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
  (hE2 : R.Φ.HasRetainedOperationIdentity R.hL R.op R.s₀ (R.run.fresh n hn) (R.density (n + 1) hn))
  (hfresh : (S.markedFresh 𝔇 β x n hn).SameRetainedLaw (R.run.fresh n hn).toMarkedDensity)
include hW hN hR hop hx hnum hE2 hfresh

/-- **The operation keeps the equality of the retained laws, if the history drops no term** (Core
`thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`, the induction in the proof of
`thm:inductive`).  That every term of `F_{n+1} T ϱ^h_n` has integrals over the old fields is assumed
here (expected from `thm:r-operation`(i)); `IsWL.sameRetainedLaw_succ` and
`IsWL.sameRetainedLaw_succ_of_not_isActive` derive it. -/
theorem IsWL.sameRetainedLaw_succ_of_hasROperationData
    (hD : 𝔇.HasROperationData (S.historyForm 𝔇 β x n hn.le) hn (S.historyMarks 𝔇 β x n hn.le)
      (historyCoeff β x n)) :
    (S.markedHistory 𝔇 β x (n + 1) hn).SameRetainedLaw (R.density (n + 1) hn).toMarkedDensity :=
  TermExpansion.SameKeyLaw.of_kernel hfresh (S.operationKeyKernel 𝔇 x hn)
    (fun _ _ hf ↦ isKeyTest_operationKeyKernel hop (hnum n le_rfl) hf)
    (fun _ _ hf ↦ retainedIntegral_markedHistory_succ_of_hasROperationData β hR hop hx hnum hD hf)
    fun p _ hf ↦ retainedIntegral_density_succ hW hN hop (hnum n le_rfl) hE2 p hf

/-- **The operation of the order `n + 1` keeps the equality of the retained laws of the history and
of the run** (Core `def:r-operation`, `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`,
the induction in the proof of `thm:inductive`; [WL] `thm:densities`): if the fresh densities of the
two have the same law of the key and the retained state, so have the densities after the operation.
No property of the densities of the history is asked.

Assumed for the run is the identity of the operation for functions of the retained state
(`StepFrame.HasRetainedOperationIdentity`), which the Core proves and the run records for functions
of `V_n` only.  That the history drops no term (`hasROperationData_historyDensity`) uses the
conditions `hroom` on the numbers, with which the masses of the integrals over the old fields do not
vanish; the Core does not state that clause. -/
theorem IsWL.sameRetainedLaw_succ [ConnectedSpace G.carrier] (hroom : S.IsStageRoomNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) :
    (S.markedHistory 𝔇 β x (n + 1) hn).SameRetainedLaw (R.density (n + 1) hn).toMarkedDensity :=
  hW.sameRetainedLaw_succ_of_hasROperationData hN hR hop hx hnum hE2 hfresh
    (S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg hn)

/-- **The same at an order at which the operation treats nothing** (Core `def:treated-components`),
for instance at every order up to `3` (`OperationParams.not_isActive_of_le_three`).  No term can be
dropped here, so the statement rests on no open result and needs no regularity of the histories.
The identity of the operation of the run is still assumed. -/
theorem IsWL.sameRetainedLaw_succ_of_not_isActive
    (ha : ¬ (𝔇.op (n + 1)).IsActive S.cubeSystem (n + 1)) :
    (S.markedHistory 𝔇 β x (n + 1) hn).SameRetainedLaw (R.density (n + 1) hn).toMarkedDensity :=
  hW.sameRetainedLaw_succ_of_hasROperationData hN hR hop hx hnum hE2 hfresh
    (S.hasROperationData_of_not_isActive 𝔇 β x hn ha)

omit hW hN hR hop hx hnum hE2 hfresh

@[deprecated (since := "2027-01-02")]
alias sameRetainedLaw_succ_of_hasROperationData := IsWL.sameRetainedLaw_succ_of_hasROperationData

@[deprecated (since := "2027-01-02")]
alias sameRetainedLaw_succ := IsWL.sameRetainedLaw_succ

@[deprecated (since := "2027-01-02")]
alias sameRetainedLaw_succ_of_not_isActive := IsWL.sameRetainedLaw_succ_of_not_isActive

end HistoryRun

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
