module

public import CoreLean.WilsonLoop.Core.MatchedTerms

/-!
# Matched terms of two runs, from run B back to run A — Supplement `S-lem:matched-terms`

Supplement `S-lem:matched-terms` (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`) says that
matching is a **bijection** between the terms of the density `ϱ^A_n` of run A and the terms of
`ϱ^B_{n+1}` of run B whose choices at the extra step (the shared scale `0`) are trivial.
`Core/MatchedTerms.lean` carries the induction from run A to run B (every term of run A is matched
with a term of run B).  This file carries it from run B to run A: the step and the operation of run
B at a shared scale are those of run A, read backwards.

* **The step.**  Every index of a new term of the step of run B at a shared scale is the lift of an
  index of run A (`Label.StepTermIndex.exists_lift_eq`): the three sets of an index of run B are
  lifts, since the regions of the step of run B are the lifts of those of run A
  (`Core/StepLift.lean`: `D₁`, `D₃`, `Ω(𝖯, 𝖰)`, the inner cubes and the cascade).
* **The operation.**  Where the operation of run A is active, the operations of the two runs have
  the same data and act on corresponding components
  (`Label.AgreeShifted.exists_operation_of_isActive_of_succ`, the twin of
  `Label.AgreeShifted.exists_operation_of_isActive`: both are the bijection
  `Label.AgreeShifted.operationChoiceEquiv` of `Core/OperationLift.lean`).  Where it is not,
  neither operation treats a component (`Density.AreMatched.rCoreMeanOn_of_eq_empty`).
* **The extra step.**  The choices of the extra step of a term of run B are trivial when the marks
  of its index at the slots of the first step are trivial (`CubeSystem.IsTrivialAtFirstStep`):
  the operations of the orders `≥ 2` do not write there, and a step keeps them.

## Main definitions

* `CubeSystem.IsTrivialAtFirstStep a₀ 𝔥`: the marks of an index at the slots of the first step are
  the trivial mark `a₀`.

## Main statements

* `Label.StepTermIndex.exists_lift_eq`: every index of a new term of run B is a lift.
* `Label.AgreeShifted.exists_stepTermIndex_of_succ`: **Supplement `S-lem:matched-terms` for a step,
  from run B to run A.**
* `Label.AgreeShifted.exists_operation_of_isActive_of_succ`: **Supplement `S-lem:matched-terms`
  for an active operation, from run B to run A**.
* `Density.exists_areMatched_stepOpt_of_succ`, `Density.exists_areMatched_rCoreMeanOn_of_succ`:
  the step and the operation keep matched terms, from run B to run A, for the terms of run B whose
  marks of the extra step are trivial.

## References

* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* Core `def:local-density`, `def:step-regions`, `def:treated-components`.
* [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The marks of the first step -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type}

/-- **The marks of the first step of an index are trivial** (Supplement `S-def:matched-terms`(i):
"the choices at the shared scale `0` are trivial", for run B): every slot `(0, □)` of the index,
`□` a cube of `𝗌_1`, has the trivial mark `a₀`. -/
def IsTrivialAtFirstStep (a₀ : A) (𝔥 : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, (q.1 : ℕ) = 0 → 𝔥 q = a₀

/-- **A step keeps the marks of the first step**, from the order `n + 1 ≥ 1` on: the slots of the
first step of the new index are those of the old one (`Label.StepTermIndex.index_castSucc`). -/
theorem IsTrivialAtFirstStep.of_stepIndex {a₀ : A} {hk : n + 1 < C.k} {ℓ : Label C (n + 1)}
    (p : ℓ.StepTermIndex hk) {b₀ : A} (s : Density.StepMarks A b₀)
    {𝔥 : C.HistorySlot (n + 1) hk.le → A} (h : IsTrivialAtFirstStep a₀ (p.index s 𝔥)) :
    IsTrivialAtFirstStep a₀ 𝔥 := fun q hq ↦
  (p.index_castSucc s 𝔥 q).symm.trans (h q.castSucc hq)

/-- **An operation of an order `n ≥ 2` keeps the marks of the first step**: it writes its marks at
the slots of the scale `n` only (`Label.operationIndex`). -/
theorem IsTrivialAtFirstStep.of_operationIndex {a₀ : A} {ℓ : Label C n} (hn2 : 2 ≤ n) {b₀ : A}
    (m : Density.OperationMarks A b₀) {P : OperationParams}
    {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    {𝔥 : C.HistorySlot n hn → A} (h : IsTrivialAtFirstStep a₀ (ℓ.operationIndex m 𝔥 p)) :
    IsTrivialAtFirstStep a₀ 𝔥 := fun q hq ↦
  (Label.operationIndex_of_forall_not fun _ _ hq' _ ↦ by omega).symm.trans (h q hq)

end CubeSystem

namespace OperationParams

/-- **The operation of the order `1` is not active**: its old order `1 - N` is `0`, the depth
`N` being at least `1` (Core `def:treated-components`: "if `h < 1` no component is small and
old"). -/
theorem not_isActive_one (P : OperationParams) (C : CubeSystem) : ¬P.IsActive C 1 := fun h ↦ by
  have := P.one_le_depth
  have := h.1
  unfold oldOrder at this
  omega

end OperationParams

/-! ### The indices of the step of run B are lifts -/

namespace CubeSystem

variable {C C' : CubeSystem} (hC : C.IsShift C') {n : ℕ} (hk : n < C.k) (hk' : n + 1 < C'.k)
include hC

/-- **Every region of the cascade of run B, for the lifts of `Ω` and `𝖱`, is the lift of a region of
the cascade of run A** (`def:step-regions`(vi)): its failing bonds are the transports of bonds of
run A (`IsShift.cascadeRegion_map`). -/
theorem IsShift.exists_map_eq_of_mem_cascadeRegions {Ω : Finset (C.r (n + 1) hk).Idx}
    {R : Finset (C.s (n + 1) hk).Idx} {Λ' : Finset (C'.r (n + 1 + 1) hk').Idx}
    (hΛ' : Λ' ∈ C'.cascadeRegions hk'
      (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding)
      (R.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding)) :
    ∃ Λ ∈ C.cascadeRegions hk Ω R,
      Λ.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding = Λ' := by
  obtain ⟨F', rfl⟩ := mem_cascadeRegions.1 hΛ'
  refine ⟨_, cascadeRegion_mem_cascadeRegions
    (F'.map (Site.bondCastEquiv (hC.cellNum_succ n).symm).symm.toEmbedding), ?_⟩
  rw [← hC.cascadeRegion_map hk hk', map_map]
  congr 1
  ext y
  simp

end CubeSystem

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

section Step

variable (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ') (hZ : ℓ'.Z 1 = ∅) (hk : n < C.k)
  (hk' : n + 1 < C'.k)
include hC h hZ

/-- **Every region `Ω_{n+2}` of the step of run B is the lift of a region `Ω_{n+1}` of run A**
(`def:step-regions`(i)–(iv)): its sets `𝖯` and `𝖰` are lifts, since `D₁` and `D₃` of run B are the
lifts of those of run A, and `Ω(𝖯, 𝖰)` commutes with the lifts (`AgreeShifted.newΩ_map`). -/
theorem AgreeShifted.exists_map_eq_of_mem_newRegions {Ω' : Finset (C'.r (n + 1 + 1) hk').Idx}
    (hΩ' : Ω' ∈ ℓ'.newRegions hk') :
    ∃ Ω ∈ ℓ.newRegions hk, Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding = Ω' := by
  have hs := hC.isLift_s (j := n + 1) hk hk'
  have hr := hC.isLift_r (j := n + 1) hk hk'
  obtain ⟨P', hP', Q', hQ', rfl⟩ := mem_newRegions.1 hΩ'
  rw [h.D₁_eq_map hC hZ hk hk', hs.refine_map hr] at hP'
  obtain ⟨P, hP, rfl⟩ := subset_map_iff.1 hP'
  rw [h.D₃_map hC hZ hk hk', hs.refine_map hr] at hQ'
  obtain ⟨Q, hQ, rfl⟩ := subset_map_iff.1 hQ'
  exact ⟨_, newΩ_mem_newRegions _ _ hP hQ, (h.newΩ_map hC hZ hk hk' P Q).symm⟩

/-- **Every index of a new term of the step of run B at a shared scale is the lift of an index of
run A** (Supplement `S-lem:matched-terms`, read backwards): the region `Ω_{n+2}`
(`AgreeShifted.exists_map_eq_of_mem_newRegions`), the set `𝖱` (`IsShift.innerCubes_map`) and the
region `Λ_{n+2}` (`IsShift.exists_map_eq_of_mem_cascadeRegions`) are lifts. -/
theorem StepTermIndex.exists_lift_eq (p' : ℓ'.StepTermIndex hk') :
    ∃ p : ℓ.StepTermIndex hk, p.lift hC h hZ hk hk' = p' := by
  obtain ⟨⟨Ω', hΩ'⟩, ⟨R', hR'⟩, ⟨Λ', hΛ'⟩⟩ := p'
  obtain ⟨Ω, hΩ, rfl⟩ := h.exists_map_eq_of_mem_newRegions hC hZ hk hk' hΩ'
  have hR'' : R' ⊆ (C.innerCubes hk Ω).map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding
    := by
    rw [← hC.innerCubes_map hk hk']
    exact mem_powerset.1 hR'
  obtain ⟨R, hR, rfl⟩ := subset_map_iff.1 hR''
  obtain ⟨Λ, hΛ, rfl⟩ := hC.exists_map_eq_of_mem_cascadeRegions hk hk' hΛ'
  exact ⟨⟨⟨Ω, hΩ⟩, ⟨R, mem_powerset.2 hR⟩, ⟨Λ, hΛ⟩⟩, rfl⟩

end Step

/-- **Supplement `S-lem:matched-terms` for a step, from run B to run A**: for labels which agree at
the shared scales, run B without large fields at its extra step, every choice of the step of run B
to the order `n + 2` is a choice of the step of run A to the order `n + 1`, at the same shared
scale: the index of run B is the lift of an index of run A (`StepTermIndex.exists_lift_eq`), whose
label agrees with it, with the same answers at the corresponding cubes of `𝗌_{n+1}`
(`StepTermIndex.agreeShifted_step_lift`, `StepTermIndex.answers_lift_of_sites_eq`). -/
theorem AgreeShifted.exists_stepTermIndex_of_succ (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ')
    (hZ : ℓ'.Z 1 = ∅) {hk : n < C.k} {hk' : n + 1 < C'.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
    (p' : ℓ'.StepTermIndex hk') :
    ∃ p : ℓ.StepTermIndex hk,
      (ℓ.step p.choice hLR).AgreeShifted (ℓ'.step p'.choice (hC.lt_eight_mul_L_mul_R_succ hLR)) ∧
      ∀ b b', (C'.s (n + 1 + 1) hk').sites b' =
        blockPreimage C.L C'.size ((C.s (n + 1) hk).sites b) → p'.answers b' = p.answers b := by
  obtain ⟨p, rfl⟩ := StepTermIndex.exists_lift_eq hC h hZ hk hk' p'
  exact ⟨p, p.agreeShifted_step_lift hC h hZ hk hk' hLR _,
    p.answers_lift_of_sites_eq hC h hZ hk hk'⟩

/-- **Supplement `S-lem:matched-terms` for an operation at an active order, from run B to run A**:
for labels which agree at the shared scales and indices which agree there, the choices of the
operation of run B at the order `n + 1` are choices of the operation with the same data of run A at
the order `n`, where that of run A is active.  The operation reads the components of `Z_n`, the
grids of the scales `h ≤ j ≤ n`, the depth and the width (Core `def:treated-components`(i)–(iii),
(v)) and the marks of the earlier operations at these scales (the condition (iv)), which correspond
in the two runs: the old order of run B is `h + 1 ≥ 2`.  So the small and old components of run B
are the lifts of those of run A, and the treated components `𝒳₁ ⊆ 𝒳` of run B, with their
orientations, are the lifts of components of run A which form the new label of run A and its marks:
the choice of run A is the preimage of that of run B under the bijection
`Label.AgreeShifted.operationChoiceEquiv` (`Core/OperationLift.lean`). -/
theorem AgreeShifted.exists_operation_of_isActive_of_succ (hC : C.IsShift C')
    (h : ℓ.AgreeShifted ℓ') {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {A : Type}
    {a₀ : A} (m : Density.OperationMarks A a₀) {𝔥 : C.HistorySlot n hn → A}
    {𝔥' : C'.HistorySlot (n + 1) hn' → A} (h𝔥 : CubeSystem.MarksAgreeShifted 𝔥 𝔥')
    {P P' : OperationParams} (hP : P' = P) (ha : P.IsActive C n) (hLR : 27 < C.L * C.R n)
    (p' : ℓ'.Orientations (ℓ'.markedOldComponents m P' 𝔥') ×
      ℓ'.SmallOldChoice P' (ℓ'.markedOldComponents m P' 𝔥')) :
    ∃ p : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
        ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥),
      (ℓ.rLabel p.2.choice hLR).AgreeShifted
          (ℓ'.rLabel p'.2.choice (hC.lt_L_mul_R_succ hLR)) ∧
        CubeSystem.MarksAgreeShifted (ℓ.operationIndex m 𝔥 p) (ℓ'.operationIndex m 𝔥' p') := by
  subst hP
  obtain ⟨p, rfl⟩ := (h.operationChoiceEquiv hC ha h𝔥).surjective p'
  exact ⟨p, h.agreeShifted_rLabel_operationChoiceEquiv hC ha h𝔥 p hLR,
    h.marksAgreeShifted_operationIndex_operationChoiceEquiv hC ha h𝔥 p⟩

end Label

/-! ### Matched terms of two densities, from run B to run A -/

namespace Density

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C C' : CubeSystem}
  {n : ℕ}

/-- **The terms of `𝐑 F T ϱ₀` whose first step is trivial carry the label without large fields**
(Supplement `S-def:matched-terms`(i): the trivial extra step of run B): the operation of the order
`1` is not active (`OperationParams.not_isActive_one`), so that the marks of the first step are the
answers of the step, which are trivial only at the index `(𝕋, ∅, 𝕋)` (`Label.newΛ_eq_univ_iff`),
and its label is the label without large fields (`label_term_step_eq_top_iff`). -/
theorem label_term_rCoreMeanOn_eq_top_of_isTrivialAtFirstStep {ϱ : Density C G 0} {hk : 0 < C.k}
    {c : DensityConstants C G} {σ : Option (ϱ.StepData c hk)} {a : ℝ} {𝔥 : ϱ.TermMarks hk.le}
    {P : ROperationParams} {F : ∀ i, (((ϱ.stepOpt σ).mulFactor a).term i).ComponentForm}
    {J : Set ((ϱ.stepOpt σ).mulFactor a).Index} (D : ∀ i : J, (F i).ROperationData P)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c' : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales)
    (p : (rCoreMeanOn D (((ϱ.stepOpt σ).mulFactor a).markedOldComponents .historyMark
      P.toOperationParams (stepOptIndex .historyMark 𝔥 a σ)) hL 𝔫 s c' 𝔱).Index)
    (hp : CubeSystem.IsTrivialAtFirstStep .trivial (rCoreMeanOnIndex D
      (((ϱ.stepOpt σ).mulFactor a).markedOldComponents .historyMark P.toOperationParams
        (stepOptIndex .historyMark 𝔥 a σ)) hL 𝔫 s c' 𝔱 .historyMark
          (stepOptIndex .historyMark 𝔥 a σ) p)) :
    ((rCoreMeanOn D (((ϱ.stepOpt σ).mulFactor a).markedOldComponents .historyMark
      P.toOperationParams (stepOptIndex .historyMark 𝔥 a σ)) hL 𝔫 s c' 𝔱).term p).label =
      Label.top C (0 + 1) hk := by
  obtain ⟨⟨i, hi⟩, r, ρ⟩ := p
  have hS : ((ϱ.stepOpt σ).mulFactor a).markedOldComponents .historyMark P.toOperationParams
      (stepOptIndex .historyMark 𝔥 a σ) i = ∅ :=
    subset_empty.1 ((markedOldComponents_subset i).trans
      (Label.smallOldComponents_eq_empty_of_not_isActive
        (P.toOperationParams.not_isActive_one C)).subset)
  rw [HistoryIndexing.label_term_rCoreMeanOn, Label.SmallOldChoice.rLabel_eq_self hS]
  simp only [rCoreMeanOnIndex, Label.operationIndex_of_eq_empty _ _ hS] at hp
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, q⟩ := i
    refine (label_term_step_eq_top_iff ϱ σ t q).2 ⟨(ϱ.term t).label.eq_top_of_ord_zero, ?_⟩
    refine eq_univ_of_forall fun Q ↦ ?_
    obtain ⟨b, rfl⟩ := CubeGrid.parent_surjective (C.s_side_dvd_r hk) Q
    have hb : (q.answers b).2.2 = true := congrArg (fun a : HistoryMark ↦ a.1.2.2)
      ((q.index_last .historyMark (𝔥 t) b).symm.trans (hp (.last hk b) rfl))
    simpa [Label.StepTermIndex.answers] using hb

variable (hC : C.IsShift C')
include hC

/-- **The step keeps matched terms, from run B to run A** (Supplement `S-lem:matched-terms`, the
induction over the orders): if every term of `ϱ'` (run B, order `n + 1`) whose extra step is trivial
is matched with a term of `ϱ` (run A, order `n`), every term of `F T ϱ'` whose extra step is trivial
is matched with a term of `F T ϱ`, for step data of run A
(`Label.AgreeShifted.exists_stepTermIndex_of_succ`).  The factors `F` do not change the labels. -/
theorem exists_areMatched_stepOpt_of_succ {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)}
    {hk : n < C.k} {hk' : n + 1 < C'.k} {𝔥 : ϱ.TermMarks hk.le} {𝔥' : ϱ'.TermMarks hk'.le}
    (h : ∀ t', CubeSystem.IsTrivialAtFirstStep .trivial (𝔥' t') → ∃ t, AreMatched 𝔥 𝔥' t t')
    {c : DensityConstants C G} {c' : DensityConstants C' G} {σ : Option (ϱ.StepData c hk)}
    (hσ : σ.isSome) (σ' : Option (ϱ'.StepData c' hk')) (a a' : ℝ)
    (i' : ((ϱ'.stepOpt σ').mulFactor a').Index)
    (hi' : CubeSystem.IsTrivialAtFirstStep .trivial (stepOptIndex .historyMark 𝔥' a' σ' i')) :
    ∃ i, AreMatched (stepOptIndex .historyMark 𝔥 a σ) (stepOptIndex .historyMark 𝔥' a' σ') i
      i' := by
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 hσ
  cases σ' with
  | none => exact i'.elim
  | some σ' =>
    obtain ⟨t, ht⟩ := h i'.1 (hi'.of_stepIndex i'.2 .historyMark)
    obtain ⟨p, hp, hans⟩ := ht.agreeShifted.exists_stepTermIndex_of_succ hC ht.Z_one
      (σ.setting t).hLR i'.2
    exact ⟨⟨t, p⟩, hp, (Label.step_Z_one i'.2.choice (σ'.setting i'.1).hLR).trans ht.Z_one,
      ht.marks.stepIndex .historyMark p i'.2 hans⟩

/-- **The operation keeps matched terms, from run B to run A** (Supplement `S-lem:matched-terms`,
the induction over the orders): if every term of `ϱ'` (run B, order `n + 1 ≥ 2`) whose extra step
is trivial is matched with a term of `ϱ` (run A, order `n`), every term of `𝐑ϱ'` whose extra step
is trivial is matched with a term of `𝐑ϱ`, for operations which act on the small and old components
with the condition (iv) and which drop no term of run A.  The data of the two operations are the
same where that of run A is active (`Label.AgreeShifted.exists_operation_of_isActive_of_succ`);
where it is not, neither treats a component (`AreMatched.rCoreMeanOn_of_eq_empty`). -/
theorem exists_areMatched_rCoreMeanOn_of_succ {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)}
    {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {𝔥 : ϱ.TermMarks hn} {𝔥' : ϱ'.TermMarks hn'}
    (h : ∀ t', CubeSystem.IsTrivialAtFirstStep .trivial (𝔥' t') → ∃ t, AreMatched 𝔥 𝔥' t t')
    (hn1 : 1 ≤ n) {P P' : ROperationParams}
    (hP : P.IsActive C n → P'.toOperationParams = P.toOperationParams)
    (hP' : ¬P.IsActive C n → P'.IsActive C' (n + 1) → P'.oldOrder (n + 1) = 1)
    {F : ∀ i, (ϱ.term i).ComponentForm} {F' : ∀ i, (ϱ'.term i).ComponentForm}
    {J : Set ϱ.Index} {J' : Set ϱ'.Index} (D : ∀ i : J, (F i).ROperationData P)
    (D' : ∀ i : J', (F' i).ROperationData P') (hJ : ∀ i, i ∈ J) (hL : 28 ≤ C.L)
    (hL' : 28 ≤ C'.L) (𝔫 : StageNumbers C G) (𝔫' : StageNumbers C' G) (s s' : ℝ)
    (c : DensityConstants C G) (c' : DensityConstants C' G) (𝔱 : TransportRule G C.toScales)
    (𝔱' : TransportRule G C'.toScales)
    (p' : (rCoreMeanOn D' (ϱ'.markedOldComponents .historyMark P'.toOperationParams 𝔥') hL' 𝔫'
      s' c' 𝔱').Index)
    (hp' : CubeSystem.IsTrivialAtFirstStep .trivial
      (rCoreMeanOnIndex D' (ϱ'.markedOldComponents .historyMark P'.toOperationParams 𝔥') hL' 𝔫'
        s' c' 𝔱' .historyMark 𝔥' p')) :
    ∃ p, AreMatched
      (rCoreMeanOnIndex D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥) hL 𝔫 s c 𝔱
        .historyMark 𝔥)
      (rCoreMeanOnIndex D' (ϱ'.markedOldComponents .historyMark P'.toOperationParams 𝔥') hL' 𝔫'
        s' c' 𝔱' .historyMark 𝔥') p p' := by
  obtain ⟨⟨i', hi'⟩, r', ρ'⟩ := p'
  obtain ⟨i, hm⟩ := h i' (hp'.of_operationIndex (by omega) .historyMark (r', ρ'))
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have hLR' := C'.lt_L_mul_R_of_le_L hL' (n + 1)
  by_cases ha : P.IsActive C n
  · obtain ⟨p, hp, hmk⟩ := hm.agreeShifted.exists_operation_of_isActive_of_succ hC
      .historyMark hm.marks (hP ha) ha hLR (r', ρ')
    exact ⟨⟨⟨i, hJ i⟩, p⟩, hp,
      subset_empty.1 ((Label.rLabel_Z_subset ρ'.choice hLR' 1).trans hm.Z_one.subset), hmk⟩
  obtain ⟨hS, hS'⟩ := hm.markedOldComponents_eq_empty hP' ha
  exact ⟨⟨⟨i, hJ i⟩, fun _ ↦ 1, default⟩, hm.rCoreMeanOn_of_eq_empty D D' hL hL' 𝔫 𝔫' s s' c c'
    𝔱 𝔱' hS hS' _ hi' _ (r', ρ')⟩

end Density

end WilsonLoop

end CoreLean
