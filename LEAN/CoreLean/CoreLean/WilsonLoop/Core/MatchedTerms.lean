module

public import CoreLean.WilsonLoop.Core.FreeDataRegion
public import CoreLean.WilsonLoop.Core.InactiveOperation
public import CoreLean.WilsonLoop.Core.LabelShift
public import CoreLean.WilsonLoop.Core.OperationLift
public import CoreLean.WilsonLoop.Core.StepComponents
public import CoreLean.WilsonLoop.Core.StepLift
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# Matched terms of two runs: the labels and the marks at the shared scales

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `sec:matched-terms`) matches
a term of the density `ϱ^A_n` of run A with the term of `ϱ^B_{n+1}` of run B whose choices at the
extra step are trivial and whose choices at every shared scale `j ≥ 1` are those of the term of run
A (`S-def:matched-terms`(i)), and shows by induction over the orders that matched terms have the
same labels at the shared scales (`S-lem:matched-terms`): "the steps and the operations form the
labels from the choices by rules which read the grids, the depth, and the widths of the shared
scale, and the sets of the admissible choices are defined by the same rules".

The rules read, besides the label, the marks of the earlier steps and operations in the index of
a term (Core `def:local-density`), through the condition (iv) of `def:treated-components`.  This
file states the relation of two terms which the induction carries (`Density.AreMatched`: the labels
agree at the shared scales, run B has no large field at the extra step, and the marks agree at the
shared scales), and shows that the step and the operation keep it.

## Main definitions

* `Density.AreMatched 𝔥 𝔥' t t'`: the term `t` of a density of run A and the term `t'` of a density
  of run B are matched.
* `Label.SmallOldChoice.empty`: the choice of an operation which treats no component.

## Main statements

* `CubeSystem.MarksAgreeShifted.stepIndex`: the marks of a step keep the agreement.
* `Label.agreeShifted_top`: the labels without large fields agree at the shared scales.
* `Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty`: without large fields at the old order
  `h` no component is small and old (a small and old component meets `Z_h`,
  `Label.IsSmallOld.inter_Z_nonempty`); `Label.smallOldComponents_eq_empty_of_not_isActive`.
* `Label.SmallOldChoice.rLabel_eq_self`, `Label.operationIndex_of_eq_empty`: an operation which may
  treat no component keeps the label and the index; for the terms of `𝐑ϱ`,
  `Density.label_term_rCoreMeanOn_of_eq_empty`, `Density.rCoreMeanOnIndex_of_eq_empty`.
* `Label.AgreeShifted.exists_stepTermIndex`: **Supplement `S-lem:matched-terms` for a step**: the
  choices of the step of run A at a shared scale are choices of the step of run B, through the
  lifts of the grids (`Core/StepLift.lean`).
* `Label.AgreeShifted.exists_operation_of_isActive`: **Supplement `S-lem:matched-terms` for an
  active operation**, by the transport of the choices along the lifts of the cubes
  (`Core/OperationLift.lean`).
* `Density.areMatched_of_ord_eq_zero`, `Density.exists_label_term_stepOpt_eq_top`,
  `Density.exists_label_term_rCoreMeanOn_eq_top`: the terms of `ϱ^A_0` are matched with the term of
  `ϱ^B_1` of the trivial extra step.
* `Density.AreMatched.markedOldComponents_eq_empty`, `Density.AreMatched.rCoreMeanOn_of_eq_empty`:
  where the operation of run A is not active, neither operation treats a component of matched
  terms, and both keep them matched.
* `Density.exists_areMatched_stepOpt`, `Density.exists_areMatched_rCoreMeanOn`: the step and the
  operation keep matched terms.

## Implementation notes

* **Relations through the blocking.**  The grids of run B at the scale `j + 1` and those of run A
  at the scale `j` have the same numbers of cubes, but their index types are not the same by
  definition; the relations of the labels and of the marks are stated, as `Label.AgreeShifted` is,
  by the preimages of sets of sites under the blocking (`blockPreimage`).  The proofs transport the
  indices along the lifts of the grids (`CubeGrid.IsLift.cubeEquiv`).
* **The operation where that of run A is not active.**  Run A treats no component there.  Run B
  treats none either: if its operation is active at the next scale, its old order is `1`
  (`ParameterConstants.TubeSetting.IsShift.oldOrder_succ_eq_one`), and a label with no large field
  at the extra step has no small and old component then
  (`Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty`).
* **The extra step.**  A term of run B matched with a term of run A has `Z^B_1 = ∅`, so that the
  sets of its label at the scale `1` are those of the label without large fields; the step from
  the order `0` of run A and the step from the order `1` of run B both start from labels without
  large fields at their last scale.

## References

* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* Core `def:local-density`, `def:step-regions`, `def:treated-components`, `def:r-operation`,
  `thm:r-operation`(i).
* [WL] `sec:two-runs`, `lem:shared-parameters`, `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Slots and marks at the shared scales -/

namespace CubeSystem

variable {C C' : CubeSystem} {n : ℕ}

/-- **The marks of a step keep the agreement**, if the answers of the cubes of the new scale agree
(Core `def:local-density`; `Label.StepTermIndex.index`). -/
theorem MarksAgreeShifted.stepIndex {A : Type} {a₀ : A} (s : Density.StepMarks A a₀)
    {hk : n < C.k} {hk' : n + 1 < C'.k} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}
    {𝔥 : C.HistorySlot n hk.le → A} {𝔥' : C'.HistorySlot (n + 1) hk'.le → A}
    (h : MarksAgreeShifted 𝔥 𝔥') (p : ℓ.StepTermIndex hk) (p' : ℓ'.StepTermIndex hk')
    (hp : ∀ b b', (C'.s (n + 1 + 1) hk').sites b' =
      blockPreimage C.L C'.size ((C.s (n + 1) hk).sites b) → p'.answers b' = p.answers b) :
    MarksAgreeShifted (p.index s 𝔥) (p'.index s 𝔥') := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ ⟨hi, hs⟩
  induction i using Fin.lastCases with
  | last =>
    induction i' using Fin.lastCases with
    | last =>
      exact (p'.index_last s 𝔥' b').trans
        ((congrArg s.mark (hp b b' hs)).trans (p.index_last s 𝔥 b).symm)
    | cast i' => simp at hi; omega
  | cast i =>
    induction i' using Fin.lastCases with
    | last => simp at hi; omega
    | cast i' =>
      exact (p'.index_castSucc s 𝔥' ⟨i', b'⟩).trans
        ((h ⟨i, b⟩ ⟨i', b'⟩ ⟨by simpa using hi, hs⟩).trans (p.index_castSucc s 𝔥 ⟨i, b⟩).symm)

end CubeSystem

/-! ### The labels without large fields, and the extra step -/

namespace Label

variable {C C' : CubeSystem}

/-- **The labels without large fields agree at the shared scales.** -/
theorem agreeShifted_top {n : ℕ} {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} :
    (top C n hn).AgreeShifted (top C' (n + 1) hn') := by
  have hu : blockPreimage C.L C'.size (univ : Finset (Site C.size)) = univ :=
    eq_univ_of_forall fun _ ↦ mem_blockPreimage.2 (mem_univ _)
  refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun _ _ ↦ by simp, by simp⟩ <;>
  · simp only [top_Ω, top_Λ, Nat.add_le_add_iff_right]
    split_ifs <;> simp [hu]

/-- The step keeps the region of large fields at the scales other than its new one. -/
theorem step_Z_one {n : ℕ} {ℓ : Label C (n + 1)} {hk : n + 1 < C.k} (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1 + 1)) : (ℓ.step σ hLR).Z 1 = ℓ.Z 1 :=
  step_Z_of_ne σ hLR (by omega)

end Label

/-! ### Small and old components are old -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

/-- **Without large fields at the old order `h` no component is small and old**: a small and old
component meets `Z_h` (`IsSmallOld.inter_Z_nonempty`, Core `def:treated-components`(iii)). -/
theorem smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty (h : ℓ.Z (P.oldOrder n) = ∅) :
    ℓ.smallOldComponents P = ∅ :=
  eq_empty_of_forall_notMem fun X hX ↦ by
    simpa [h] using (mem_smallOldComponents.1 hX).inter_Z_nonempty le_rfl (P.oldOrder_le n)

/-- **At an order which is not active no component is small and old** (Core
`def:treated-components`, the last sentence; `AreSmallOld.eq_empty_of_not_isActive`). -/
theorem smallOldComponents_eq_empty_of_not_isActive (h : ¬P.IsActive C n) :
    ℓ.smallOldComponents P = ∅ :=
  eq_empty_of_forall_notMem fun _ hX ↦ h (mem_smallOldComponents.1 hX).isActive

/-- A label of the order `0` has no large fields. -/
theorem eq_top_of_ord_zero (ℓ : Label C 0) : ℓ = top C 0 ℓ.ord_le :=
  eq_top_iff.2 fun j hj ↦ by rw [Nat.le_zero.1 hj, ℓ.Λ_zero]

/-! ### The operation which treats no component -/

variable (P) in
/-- **The choice of an operation which treats no component** (Core `def:r-operation`(iv), the term
`𝒳 = ∅` of the sum over `𝒳 ⊆ S`), for any set `S` of the components which it may treat. -/
def SmallOldChoice.empty (S : Finset (Finset (C.pi n ℓ.ord_le).Idx)) : ℓ.SmallOldChoice P S where
  choice := .ofSmallOld P S ∅ ∅ (fun X hX ↦ absurd hX (notMem_empty X)) (empty_subset _)
    (empty_subset _)
  treatsSmallOld X hX := absurd hX (notMem_empty X)
  treatable_eq := rfl

instance {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} : Inhabited (ℓ.SmallOldChoice P S) :=
  ⟨SmallOldChoice.empty P S⟩

/-- **An operation which may treat no component keeps the label**
(`rLabel_eq_self_of_treated_eq_empty`). -/
theorem SmallOldChoice.rLabel_eq_self {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (hS : S = ∅)
    (ρ : ℓ.SmallOldChoice P S) (hLR : 27 < C.L * C.R n) : ℓ.rLabel ρ.choice hLR = ℓ :=
  rLabel_eq_self_of_treated_eq_empty (RChoice.treated_eq_empty (ρ.treatable_eq.trans hS)) hLR

/-- **An operation which may treat no component keeps the index** (`Label.operationIndex`). -/
theorem operationIndex_of_eq_empty {hn : n ≤ C.k} {A : Type} {a₀ : A}
    (m : Density.OperationMarks A a₀) (𝔥 : C.HistorySlot n hn → A)
    {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (hS : S = ∅)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) : ℓ.operationIndex m 𝔥 p = 𝔥 :=
  funext fun _ ↦ operationIndex_of_forall_not fun X hX ↦ absurd (hS ▸ hX) (notMem_empty X)

end Label

/-! ### The choices of the two runs at a shared scale -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

/-- **An index of run A and its lift have the same answers at corresponding cubes** of `𝗌_{n+1}`
and `𝗌_{n+2}`: the only cube of run B whose sites are the preimage of those of a cube of run A is
its lift (`CubeGrid.IsLift.sites_eq_blockPreimage_iff`, `StepTermIndex.answers_lift`). -/
theorem StepTermIndex.answers_lift_of_sites_eq (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ')
    (hZ : ℓ'.Z 1 = ∅) (hk : n < C.k) (hk' : n + 1 < C'.k) (p : ℓ.StepTermIndex hk) :
    ∀ b b', (C'.s (n + 1 + 1) hk').sites b' =
      blockPreimage C.L C'.size ((C.s (n + 1) hk).sites b) →
        (p.lift hC h hZ hk hk').answers b' = p.answers b := fun b _ hb ↦ by
  obtain rfl := ((hC.isLift_s (j := n + 1) hk hk').sites_eq_blockPreimage_iff).1 hb
  exact p.answers_lift hC h hZ hk hk' b

/-- **Supplement `S-lem:matched-terms` for a step**: the choices of the step of run A to the order
`n + 1` are choices of the step of run B to the order `n + 2`, at the same shared scale, for labels
which agree at the shared scales, run B without large fields at its extra step.  The step reads
the region `Z_n` of large fields and the grids `𝗋_{n+1}`, `𝗌_{n+1}`, `π_n` and the lattice
`T^{(n)}` of the shared scale (Core `def:step-regions`), whose lifts are those of run B
(`CubeGrid.IsLift`, `Core/GridLift.lean`); so the lift of an index of run A
(`Label.StepTermIndex.lift`) is an index of run B whose label agrees with that of run A, with the
same answers at the corresponding cubes of `𝗌_{n+1}` (`StepTermIndex.answers`). -/
theorem AgreeShifted.exists_stepTermIndex (hC : C.IsShift C')
    (h : ℓ.AgreeShifted ℓ') (hZ : ℓ'.Z 1 = ∅) {hk : n < C.k} {hk' : n + 1 < C'.k}
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (p : ℓ.StepTermIndex hk) :
    ∃ p' : ℓ'.StepTermIndex hk',
      (ℓ.step p.choice hLR).AgreeShifted (ℓ'.step p'.choice (hC.lt_eight_mul_L_mul_R_succ hLR)) ∧
      ∀ b b', (C'.s (n + 1 + 1) hk').sites b' =
        blockPreimage C.L C'.size ((C.s (n + 1) hk).sites b) → p'.answers b' = p.answers b :=
  ⟨p.lift hC h hZ hk hk', p.agreeShifted_step_lift hC h hZ hk hk' hLR _,
    p.answers_lift_of_sites_eq hC h hZ hk hk'⟩

/-- **Supplement `S-lem:matched-terms` for an operation at an active order**: for labels which agree
at the shared scales and indices which agree there, the choices of an operation of run A at an order
where it is active are choices of the operation with the same data of run B at the next order.  The
operation reads the components of `Z_n`, the grids `π_j`, `𝗋_j` of the scales `h ≤ j ≤ n` and the
depth and the width of the data (Core `def:treated-components`(i)–(iii), (v)), and the marks of the
earlier operations at these scales (the condition (iv)), which correspond in the two runs: the old
order of run B is `h + 1 ≥ 2`.  So the preimages of the small and old components of run A are those
of run B, and the preimages of the treated components `𝒳₁ ⊆ 𝒳`, with the orientations of run A,
form the preimage of the new label (Core, the new label after `lem:r-integrals`) and the new marks
of run A.  The choice of run B is the transport `Label.AgreeShifted.operationChoiceEquiv`
(`Core/OperationLift.lean`), a bijection: `exists_operation_of_isActive_of_succ` is the converse. -/
theorem AgreeShifted.exists_operation_of_isActive (hC : C.IsShift C')
    (h : ℓ.AgreeShifted ℓ') {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {A : Type}
    {a₀ : A} (m : Density.OperationMarks A a₀) {𝔥 : C.HistorySlot n hn → A}
    {𝔥' : C'.HistorySlot (n + 1) hn' → A} (h𝔥 : CubeSystem.MarksAgreeShifted 𝔥 𝔥')
    {P P' : OperationParams} (hP : P' = P) (ha : P.IsActive C n) (hLR : 27 < C.L * C.R n)
    (p : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
      ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥)) :
    ∃ p' : ℓ'.Orientations (ℓ'.markedOldComponents m P' 𝔥') ×
        ℓ'.SmallOldChoice P' (ℓ'.markedOldComponents m P' 𝔥'),
      (ℓ.rLabel p.2.choice hLR).AgreeShifted
          (ℓ'.rLabel p'.2.choice (hC.lt_L_mul_R_succ hLR)) ∧
        CubeSystem.MarksAgreeShifted (ℓ.operationIndex m 𝔥 p) (ℓ'.operationIndex m 𝔥' p') := by
  subst hP
  exact ⟨h.operationChoiceEquiv hC ha h𝔥 p,
    h.agreeShifted_rLabel_operationChoiceEquiv hC ha h𝔥 p hLR,
    h.marksAgreeShifted_operationIndex_operationChoiceEquiv hC ha h𝔥 p⟩

end Label

/-! ### Matched terms of two densities -/

namespace Density

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C C' : CubeSystem}
  {n : ℕ}

/-- **The invariant of the induction of Supplement `S-lem:matched-terms`** for the term `t` of a
density of run A of the order `n` and the term `t'` of a density of run B of the order `n + 1`:
their labels agree at the shared scales, the label of run B has no large field at the extra step,
and their indices `𝔥`, `𝔥'` (the marks of the earlier steps and operations, Core
`def:local-density`) agree at the shared scales.  The marks are what the condition (iv) of
`def:treated-components` reads of the history of a term.  It is what the induction over the orders
carries, not the equality of the choices of `S-def:matched-terms`(i): the terms of run B which it
produces are those whose choices are those of `t`, and the statement asks only for the agreement
which the conclusion of `S-lem:matched-terms` needs. -/
structure AreMatched {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)} {hn : n ≤ C.k}
    {hn' : n + 1 ≤ C'.k} (𝔥 : ϱ.TermMarks hn) (𝔥' : ϱ'.TermMarks hn') (t : ϱ.Index)
    (t' : ϱ'.Index) : Prop where
  /-- The labels agree at the shared scales `j ≥ 1`. -/
  agreeShifted : (ϱ.term t).label.AgreeShifted (ϱ'.term t').label
  /-- The label of run B has no large field at the extra step. -/
  Z_one : (ϱ'.term t').label.Z 1 = ∅
  /-- The indices agree at the shared scales. -/
  marks : CubeSystem.MarksAgreeShifted (𝔥 t) (𝔥' t')

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The terms of a density of the order `0` are matched with a term of run B without large
fields** (Supplement `S-def:matched-terms`(i): the trivial extra step). -/
theorem areMatched_of_ord_eq_zero {ϱ : Density C G 0} {ϱ' : Density C' G (0 + 1)} {h0 : 0 ≤ C.k}
    {h1 : 0 + 1 ≤ C'.k} (𝔥 : ϱ.TermMarks h0) (𝔥' : ϱ'.TermMarks h1) (t : ϱ.Index) {t' : ϱ'.Index}
    (ht' : (ϱ'.term t').label = Label.top C' (0 + 1) h1) : AreMatched 𝔥 𝔥' t t' where
  agreeShifted := by
    rw [ht', (ϱ.term t).label.eq_top_of_ord_zero]
    exact Label.agreeShifted_top
  Z_one := by rw [ht', Label.top_Z le_rfl]
  marks := CubeSystem.marksAgreeShifted_zero _ _

/-- **A step with data keeps a term without large fields**: the new term `(𝕋, ∅, 𝕋)` of a term
without large fields (`Label.univStepTermIndex`, `label_term_step_eq_top_iff`). -/
theorem exists_label_term_stepOpt_eq_top {ϱ : Density C G n} {hk : n < C.k}
    {c : DensityConstants C G} {σ : Option (ϱ.StepData c hk)} (hσ : σ.isSome) (a : ℝ)
    {t : ϱ.Index} (ht : (ϱ.term t).label = Label.top C n hk.le) :
    ∃ i, (((ϱ.stepOpt σ).mulFactor a).term i).label = Label.top C (n + 1) hk := by
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 hσ
  exact ⟨⟨t, Label.univStepTermIndex (Label.noLargeFields_iff_eq_top.2 ht)⟩,
    (label_term_step_eq_top_iff ϱ σ t _).2 ⟨ht, rfl⟩⟩

/-- **An operation which drops no term keeps a term without large fields**
(`label_term_rCoreMeanOn_of_eq_top`). -/
theorem exists_label_term_rCoreMeanOn_eq_top {ϱ : Density C G n} {hn : n ≤ C.k}
    {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index}
    (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
    (hJ : ∀ i, i ∈ J) {t : ϱ.Index} (ht : (ϱ.term t).label = Label.top C n hn) :
    ∃ p, ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label = Label.top C n hn :=
  ⟨⟨⟨t, hJ t⟩, fun _ ↦ 1, default⟩, label_term_rCoreMeanOn_of_eq_top D S hL 𝔫 s c 𝔱 ht _ _⟩

section Empty

variable {ϱ : Density C G n} {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
  {J : Set ϱ.Index} {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}
  {i : ϱ.Index}

/-- **An operation which may treat no component of a term keeps its label**
(`Label.SmallOldChoice.rLabel_eq_self`), whatever the orientations and the choices. -/
theorem label_term_rCoreMeanOn_of_eq_empty (hS : S i = ∅) (hi : i ∈ J)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term ⟨⟨i, hi⟩, p⟩).label = (ϱ.term i).label := by
  rw [HistoryIndexing.label_term_rCoreMeanOn, Label.SmallOldChoice.rLabel_eq_self hS]

/-- **An operation which may treat no component of a term keeps its index**
(`Label.operationIndex_of_eq_empty`), whatever the orientations and the choices. -/
theorem rCoreMeanOnIndex_of_eq_empty {hn : n ≤ C.k} {A : Type} {a₀ : A} {m : OperationMarks A a₀}
    {𝔥 : ϱ.Index → C.HistorySlot n hn → A} (hS : S i = ∅) (hi : i ∈ J)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)) :
    rCoreMeanOnIndex D S hL 𝔫 s c 𝔱 m 𝔥 ⟨⟨i, hi⟩, p⟩ = 𝔥 i :=
  Label.operationIndex_of_eq_empty m (𝔥 i) hS p

end Empty

/-- **Matched terms stay matched under operations which may treat no component of them**: the
operations keep their labels and their marks (`label_term_rCoreMeanOn_of_eq_empty`,
`rCoreMeanOnIndex_of_eq_empty`), whatever the orientations and the choices. -/
theorem AreMatched.rCoreMeanOn_of_eq_empty {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)}
    {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {𝔥 : ϱ.TermMarks hn} {𝔥' : ϱ'.TermMarks hn'}
    {i : ϱ.Index} {i' : ϱ'.Index} (hm : AreMatched 𝔥 𝔥' i i') {P P' : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {F' : ∀ i, (ϱ'.term i).ComponentForm}
    {J : Set ϱ.Index} {J' : Set ϱ'.Index} (D : ∀ i : J, (F i).ROperationData P)
    (D' : ∀ i : J', (F' i).ROperationData P') {S : ϱ.ComponentSets} {S' : ϱ'.ComponentSets}
    (hL : 28 ≤ C.L) (hL' : 28 ≤ C'.L) (𝔫 : StageNumbers C G) (𝔫' : StageNumbers C' G)
    (s s' : ℝ) (c : DensityConstants C G) (c' : DensityConstants C' G)
    (𝔱 : TransportRule G C.toScales) (𝔱' : TransportRule G C'.toScales) (hS : S i = ∅)
    (hS' : S' i' = ∅) (hi : i ∈ J) (hi' : i' ∈ J')
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))
    (p' : (ϱ'.term i').label.Orientations (S' i') ×
      (ϱ'.term i').label.SmallOldChoice P'.toOperationParams (S' i')) :
    AreMatched (rCoreMeanOnIndex D S hL 𝔫 s c 𝔱 .historyMark 𝔥)
      (rCoreMeanOnIndex D' S' hL' 𝔫' s' c' 𝔱' .historyMark 𝔥') ⟨⟨i, hi⟩, p⟩ ⟨⟨i', hi'⟩, p'⟩ where
  agreeShifted := by
    rw [label_term_rCoreMeanOn_of_eq_empty hS, label_term_rCoreMeanOn_of_eq_empty hS']
    exact hm.agreeShifted
  Z_one := by
    rw [label_term_rCoreMeanOn_of_eq_empty hS']
    exact hm.Z_one
  marks := by
    rw [rCoreMeanOnIndex_of_eq_empty hS, rCoreMeanOnIndex_of_eq_empty hS']
    exact hm.marks

omit [CompactSpace G.carrier] [NeZero N] in
/-- **Where the operation of run A is not active, neither operation may treat a component of
matched terms**: run A has no small and old component, and the operation of run B is either not
active or of the old order `1`, where a label without large fields at the extra step has none
(`Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty`). -/
theorem AreMatched.markedOldComponents_eq_empty {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)}
    {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {𝔥 : ϱ.TermMarks hn} {𝔥' : ϱ'.TermMarks hn'}
    {i : ϱ.Index} {i' : ϱ'.Index} (hm : AreMatched 𝔥 𝔥' i i') {P P' : ROperationParams}
    (hP' : ¬P.IsActive C n → P'.IsActive C' (n + 1) → P'.oldOrder (n + 1) = 1)
    (ha : ¬P.IsActive C n) :
    ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 i = ∅ ∧
      ϱ'.markedOldComponents .historyMark P'.toOperationParams 𝔥' i' = ∅ := by
  refine ⟨subset_empty.1 ((markedOldComponents_subset i).trans
    (Label.smallOldComponents_eq_empty_of_not_isActive ha).subset), ?_⟩
  refine subset_empty.1 ((markedOldComponents_subset i').trans (subset_empty.2 ?_))
  by_cases ha' : P'.IsActive C' (n + 1)
  · exact Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty
      (by rw [hP' ha ha']; exact hm.Z_one)
  · exact Label.smallOldComponents_eq_empty_of_not_isActive ha'

variable (hC : C.IsShift C')
include hC

/-- **The step keeps matched terms** (Supplement `S-lem:matched-terms`, the induction over the
orders): if every term of `ϱ` (run A, order `n`) is matched with a term of `ϱ'` (run B, order
`n + 1`), every term of `F T ϱ` is matched with a term of `F T ϱ'`, for step data of run B
(`Label.AgreeShifted.exists_stepTermIndex`).  The factors `F` do not change the labels. -/
theorem exists_areMatched_stepOpt {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)} {hk : n < C.k}
    {hk' : n + 1 < C'.k} {𝔥 : ϱ.TermMarks hk.le} {𝔥' : ϱ'.TermMarks hk'.le}
    (h : ∀ t, ∃ t', AreMatched 𝔥 𝔥' t t') {c : DensityConstants C G}
    {c' : DensityConstants C' G} (σ : Option (ϱ.StepData c hk))
    {σ' : Option (ϱ'.StepData c' hk')} (hσ' : σ'.isSome) (a a' : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) :
    ∃ i', AreMatched (stepOptIndex .historyMark 𝔥 a σ) (stepOptIndex .historyMark 𝔥' a' σ') i
      i' := by
  obtain ⟨σ', rfl⟩ := Option.isSome_iff_exists.1 hσ'
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t', ht'⟩ := h i.1
    obtain ⟨p', hp', hans⟩ := ht'.agreeShifted.exists_stepTermIndex hC ht'.Z_one
      (σ.setting i.1).hLR i.2
    exact ⟨⟨t', p'⟩, hp', (Label.step_Z_one p'.choice (σ'.setting t').hLR).trans ht'.Z_one,
      ht'.marks.stepIndex .historyMark i.2 p' hans⟩

/-- **The operation keeps matched terms** (Supplement `S-lem:matched-terms`, the induction over the
orders): if every term of `ϱ` (run A, order `n`) is matched with a term of `ϱ'` (run B, order
`n + 1`), every term of `𝐑ϱ` is matched with a term of `𝐑ϱ'`, for operations which act on the
small and old components with the condition (iv) (`markedOldComponents`) and which drop no term of
run B.  The data of the two operations are the same where that of run A is active
(`Label.AgreeShifted.exists_operation_of_isActive`); where it is not, neither operation may treat a
component (`AreMatched.markedOldComponents_eq_empty`), and both keep the labels and the marks
(`AreMatched.rCoreMeanOn_of_eq_empty`). -/
theorem exists_areMatched_rCoreMeanOn {ϱ : Density C G n} {ϱ' : Density C' G (n + 1)}
    {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {𝔥 : ϱ.TermMarks hn} {𝔥' : ϱ'.TermMarks hn'}
    (h : ∀ t, ∃ t', AreMatched 𝔥 𝔥' t t') {P P' : ROperationParams}
    (hP : P.IsActive C n → P'.toOperationParams = P.toOperationParams)
    (hP' : ¬P.IsActive C n → P'.IsActive C' (n + 1) → P'.oldOrder (n + 1) = 1)
    {F : ∀ i, (ϱ.term i).ComponentForm} {F' : ∀ i, (ϱ'.term i).ComponentForm}
    {J : Set ϱ.Index} {J' : Set ϱ'.Index} (D : ∀ i : J, (F i).ROperationData P)
    (D' : ∀ i : J', (F' i).ROperationData P') (hJ' : ∀ i, i ∈ J') (hL : 28 ≤ C.L)
    (hL' : 28 ≤ C'.L) (𝔫 : StageNumbers C G) (𝔫' : StageNumbers C' G) (s s' : ℝ)
    (c : DensityConstants C G) (c' : DensityConstants C' G) (𝔱 : TransportRule G C.toScales)
    (𝔱' : TransportRule G C'.toScales)
    (p : (rCoreMeanOn D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥) hL 𝔫 s c
      𝔱).Index) :
    ∃ p', AreMatched
      (rCoreMeanOnIndex D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥) hL 𝔫 s c 𝔱
        .historyMark 𝔥)
      (rCoreMeanOnIndex D' (ϱ'.markedOldComponents .historyMark P'.toOperationParams 𝔥') hL' 𝔫'
        s' c' 𝔱' .historyMark 𝔥') p p' := by
  obtain ⟨⟨i, hi⟩, r, ρ⟩ := p
  obtain ⟨i', hm⟩ := h i
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have hLR' := C'.lt_L_mul_R_of_le_L hL' (n + 1)
  by_cases ha : P.IsActive C n
  · obtain ⟨p', hp', hmk⟩ := hm.agreeShifted.exists_operation_of_isActive hC
      .historyMark hm.marks (hP ha) ha hLR (r, ρ)
    exact ⟨⟨⟨i', hJ' i'⟩, p'⟩, hp',
      subset_empty.1 ((Label.rLabel_Z_subset p'.2.choice hLR' 1).trans hm.Z_one.subset), hmk⟩
  obtain ⟨hS, hS'⟩ := hm.markedOldComponents_eq_empty hP' ha
  exact ⟨⟨⟨i', hJ' i'⟩, fun _ ↦ 1, default⟩, hm.rCoreMeanOn_of_eq_empty D D' hL hL' 𝔫 𝔫' s s' c
    c' 𝔱 𝔱' hS hS' hi _ (r, ρ) _⟩

end Density

end WilsonLoop

end CoreLean
