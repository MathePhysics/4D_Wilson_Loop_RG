module

public import CoreLean.WilsonLoop.Core.UntreatedLineage
public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.MatchedDescent
public import CoreLean.WilsonLoop.Proof.OperationLabelMass
public import CoreLean.WilsonLoop.Proof.RetainedHistoryKey

/-!
# The matched terms of two Core runs

Supplement `lem:matched-terms` says that matching is a bijection between the terms of run A at the
order `n` and the terms of run B at the order `n + 1` whose extra step is trivial. This file proves
both existence statements for two sequences of densities of the Core (`StepFrame.Run`), by induction
over the orders. Every term of run B with a trivial extra step is matched with a term of run A, and
every term of run A is matched with such a term of run B.

## Main definitions

* `Label.recordedChoice`: a choice of an operation with the orientations which its index records.
* `OperationsAgreeShifted`: the operations of two runs act by the same rules at the shared scales.
* `StepFrame.PartsAgreeShifted`: two parts of the operations of the two runs correspond.

## Main statements

* `StepFrame.IsStepOf.exists_areMatched_left`, `StepFrame.IsStepOf.exists_areMatched_right`: a step
  keeps matched terms.
* `StepFrame.IsOperationOf.exists_areMatched_left`,
  `StepFrame.IsOperationOf.exists_areMatched_right`: an operation keeps matched terms.
* `StepFrame.Run.exists_areMatched_of_isTrivialAtFirstStep`: a term of run B with a trivial extra
  step has a partner in run A.
* `StepFrame.Run.exists_areMatched_isTrivialAtFirstStep`: a term of run A has a partner in run B
  with a trivial extra step.

## Implementation notes

The new terms come from `StepFrame.IsStepOf.exists_term` (every pair of an old term and marks of a
step has a new term) and `StepFrame.IsOperationOf.exists_term`. The transport of the marks between
the runs is that of `Core/StepLift.lean` and `Core/OperationLift.lean`. An operation of a Core run
has no components of the first class, and its index records the orientation of a treated component
only, so the transported choice is compared after this reduction.

The concrete history has the same two statements (`TubeSetting.IsShift.exists_areMatched_of_succ`,
`TubeSetting.IsShift.exists_areMatched_isTrivialAtFirstStep`). They are not used here: its terms are
not those of a Core run.

## References

Supplement `def:matched-terms`(i), `lem:matched-terms`; Core `lem:step-gluing`,
`lem:operation-gluing`, `def:treated-components`, `thm:r-operation`, `thm:inductive`; [WL]
`lem:shared-parameters`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open CubeSystem

/-! ### The recorded orientations of a choice -/

namespace Label

section Recorded

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

open Classical in
/-- **The choice with the orientations which the index of a term records** (Core
`lem:operation-gluing`): the orientation of a component of the second class is kept, the others are
replaced by `1`. -/
noncomputable def recordedChoice (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) :
    ℓ.Orientations S × ℓ.SmallOldChoice P S :=
  (fun X ↦ if X.1 ∈ p.2.choice.treated \ p.2.choice.first then p.1 X else 1, p.2)

/-- The recorded answers of a component depend on its answers only. -/
theorem operationAnswers_recordedChoice (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : operationAnswers (recordedChoice p) X =
      ((operationAnswers p X).1, (operationAnswers p X).2.1,
        if (operationAnswers p X).1 ∧ ¬(operationAnswers p X).2.1 then
          (operationAnswers p X).2.2 else 1) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  by_cases hX : X ∈ S
  · simp [recordedChoice, operationAnswers, Orientations.extend_of_mem _ hX]
  · simp [operationAnswers, Orientations.extend_of_notMem _ hX]

end Recorded

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

/-- **The choices of an active operation of the two runs correspond, with their recorded indices**
(Supplement `lem:matched-terms`): a bijection of the choices of run A with those of run B keeps the
absence of a first class, and corresponding choices form labels and recorded indices which agree at
the shared scales. -/
theorem AgreeShifted.exists_equiv_recordedChoice (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ')
    {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {A : Type} {a₀ : A} (m : Density.OperationMarks A a₀)
    {𝔥 : C.HistorySlot n hn → A} {𝔥' : C'.HistorySlot (n + 1) hn' → A}
    (h𝔥 : MarksAgreeShifted 𝔥 𝔥') {P P' : OperationParams} (hP : P' = P) (ha : P.IsActive C n) :
    ∃ e : ℓ.Orientations (ℓ.markedOldComponents m P 𝔥) ×
          ℓ.SmallOldChoice P (ℓ.markedOldComponents m P 𝔥) ≃
        ℓ'.Orientations (ℓ'.markedOldComponents m P' 𝔥') ×
          ℓ'.SmallOldChoice P' (ℓ'.markedOldComponents m P' 𝔥'),
      ∀ p, ((e p).2.choice.first = ∅ ↔ p.2.choice.first = ∅) ∧
        (∀ hLR hLR', (ℓ.rLabel p.2.choice hLR).AgreeShifted (ℓ'.rLabel (e p).2.choice hLR')) ∧
        MarksAgreeShifted (ℓ.operationIndex m 𝔥 (recordedChoice p))
          (ℓ'.operationIndex m 𝔥' (recordedChoice (e p))) := by
  subst hP
  refine ⟨h.operationChoiceEquiv hC ha h𝔥, fun p ↦ ⟨map_eq_empty,
    fun hLR _ ↦ h.agreeShifted_rLabel_operationChoiceEquiv hC ha h𝔥 p hLR, ?_⟩⟩
  exact h𝔥.operationIndex hC markedOldComponents_subset markedOldComponents_subset
    (h.markedOldComponents_eq_map hC ha h𝔥).symm _ _ fun X _ ↦
      by
        rw [operationAnswers_recordedChoice, operationAnswers_recordedChoice p]
        exact congrArg (fun o : Bool × Bool × SignedPerm (Fin 4) ↦
          (o.1, o.2.1, if o.1 ∧ ¬o.2.1 then o.2.2 else 1))
            (operationAnswers_operationChoiceCongr p X)

end Label

/-! ### The operations of the two runs -/

/-- **The operations of two runs act by the same rules at the shared scales** up to the order `n`
of run A ([WL] `lem:shared-parameters`(i); Core `def:treated-components`). Where the operation of
run A is active, that of run B at the next order has the same parameters. Where only that of run B
is active, its old order is `1`, the order of the extra step. -/
structure OperationsAgreeShifted (C C' : CubeSystem) (op op' : ℕ → ROperationParams) (n : ℕ) :
    Prop where
  /-- The parameters agree where the operation of run A is active. -/
  eq_of_isActive : ∀ j ≤ n, (op j).IsActive C j →
    (op' (j + 1)).toOperationParams = (op j).toOperationParams
  /-- Where only the operation of run B is active, its old order is that of the extra step. -/
  oldOrder_eq_one : ∀ j ≤ n, ¬(op j).IsActive C j → (op' (j + 1)).IsActive C' (j + 1) →
    (op' (j + 1)).oldOrder (j + 1) = 1

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C C' : CubeSystem}
  {Φ : StepFrame C G} {Φ' : StepFrame C' G} {n : ℕ}

/-! ### The step -/

section Step

variable {hk : n < C.k} {hk' : n + 1 < C'.k} {K K' : StepConsts G} {a a' : ℝ}
  {ϱ : IndexedDensity C G n hk.le} {ϱ₁ : IndexedDensity C G (n + 1) hk}
  {ϱ' : IndexedDensity C' G (n + 1) hk'.le} {ϱ₁' : IndexedDensity C' G (n + 1 + 1) hk'}
  (H : Φ.IsStepOf hk K a ϱ ϱ₁) (H' : Φ'.IsStepOf hk' K' a' ϱ' ϱ₁')
include H H'

/-- New terms of a step with matched old terms and the same marks are matched (Supplement
`lem:matched-terms`, Core `lem:step-gluing`). -/
theorem IsStepOf.areMatched_of_origin {i : ϱ₁.density.Index} {i' : ϱ₁'.density.Index}
    (hm : Density.AreMatched ϱ.index ϱ'.index (H.origin i).1 (H'.origin i').1)
    (hl : ∀ hLR hLR', ((ϱ.density.term (H.origin i).1).label.step
      (H.origin i).2.choice hLR).AgreeShifted
        ((ϱ'.density.term (H'.origin i').1).label.step (H'.origin i').2.choice hLR'))
    (ha : ∀ b b', (C'.s (n + 1 + 1) hk').sites b' =
      blockPreimage C.L C'.size ((C.s (n + 1) hk).sites b) →
        (H'.origin i').2.answers b' = (H.origin i).2.answers b) :
    Density.AreMatched ϱ₁.index ϱ₁'.index i i' := by
  obtain ⟨hLR, he⟩ := H.exists_label_eq i
  obtain ⟨hLR', he'⟩ := H'.exists_label_eq i'
  refine ⟨?_, ?_, ?_⟩
  · rw [he, he']
    exact hl hLR hLR'
  · rw [he', Label.step_Z_one]
    exact hm.Z_one
  · rw [H.exists_index.choose_spec.2.1 i, H'.exists_index.choose_spec.2.1 i']
    exact hm.marks.stepIndex .historyMark (H.origin i).2 (H'.origin i').2 ha

/-- **A new term of run B whose old term has a partner has a partner** (Supplement
`lem:matched-terms`, Core `lem:step-gluing`): the marks of run B at a shared scale are marks of the
step of run A, and the old term of run A with these marks has a new term
(`StepFrame.IsStepOf.exists_term`). -/
theorem IsStepOf.exists_areMatched_left (hC : C.IsShift C') (hL : 28 ≤ C.L)
    (i' : ϱ₁'.density.Index) {t : ϱ.density.Index}
    (hm : Density.AreMatched ϱ.index ϱ'.index t (H'.origin i').1) :
    ∃ i, Density.AreMatched ϱ₁.index ϱ₁'.index i i' := by
  have hLR : 27 < 8 * C.L * C.R (n + 1) := by
    have := C.lt_L_mul_R_of_le_L hL (n + 1)
    rw [mul_assoc]
    omega
  obtain ⟨p, hp, hans⟩ := hm.agreeShifted.exists_stepTermIndex_of_succ hC hm.Z_one hLR
    (H'.origin i').2
  obtain ⟨i, hi, -⟩ := H.exists_term ⟨t, p⟩
  exact ⟨i, H.areMatched_of_origin H' (by rw [hi]; exact hm) (by rw [hi]; exact fun _ _ ↦ hp)
    (by rw [hi]; exact hans)⟩

/-- **A new term of run A whose old term has a partner has a partner** (Supplement
`lem:matched-terms`, Core `lem:step-gluing`), which is formed from that partner. -/
theorem IsStepOf.exists_areMatched_right (hC : C.IsShift C') (hL : 28 ≤ C.L)
    (i : ϱ₁.density.Index) {t' : ϱ'.density.Index}
    (hm : Density.AreMatched ϱ.index ϱ'.index (H.origin i).1 t') :
    ∃ i', (H'.origin i').1 = t' ∧ Density.AreMatched ϱ₁.index ϱ₁'.index i i' := by
  have hLR : 27 < 8 * C.L * C.R (n + 1) := by
    have := C.lt_L_mul_R_of_le_L hL (n + 1)
    rw [mul_assoc]
    omega
  obtain ⟨p', hp', hans⟩ := hm.agreeShifted.exists_stepTermIndex hC hm.Z_one hLR (H.origin i).2
  obtain ⟨i', hi', -⟩ := H'.exists_term ⟨t', p'⟩
  exact ⟨i', by rw [hi'], H.areMatched_of_origin H' (by rw [hi']; exact hm)
    (by rw [hi']; exact fun _ _ ↦ hp') (by rw [hi']; exact hans)⟩

end Step

/-! ### The operation -/

/-- **A part of an operation** (Core `lem:operation-gluing`): a term of the density with the
orientations and the choice of its treated components. -/
abbrev OperationPart {hn : n ≤ C.k} (ϱ : IndexedDensity C G n hn) (P : ROperationParams) : Type :=
  Σ t, (ϱ.density.term t).label.Orientations (ϱ.oldComponents P t) ×
    (ϱ.density.term t).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P t)

/-- **Two parts without a first class correspond** (Supplement `def:matched-terms`(i)): their terms
are matched, and the labels and the indices which they form agree at the shared scales. -/
structure PartsAgreeShifted {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {ϱ : IndexedDensity C G n hn}
    {ϱ' : IndexedDensity C' G (n + 1) hn'} {P P' : ROperationParams} (p : OperationPart ϱ P)
    (p' : OperationPart ϱ' P') : Prop where
  /-- The terms of the parts are matched. -/
  areMatched : Density.AreMatched ϱ.index ϱ'.index p.1 p'.1
  /-- The part of run A has no first class. -/
  first_left : p.2.2.choice.first = ∅
  /-- The part of run B has no first class. -/
  first_right : p'.2.2.choice.first = ∅
  /-- The new labels agree at the shared scales. -/
  label : ∀ hLR hLR', ((ϱ.density.term p.1).label.rLabel p.2.2.choice hLR).AgreeShifted
    ((ϱ'.density.term p'.1).label.rLabel p'.2.2.choice hLR')
  /-- The new indices agree at the shared scales. -/
  marks : MarksAgreeShifted (operationIndex ϱ P p) (operationIndex ϱ' P' p')

section Parts

variable {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {ϱ : IndexedDensity C G n hn}
  {ϱ' : IndexedDensity C' G (n + 1) hn'} {op op' : ℕ → ROperationParams} {m : ℕ}
  (ho : OperationsAgreeShifted C C' op op' m) (hm : n ≤ m)
include ho hm

/-- Where the operation of run A is not active, all parts without a first class of two matched terms
correspond: there is no component to treat (Core `def:treated-components`). -/
theorem partsAgreeShifted_of_not_isActive (ha : ¬(op n).IsActive C n)
    {p : OperationPart ϱ (op n)} {p' : OperationPart ϱ' (op' (n + 1))}
    (h : Density.AreMatched ϱ.index ϱ'.index p.1 p'.1) (hp : p.2.2.choice.first = ∅)
    (hp' : p'.2.2.choice.first = ∅) : PartsAgreeShifted p p' := by
  obtain ⟨hS, hS'⟩ : ϱ.oldComponents (op n) p.1 = ∅ ∧ ϱ'.oldComponents (op' (n + 1)) p'.1 = ∅ :=
    h.markedOldComponents_eq_empty (ho.oldOrder_eq_one n hm) ha
  refine ⟨h, hp, hp', fun hLR hLR' ↦ ?_, ?_⟩
  · rw [p.2.2.rLabel_eq_self hS, p'.2.2.rLabel_eq_self hS']
    exact h.agreeShifted
  · rw [operationIndex_of_first_eq_empty hp, operationIndex_of_first_eq_empty hp',
      Label.operationIndex_of_eq_empty _ _ hS, Label.operationIndex_of_eq_empty _ _ hS']
    exact h.marks

/-- **A part of run A without a first class has a corresponding part** at every partner of its term
(Supplement `lem:matched-terms`). -/
theorem exists_partsAgreeShifted_right (hC : C.IsShift C')
    (p : OperationPart ϱ (op n)) (hp : p.2.2.choice.first = ∅) {t' : ϱ'.density.Index}
    (h : Density.AreMatched ϱ.index ϱ'.index p.1 t') :
    ∃ p' : OperationPart ϱ' (op' (n + 1)), p'.1 = t' ∧ PartsAgreeShifted p p' := by
  by_cases ha : (op n).IsActive C n
  · obtain ⟨e, he⟩ := h.agreeShifted.exists_equiv_recordedChoice hC .historyMark h.marks
      (ho.eq_of_isActive n hm ha) ha
    have hf := (he p.2).1.2 hp
    refine ⟨⟨t', e p.2⟩, rfl, h, hp, hf, fun hLR hLR' ↦ (he p.2).2.1 hLR hLR', ?_⟩
    rw [operationIndex_of_first_eq_empty hp,
      operationIndex_of_first_eq_empty (p := ⟨t', e p.2⟩) hf]
    exact (he p.2).2.2
  · exact ⟨⟨t', fun _ ↦ 1, default⟩, rfl,
      partsAgreeShifted_of_not_isActive ho hm ha h hp rfl⟩

/-- **A part of run B without a first class has a corresponding part** at every partner of its term
(Supplement `lem:matched-terms`). -/
theorem exists_partsAgreeShifted_left (hC : C.IsShift C')
    (p' : OperationPart ϱ' (op' (n + 1))) (hp' : p'.2.2.choice.first = ∅) {t : ϱ.density.Index}
    (h : Density.AreMatched ϱ.index ϱ'.index t p'.1) :
    ∃ p : OperationPart ϱ (op n), p.1 = t ∧ PartsAgreeShifted p p' := by
  by_cases ha : (op n).IsActive C n
  · obtain ⟨e, he⟩ := h.agreeShifted.exists_equiv_recordedChoice hC .historyMark h.marks
      (ho.eq_of_isActive n hm ha) ha
    obtain ⟨p, hep⟩ := e.surjective p'.2
    obtain ⟨hf, hl, hi⟩ := he p
    rw [hep] at hf hl hi
    refine ⟨⟨t, p⟩, rfl, h, hf.1 hp', hp', hl, ?_⟩
    rw [operationIndex_of_first_eq_empty hp',
      operationIndex_of_first_eq_empty (p := ⟨t, p⟩) (hf.1 hp')]
    exact hi
  · exact ⟨⟨t, fun _ ↦ 1, default⟩, rfl,
      partsAgreeShifted_of_not_isActive ho hm ha h rfl hp'⟩

end Parts

section Operation

variable {hn : n ≤ C.k} {hn' : n + 1 ≤ C'.k} {hL : 28 ≤ C.L} {hL' : 28 ≤ C'.L}
  {K K' : StepConsts G} {op op' : ℕ → ROperationParams} {s₀ s₀' : LumpedNumbers}
  {ϱ ϱ₁ : IndexedDensity C G n hn} {ϱ' ϱ₁' : IndexedDensity C' G (n + 1) hn'} {m : ℕ}

/-- **The new term of a part of an operation**, with its index and its label (Core
`lem:operation-gluing`, `thm:r-operation`(i)). -/
theorem IsOperationOf.exists_term_label (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ₁)
    (hd : Φ.IsConstructed (op n).width ϱ)
    (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark) (p : OperationPart ϱ (op n)) :
    ∃ i, ϱ₁.index i = operationIndex ϱ (op n) p ∧ (ϱ₁.density.term i).label =
      (ϱ.density.term p.1).label.rLabel p.2.2.choice (C.lt_L_mul_R_of_le_L hL n) :=
  ⟨H.termOfPart p, H.index_termOfPart p, H.label_termOfPart hd le_rfl hF p⟩

omit [NeZero N] in
/-- New terms with the indices and the labels of corresponding parts are matched (Supplement
`lem:matched-terms`). -/
theorem PartsAgreeShifted.areMatched_term {P P' : ROperationParams} {p : OperationPart ϱ P}
    {p' : OperationPart ϱ' P'} (h : PartsAgreeShifted p p') {i : ϱ₁.density.Index}
    {i' : ϱ₁'.density.Index} (hi : ϱ₁.index i = operationIndex ϱ P p)
    (hi' : ϱ₁'.index i' = operationIndex ϱ' P' p') {hLR : 27 < C.L * C.R n}
    {hLR' : 27 < C'.L * C'.R (n + 1)}
    (hl : (ϱ₁.density.term i).label = (ϱ.density.term p.1).label.rLabel p.2.2.choice hLR)
    (hl' : (ϱ₁'.density.term i').label =
      (ϱ'.density.term p'.1).label.rLabel p'.2.2.choice hLR') :
    Density.AreMatched ϱ₁.index ϱ₁'.index i i' where
  agreeShifted := by
    rw [hl, hl']
    exact h.label hLR hLR'
  Z_one := by
    rw [hl']
    exact subset_empty.1 ((Label.rLabel_Z_subset _ hLR' 1).trans h.areMatched.Z_one.subset)
  marks := by
    rw [hi, hi']
    exact h.marks

variable (H : Φ.IsOperationOf hL K op s₀ ϱ ϱ₁) (H' : Φ'.IsOperationOf hL' K' op' s₀' ϱ' ϱ₁')
  (ho : OperationsAgreeShifted C C' op op' m) (hm : n ≤ m)
include H H' ho hm

/-- **A new term of an operation of run B whose fresh term has a partner has a partner**
(Supplement `lem:matched-terms`, Core `lem:operation-gluing`). -/
theorem IsOperationOf.exists_areMatched_left (hC : C.IsShift C')
    (hd : Φ.IsConstructed (op n).width ϱ)
    (hF : ϱ.indexing.IsFresh Density.OperationMarks.historyMark) (i' : ϱ₁'.density.Index)
    {t : ϱ.density.Index} (h : Density.AreMatched ϱ.index ϱ'.index t (H'.origin i').1) :
    ∃ i, Density.AreMatched ϱ₁.index ϱ₁'.index i i' := by
  obtain ⟨p, -, hp⟩ := exists_partsAgreeShifted_left ho hm hC (H'.origin i') (H'.first_origin i') h
  obtain ⟨i, hi, hl⟩ := H.exists_term_label hd hF p
  obtain ⟨_, hl'⟩ := H'.exists_label_eq i'
  exact ⟨i, hp.areMatched_term hi (H'.index_eq i') hl hl'⟩

/-- **A new term of an operation of run A whose fresh term has a partner has a partner**
(Supplement `lem:matched-terms`, Core `lem:operation-gluing`), with the index of a part of that
partner. -/
theorem IsOperationOf.exists_areMatched_right (hC : C.IsShift C')
    (hd' : Φ'.IsConstructed (op' (n + 1)).width ϱ')
    (hF' : ϱ'.indexing.IsFresh Density.OperationMarks.historyMark) (i : ϱ₁.density.Index)
    {t' : ϱ'.density.Index} (h : Density.AreMatched ϱ.index ϱ'.index (H.origin i).1 t') :
    ∃ i', Density.AreMatched ϱ₁.index ϱ₁'.index i i' ∧ ∃ p' : OperationPart ϱ' (op' (n + 1)),
      p'.1 = t' ∧ p'.2.2.choice.first = ∅ ∧
        ϱ₁'.index i' = operationIndex ϱ' (op' (n + 1)) p' := by
  obtain ⟨p', hp', hp⟩ := exists_partsAgreeShifted_right ho hm hC (H.origin i) (H.first_origin i) h
  obtain ⟨i', hi', hl'⟩ := H'.exists_term_label hd' hF' p'
  obtain ⟨_, hl⟩ := H.exists_label_eq i
  exact ⟨i', hp.areMatched_term (H.index_eq i) hi' hl hl', p', hp', hp.first_right, hi'⟩

end Operation

/-! ### The induction over the orders -/

namespace Run

variable {n' : ℕ} {op op' : ℕ → ROperationParams} {hL : 28 ≤ C.L} {hL' : 28 ≤ C'.L}
  {s₀ s₀' : LumpedNumbers} {K : StepConsts G} {K' : StepConsts G} {hn : n ≤ C.k}
  {hn' : n' ≤ C'.k}

/-- The sequence has one term at the order zero (Core `thm:inductive`). -/
theorem nonempty_index_zero (𝓡 : Φ.Run op hL s₀ K n hn) :
    Nonempty (𝓡.after 0 n.zero_le).density.Index := by
  rw [𝓡.zero]
  exact inferInstanceAs (Nonempty PUnit)

/-- **A term of the order `1` whose step is trivial has no large fields** (Supplement
`def:matched-terms`(i)): the region of a term at its last order is read off its marks. -/
theorem label_one_eq_top (𝓡 : Φ.Run op hL s₀ K n hn) (h1 : 0 + 1 ≤ n)
    (i : (𝓡.after (0 + 1) h1).density.Index)
    (hi : IsTrivialAtFirstStep .trivial ((𝓡.after (0 + 1) h1).index i)) :
    ((𝓡.after (0 + 1) h1).density.term i).label = Label.top C (0 + 1) (h1.trans hn) := by
  refine Label.noLargeFields_iff_eq_top.1 (Label.noLargeFields_iff_Z_eq_empty.2 ?_)
  refine (𝓡.genealogy.descentRegions_Z_last (n := 0 + 1) ⟨h1, i⟩).symm.trans ?_
  exact (𝓡.descentRegions_Z_eq_stepSites_index (0 + 1) h1 i (0 + 1) le_rfl).trans hi.stepSites_one

/-- **The term without large fields at the order `1`**, whose step is trivial (Core
`def:step-regions`, Supplement `def:matched-terms`(i)). -/
theorem exists_isTrivialAtFirstStep_one (𝓡 : Φ.Run op hL s₀ K n hn) (h1 : 0 + 1 ≤ n) :
    ∃ i, IsTrivialAtFirstStep .trivial ((𝓡.after (0 + 1) h1).index i) := by
  obtain ⟨t⟩ := 𝓡.nonempty_index_zero
  have ht : ((𝓡.after 0 n.zero_le).density.term t).label.NoLargeFields :=
    Label.noLargeFields_iff_eq_top.2 (Label.eq_top_of_ord_zero _)
  obtain ⟨j, -, hj⟩ := (𝓡.isStepOf 0 h1).exists_term ⟨t, Label.univStepTermIndex ht⟩
  obtain ⟨i, hi⟩ := (𝓡.isOperationOf 0 h1).exists_term ⟨j, fun _ ↦ 1, default⟩
  refine ⟨i, fun q hq ↦ ?_⟩
  have hS : (𝓡.fresh 0 h1).oldComponents (op (0 + 1)) j = ∅ := subset_empty.1
    (((𝓡.fresh 0 h1).oldComponents_subset _ j).trans
      (Label.smallOldComponents_eq_empty_of_not_isActive
        (OperationParams.not_isActive_one _ C)).subset)
  rw [hi, operationIndex_of_first_eq_empty rfl, Label.operationIndex_of_eq_empty _ _ hS, hj]
  revert q
  refine HistorySlot.forall_succ_iff.2 ⟨fun q ↦ q.1.elim0, fun b _ ↦ ?_⟩
  refine (Density.HistoryIndexing.stepIndex_last _ _ t _ b).trans ?_
  rw [Label.StepTermIndex.answers_eq_trivial_of_mem_newΛ _ (by simp)]
  exact Density.StepMarks.historyMark.mark_trivial

variable (𝓡 : Φ.Run op hL s₀ K n hn) (𝓡' : Φ'.Run op' hL' s₀' K' n' hn') (hC : C.IsShift C')
include hC

/-- **Supplement `lem:matched-terms` for two Core runs, from run B to run A**: every term of run B
at the order `m + 1` whose extra step is trivial is matched with a term of run A at the order `m`.
At each shared scale the marks of run B are marks of the step and a choice of the operation of run A
at the partner of the earlier term, and this pair has a new term in run A (Core `lem:step-gluing`,
`lem:operation-gluing`). -/
theorem exists_areMatched_of_isTrivialAtFirstStep {m₀ : ℕ}
    (ho : OperationsAgreeShifted C C' op op' m₀) :
    ∀ (m : ℕ) (_ : m ≤ m₀) (hm : m ≤ n) (hm' : m + 1 ≤ n')
      (i' : (𝓡'.after (m + 1) hm').density.Index),
      IsTrivialAtFirstStep .trivial ((𝓡'.after (m + 1) hm').index i') →
        ∃ i, Density.AreMatched (𝓡.after m hm).index (𝓡'.after (m + 1) hm').index i i'
  | 0, _, _, hm', i', hi' =>
    let ⟨t⟩ := 𝓡.nonempty_index_zero
    ⟨t, Density.areMatched_of_ord_eq_zero _ _ t (𝓡'.label_one_eq_top hm' i' hi')⟩
  | m + 1, hm₀, hm, hm', i', hi' => by
    have hO' := 𝓡'.isOperationOf (m + 1) hm'
    have hS := 𝓡.isStepOf m hm
    have hS' := 𝓡'.isStepOf (m + 1) hm'
    rw [hO'.index_eq i', operationIndex_of_first_eq_empty (hO'.first_origin i')] at hi'
    have hj' := hi'.of_operationIndex (by omega)
    rw [hS'.exists_index.choose_spec.2.1] at hj'
    obtain ⟨t, ht⟩ := exists_areMatched_of_isTrivialAtFirstStep ho m (Nat.le_of_succ_le hm₀)
      (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hm') _ (hj'.of_stepIndex _ .historyMark)
    obtain ⟨j, hj⟩ := hS.exists_areMatched_left hS' hC hL _ ht
    exact (𝓡.isOperationOf m hm).exists_areMatched_left hO' ho hm₀ hC
      (𝓡.fresh_isConstructed m hm) hS.isFresh_indexing i' hj

/-- **Supplement `lem:matched-terms` for two Core runs, from run A to run B**: every term of run A
at the order `m` is matched with a term of run B at the order `m + 1` with a trivial extra step. -/
theorem exists_areMatched_isTrivialAtFirstStep {m₀ : ℕ}
    (ho : OperationsAgreeShifted C C' op op' m₀) :
    ∀ (m : ℕ) (_ : m ≤ m₀) (hm : m ≤ n) (hm' : m + 1 ≤ n') (i : (𝓡.after m hm).density.Index),
      ∃ i', Density.AreMatched (𝓡.after m hm).index (𝓡'.after (m + 1) hm').index i i' ∧
        IsTrivialAtFirstStep .trivial ((𝓡'.after (m + 1) hm').index i')
  | 0, _, _, hm', i =>
    let ⟨t', ht'⟩ := 𝓡'.exists_isTrivialAtFirstStep_one hm'
    ⟨t', Density.areMatched_of_ord_eq_zero _ _ i (𝓡'.label_one_eq_top hm' t' ht'), ht'⟩
  | m + 1, hm₀, hm, hm', i => by
    have hO := 𝓡.isOperationOf m hm
    have hS := 𝓡.isStepOf m hm
    have hS' := 𝓡'.isStepOf (m + 1) hm'
    obtain ⟨t', ht, htriv⟩ := exists_areMatched_isTrivialAtFirstStep ho m (Nat.le_of_succ_le hm₀)
      (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hm') (hS.origin (hO.origin i).1).1
    obtain ⟨j', hj', hj⟩ := hS.exists_areMatched_right hS' hC hL _ ht
    obtain ⟨i', hi', ⟨_, p'⟩, rfl, hf, hidx⟩ := hO.exists_areMatched_right
      (𝓡'.isOperationOf (m + 1) hm') ho hm₀ hC (𝓡'.fresh_isConstructed (m + 1) hm')
      hS'.isFresh_indexing i hj
    refine ⟨i', hi', ?_⟩
    rw [hidx, operationIndex_of_first_eq_empty hf]
    refine HistorySlot.forall_succ_iff.2 ⟨fun q hq ↦ ?_, fun _ h ↦ absurd h (Nat.succ_ne_zero m)⟩
    rw [Label.operationIndex_castSucc, hS'.exists_index.choose_spec.2.1]
    subst hj'
    exact (Density.HistoryIndexing.stepIndex_castSucc _ _ _ _ q).trans (htriv q hq)

end Run

end StepFrame

end CoreLean.WilsonLoop
