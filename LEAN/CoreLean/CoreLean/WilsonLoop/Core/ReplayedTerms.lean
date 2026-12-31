module

public import CoreLean.WilsonLoop.Core.LabelAgreeFrom
public import CoreLean.WilsonLoop.Core.TwinTerms

/-!
# The terms which replay a term from a scale on, with trivial choices below it

A term `t'` of a density *replays* a term `t` from the scale `e` on
(`Density.ReplaysFrom e 𝔥 t' t`) if their labels and their indices agree from `e` on
(`Label.AgreeFrom`, `CubeSystem.MarksAgreeFrom`), and `t'` has no large fields and trivial marks
below `e`.  The step and the operation of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`, `def:r-operation`) keep this
relation, as long as no operation of an old order `h < e` has acted on `t`:

* **the step** (`Density.exists_replaysFrom_stepOpt`, `Core/ReplayedTermsBirth.lean`, the case of a
  constant scale of `Density.exists_replaysWith_stepOpt`): below the scale `e` the replaying term
  makes the trivial choice `(𝕋, ∅, 𝕋)`; at the scale `e` it makes the choice of `t` from a label
  without large fields (the region of large fields of `t` at the scale `e` is *born* at the step
  `e`); above `e` it makes the choice of `t`;
* **the operation** (`Density.exists_replaysFrom_rCoreMeanOn`): of an old order `h ≥ e` it treats
  the components which `t` treats (`Label.AgreeFrom.operationChoiceEquiv`); of an old order `h < e`
  it treats none, nor does that of `t` when its marks show no action at that order
  (`Density.OperationMarks.PlainOn`, `Core/OperationIndex.lean`).

At `e = 2` this is the first case of the twin terms of [WL] `lem:matched-decomposition`: a term of
run B whose operations of the old order `1` have not acted has a twin whose extra step is trivial
and whose label agrees with its label from the scale `2` on, so that the two labels are equal if
there are no large fields at the scale `1` (`Proof/TwinHistoryLabels.lean`).

## Main definitions

* `Density.ReplaysFrom e 𝔥 t' t`: `t'` replays `t` from the scale `e` on.

## Main statements

* `Label.eq_empty_of_plainOn_operationIndex`: an operation whose marks are plain has treated and
  left no component.
* `Density.exists_replaysFrom_rCoreMeanOn`: the operation keeps the relation.

## References

* Core `def:step-regions`, `def:step-operation`, `def:treated-components`, `def:r-operation`,
  `def:local-density`, `lem:operation-gluing`.
* [WL] `lem:matched-decomposition`; Supplement `S-def:matched-terms`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### Marks without an operation at given orders -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {A : Type} {a₀ : A}

/-- **The marks below the scale `2` are those of the first step.** -/
theorem isTrivialBelow_two_iff {hn : n ≤ C.k} {𝔥 : C.HistorySlot n hn → A} :
    IsTrivialBelow 2 a₀ 𝔥 ↔ IsTrivialAtFirstStep a₀ 𝔥 :=
  forall_congr' fun _ ↦ imp_congr_left (by omega)

end CubeSystem

namespace Label

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {ℓ : Label C n} {P : OperationParams}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : Type} {a₀ : A}
  {m : Density.OperationMarks A a₀} {𝔥 : C.HistorySlot n hn → A} {O : Set ℕ}

/-- **An operation whose marks are plain at its order has treated and left no component** (Core
`lem:operation-gluing`): it writes the mark of a component at the slots of its order in the
component, and every small and old component contains such a slot. -/
theorem eq_empty_of_plainOn_operationIndex (hS : S ⊆ ℓ.smallOldComponents P)
    (h𝔥 : m.PlainAt 𝔥) (hO : n ∈ O) (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (h : m.PlainOn O (ℓ.operationIndex m 𝔥 p)) : S = ∅ := by
  refine eq_empty_of_forall_notMem fun X hXS ↦ ?_
  have hX := mem_smallOldComponents.1 (hS hXS)
  obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents hX.mem_largeComponents
  have hx : (C.pi n hn).centre c ∈ (C.pi n hn).unionSites X :=
    mem_unionSites.2 (by rwa [cubeOf_centre])
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn hX.one_le ((C.pi n hn).centre c)
  have := h q (by rw [hq]; exact hO)
  rw [operationIndex_of_mem hS hq hXS ((q.sites_subset_iff_of_mem hxq hX.isUnion_r).2 hx)] at this
  exact m.mark_notMem _ (h𝔥 q hq) _ this

end Label

namespace Density.OperationMarks

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {ℓ : Label C n} {P : OperationParams}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : Type} {a₀ : A}
  {m : OperationMarks A a₀} {𝔥 : C.HistorySlot n hn → A} {O : Set ℕ}

/-- **The marks of the earlier orders are those of the index before the operation**, and those of
its order are plain before it. -/
theorem PlainOn.of_operationIndex (h𝔥 : m.PlainAt 𝔥)
    (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (h : m.PlainOn O (ℓ.operationIndex m 𝔥 p)) : m.PlainOn O 𝔥 := fun q hq ↦ by
  by_cases hqn : (q.1 : ℕ) + 1 = n
  · exact h𝔥 q hqn
  · have := h q hq
    rwa [Label.operationIndex_of_forall_not fun _ _ h ↦ absurd h hqn] at this

end Density.OperationMarks

/-! ### Terms which replay a term from a scale on -/

namespace Density

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ}
  {e : ℕ}

/-- **The term `t'` replays the term `t` from the scale `e` on**: their labels and their indices
agree from `e` on, and `t'` has no large fields and only trivial marks below `e`.  At `e = 2` the
term `t'` has the trivial first step and the label of `t` if `t` has no large fields at the scale
`1` (`Label.AgreeFrom.eq_of_Z_eq_empty`, `CubeSystem.isTrivialBelow_two_iff`). -/
structure ReplaysFrom (e : ℕ) {ϱ : Density C G n} {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn)
    (t' t : ϱ.Index) : Prop where
  /-- The labels agree from the scale `e` on. -/
  agreeFrom : (ϱ.term t).label.AgreeFrom e (ϱ.term t').label
  /-- The replaying term has no large fields below the scale `e`. -/
  Z_eq_empty : ∀ j < e, j ≤ n → (ϱ.term t').label.Z j = ∅
  /-- The indices agree from the scale `e` on. -/
  marks : CubeSystem.MarksAgreeFrom e (𝔥 t) (𝔥 t')
  /-- The replaying term has trivial marks below the scale `e`. -/
  isTrivialBelow : CubeSystem.IsTrivialBelow e .trivial (𝔥 t')

omit [CompactSpace G.carrier] [NeZero N] in
/-- Every term replays itself if the order is `0`. -/
theorem replaysFrom_self_of_ord_eq_zero {ϱ : Density C G 0} {h0 : 0 ≤ C.k} (𝔥 : ϱ.TermMarks h0)
    (t : ϱ.Index) : ReplaysFrom e 𝔥 t t where
  agreeFrom := .refl e _
  Z_eq_empty j _ hj := by rw [Nat.le_zero.1 hj, Label.Z_zero]
  marks := .refl e _
  isTrivialBelow q := q.1.elim0

/-- **The label of a term of `F T ϱ`** is the label of its term of `ϱ` extended by the step of the
choice of its index (`label_term_step`). -/
theorem label_term_mulFactor_stepOpt_some {ϱ : Density C G n} {hk : n < C.k}
    {c : DensityConstants C G} (σ : ϱ.StepData c hk) (a : ℝ) (i : ϱ.Index)
    (q : (ϱ.term i).label.StepTermIndex hk) :
    (((ϱ.stepOpt (some σ)).mulFactor a).term ⟨i, q⟩).label =
      (ϱ.term i).label.step q.choice (σ.setting i).hLR :=
  label_term_step σ i q

/-- **Replaying terms stay so under operations which may treat no component of them**: the
operations keep their labels and their marks (`label_term_rCoreMeanOn_of_eq_empty`,
`rCoreMeanOnIndex_of_eq_empty`). -/
theorem ReplaysFrom.rCoreMeanOn_of_eq_empty {ϱ : Density C G n} {hn : n ≤ C.k}
    {𝔥 : ϱ.TermMarks hn} {i i' : ϱ.Index} (hm : ReplaysFrom e 𝔥 i' i) {P : ROperationParams}
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    {S : ϱ.ComponentSets} (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (hS : S i = ∅) (hS' : S i' = ∅)
    (hi : i ∈ J) (hi' : i' ∈ J)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))
    (p' : (ϱ.term i').label.Orientations (S i') ×
      (ϱ.term i').label.SmallOldChoice P.toOperationParams (S i')) :
    ReplaysFrom e (rCoreMeanOnIndex D S hL 𝔫 s c 𝔱 .historyMark 𝔥) ⟨⟨i', hi'⟩, p'⟩
      ⟨⟨i, hi⟩, p⟩ where
  agreeFrom := by
    rw [label_term_rCoreMeanOn_of_eq_empty hS, label_term_rCoreMeanOn_of_eq_empty hS']
    exact hm.agreeFrom
  Z_eq_empty j hj hjn := by
    rw [label_term_rCoreMeanOn_of_eq_empty hS']
    exact hm.Z_eq_empty j hj hjn
  marks := by
    rw [rCoreMeanOnIndex_of_eq_empty hS, rCoreMeanOnIndex_of_eq_empty hS']
    exact hm.marks
  isTrivialBelow := by
    rw [rCoreMeanOnIndex_of_eq_empty hS']
    exact hm.isTrivialBelow

/-- **The operation keeps the replaying terms** (Core `def:treated-components`, `def:r-operation`):
if every term of `ϱ` whose marks are plain at the orders `O` is replayed from the scale `e` on, so
is every such term of `𝐑ϱ`, for an operation which drops no term and whose order is in `O` if its
old order is below `e`.  At an old order `h ≥ e` the replaying term makes the corresponding choice
(`Label.AgreeFrom.operationChoiceEquiv`); at an old order `h < e` neither term has a component
which the operation may treat: the replaying term has no large fields at the scale `h`
(`Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty`), and the marks of the other are plain
at the order of the operation (`Label.eq_empty_of_plainOn_operationIndex`). -/
theorem exists_replaysFrom_rCoreMeanOn {ϱ : Density C G n} {hn : n ≤ C.k} {𝔥 : ϱ.TermMarks hn}
    {O : Set ℕ}
    (h : ∀ t, OperationMarks.historyMark.PlainOn O (𝔥 t) → ∃ t', ReplaysFrom e 𝔥 t' t)
    (h𝔥 : ∀ t, OperationMarks.historyMark.PlainAt (𝔥 t)) {P : ROperationParams}
    (hO : P.IsActive C n → P.oldOrder n < e → n ∈ O)
    {F : ∀ i, (ϱ.term i).ComponentForm} {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P)
    (hJ : ∀ i, i ∈ J) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales)
    (p : (rCoreMeanOn D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥) hL 𝔫 s c
      𝔱).Index)
    (hp : OperationMarks.historyMark.PlainOn O
      (rCoreMeanOnIndex D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥) hL 𝔫 s c 𝔱
        .historyMark 𝔥 p)) :
    ∃ p', ReplaysFrom e
      (rCoreMeanOnIndex D (ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥) hL 𝔫 s c 𝔱
        .historyMark 𝔥) p' p := by
  obtain ⟨⟨i, hi⟩, r, ρ⟩ := p
  obtain ⟨i', hm⟩ := h i (hp.of_operationIndex (h𝔥 i) (r, ρ))
  have hLR := C.lt_L_mul_R_of_le_L hL n
  by_cases ha : P.IsActive C n ∧ e ≤ P.oldOrder n
  · refine ⟨⟨⟨i', hJ i'⟩, hm.agreeFrom.operationChoiceEquiv hm.marks ha.2 (r, ρ)⟩,
      hm.agreeFrom.agreeFrom_rLabel_operationChoiceEquiv hm.marks ha.2 (r, ρ) hLR,
      fun j hj hjn ↦ ?_,
      hm.agreeFrom.marksAgreeFrom_operationIndex_operationChoiceEquiv hm.marks ha.2 (r, ρ),
      hm.isTrivialBelow.operationIndex (ha.2.trans (P.oldOrder_le n)) _⟩
    exact subset_empty.1 ((Label.rLabel_Z_subset _ hLR j).trans (hm.Z_eq_empty j hj hjn).subset)
  have hlt : P.IsActive C n → P.oldOrder n < e := fun ha' ↦
    lt_of_not_ge fun hc ↦ ha ⟨ha', hc⟩
  have hS : ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 i = ∅ := by
    by_cases ha' : P.IsActive C n
    · exact Label.eq_empty_of_plainOn_operationIndex (markedOldComponents_subset i)
        (h𝔥 i) (hO ha' (hlt ha')) (r, ρ) hp
    · exact subset_empty.1 ((markedOldComponents_subset i).trans
        (Label.smallOldComponents_eq_empty_of_not_isActive ha').subset)
  have hS' : ϱ.markedOldComponents .historyMark P.toOperationParams 𝔥 i' = ∅ := by
    refine subset_empty.1 ((markedOldComponents_subset i').trans (subset_empty.2 ?_))
    by_cases ha' : P.IsActive C n
    · exact Label.smallOldComponents_eq_empty_of_Z_oldOrder_eq_empty
        (hm.Z_eq_empty _ (hlt ha') (P.oldOrder_le n))
    · exact Label.smallOldComponents_eq_empty_of_not_isActive ha'
  exact ⟨⟨⟨i', hJ i'⟩, fun _ ↦ 1, default⟩,
    hm.rCoreMeanOn_of_eq_empty D hL 𝔫 s c 𝔱 hS hS' hi _ (r, ρ) _⟩

end Density

end WilsonLoop

end CoreLean
