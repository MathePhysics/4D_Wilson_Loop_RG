module

public import CoreLean.WilsonLoop.Core.ConstructionRun
public import CoreLean.WilsonLoop.Proof.RunMarks
public import CoreLean.WilsonLoop.Proof.StepParent

/-!
# The marks of a run which the later operations read

The run of the construction (`RunData.run`) has one term for every term of the fresh density and all
sets `𝒳₁ ⊆ 𝒳` of components, and its marks (`RunData.runMarks`) record the components of the first
class.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:r-exponentiation`,
`lem:operation-seeds`, the proof of `thm:r-operation`(iii), (iv)) sums the histories of the
components of `𝒳₁` and indexes the sum by the marks of the choice with `𝒳₁ = ∅`.  This file carries
the marks with this second convention along the same run, without changing its terms: in a component
of the first class they are trivial, and the orientation of a component is kept only if the
component is of the second class.

If the orders `h = n - N_n` of the operations do not decrease, the condition (iv) of
`def:treated-components` is the same for both families of marks.  So the components on which the
next operation acts are read from the label of a fresh term and its retained marks.

## Main definitions

* `Density.retainedMark`: the mark of a part of an operation after the sum over the first class.
* `RunData.nextRetainedMarks`, `RunData.retainedMarks`: these marks on the terms of a run.
* `RunData.retainedKey`: the label of a term with its retained marks.
* `Density.stepOptRegions`: the sets `Ω_{n+1}`, `𝖱`, `Λ_{n+1}` of a term of `T ϱ`.

## Main statements

* `StepFrame.operationIndex_eq_retainedMark`: on an indexed density the retained mark is the index
  of a part of the operation (`StepFrame.operationIndex`).
* `RunData.isRemaining_retainedMarks_iff`: the retained marks and the marks of the run have the same
  marks of remaining components at the orders which a later operation reads.
* `RunData.oldComponents_retainedMarks`: the operation acts on the same components for both.
* `RunData.oldComponents_eq_of_label_eq_of_freshMarks_eq`: these components are determined by the
  label and the retained marks of a fresh term.
* `Density.label_stepOpt_eq`, `Density.stepOptIndex_eq`: the label and the marks of a fresh term are
  determined by those of its term of origin and the three sets of the step.
* `RunData.fresh_eq_of_retainedKey_eq`: so the key of the term of origin and these sets
  determine the components on which the operation acts.

## Implementation notes

The components on which the operations act are those of the run, so that the terms and the integrals
of the run are unchanged.  Different terms of the run may have the same key: all first-class
choices, all their orientations, and all orientations of the untreated components stay among the
terms, and a sum over the terms with a key contains them all.

## References

* Core, `def:treated-components`, `def:local-density`, `lem:operation-gluing`, `thm:r-operation`,
  `eq:r-exponentiation`, `lem:operation-seeds`.
* Supplement, `prop:ensemble-operation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N n : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-! ### The mark of a part of an operation -/

section Operation

variable {hn : n ≤ C.k}

/-- **The components on which an operation may act read only which marks are those of remaining
components**, at the orders `j ≥ h` (Core, `def:treated-components`(iv)). -/
theorem Label.markedOldComponents_congr_isRemaining {A : Type} {a₀ : A} {ℓ : Label C n}
    {m : Density.OperationMarks A a₀} {P : OperationParams} {𝔥 𝔥' : C.HistorySlot n hn → A}
    (h : P.IsActive C n → ∀ q : C.HistorySlot n hn, P.oldOrder n ≤ (q.1 : ℕ) + 1 →
      (m.IsRemaining (𝔥 q) ↔ m.IsRemaining (𝔥' q))) :
    ℓ.markedOldComponents m P 𝔥 = ℓ.markedOldComponents m P 𝔥' := by
  ext X
  rw [mem_markedOldComponents (hn := hn), mem_markedOldComponents (hn := hn)]
  refine and_congr_right fun hX ↦ forall_congr' fun q ↦ forall_congr' fun _ ↦
    forall_congr' fun hq ↦ ?_
  rw [h hX.isActive q hq]

open Classical in
/-- **The mark of a part of the operation after the sum over the first class** (Core, the proof of
`thm:r-operation`(iii), (iv), `lem:operation-gluing` with `𝒳₁ = ∅`), for a term with the label `ℓ`
and the marks `𝔥`: the trivial mark in the components of the first class, and elsewhere the mark of
the operation, with the orientation of the components of the second class only.  It reads nothing of
the term but its label and its marks. -/
def Label.retainedMark (ℓ : Label C n)
    (𝔥 : C.HistorySlot n hn → Density.HistoryMark) {P : OperationParams}
    {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (q : C.HistorySlot n hn) : Density.HistoryMark :=
  if ∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X then .trivial
  else ℓ.operationIndex Density.OperationMarks.historyMark 𝔥
    (fun X ↦ if X.1 ∈ p.2.choice.treated \ p.2.choice.first then p.1 X else 1, p.2) q

namespace Density

/-- The trivial mark is not that of a remaining component. -/
theorem OperationMarks.not_isRemaining_trivial {A : Type} {a₀ : A} (m : OperationMarks A a₀) :
    ¬m.IsRemaining a₀ :=
  not_isRemaining_of_mem_plain m.trivial_mem

/-- **The marks of the parts of the operation on a density** (`Label.retainedMark`), for terms with
the marks `m i`.  The marks of different terms may be equal. -/
def retainedMark (ϱ : Density C G n) (hn : n ≤ C.k) (m : ϱ.TermMarks hn) (P : ROperationParams)
    (S : ϱ.ComponentSets) (i : ϱ.Index)
    (p : (ϱ.term i).label.Orientations (S i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i))
    (q : C.HistorySlot n hn) : HistoryMark :=
  (ϱ.term i).label.retainedMark (m i) p q

variable {ϱ : Density C G n} {m m' : ϱ.TermMarks hn} {P : ROperationParams}
  {S : ϱ.ComponentSets} {i : ϱ.Index}
  {p : (ϱ.term i).label.Orientations (S i) ×
    (ϱ.term i).label.SmallOldChoice P.toOperationParams (S i)}
  {q : C.HistorySlot n hn}

/-- The retained mark in a component of the first class is trivial. -/
theorem retainedMark_of_first (h : ∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X) :
    ϱ.retainedMark hn m P S i p q = .trivial :=
  ite_eq_left h

/-- Outside the components of the first class the retained mark is that of the operation, with the
orientations of the components of the second class. -/
theorem retainedMark_of_not_first
    (h : ¬∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X) :
    ϱ.retainedMark hn m P S i p q =
      (ϱ.term i).label.operationIndex OperationMarks.historyMark (m i)
        (fun X ↦ if X.1 ∈ p.2.choice.treated \ p.2.choice.first then p.1 X else 1, p.2) q :=
  ite_eq_right h

/-- **The sum over the first class does not change which marks are those of remaining components**
(Core, `def:treated-components`(iv)), at a slot of an order `j ≥ h`, for an operation on the
components which satisfy the condition (iv) for the marks `m'`.  The marks `m` which are kept need
only agree with `m'` in this respect at the slot. -/
theorem isRemaining_retainedMark_iff
    {p : (ϱ.term i).label.Orientations
        (ϱ.markedOldComponents .historyMark P.toOperationParams m' i) ×
      (ϱ.term i).label.SmallOldChoice P.toOperationParams
        (ϱ.markedOldComponents .historyMark P.toOperationParams m' i)}
    (hm : OperationMarks.historyMark.PlainAt (m i))
    (hm' : OperationMarks.historyMark.PlainAt (m' i))
    (hq : P.IsActive C n → P.oldOrder n ≤ (q.1 : ℕ) + 1)
    (h : OperationMarks.historyMark.IsRemaining (m i q) ↔
      OperationMarks.historyMark.IsRemaining (m' i q)) :
    OperationMarks.historyMark.IsRemaining (ϱ.retainedMark hn m P
        (ϱ.markedOldComponents .historyMark P.toOperationParams m') i p q) ↔
      OperationMarks.historyMark.IsRemaining
        ((ϱ.term i).label.operationIndex .historyMark (m' i) p q) := by
  have hS := markedOldComponents_subset (m := .historyMark) (P := P.toOperationParams) (𝔥 := m') i
  have hmem := fun X (hX : X ∈ p.2.choice.first) ↦ p.2.treated_subset (p.2.choice.first_subset hX)
  by_cases hfirst : ∃ X ∈ p.2.choice.first, q.sites ⊆ (C.pi n hn).unionSites X
  · rw [retainedMark_of_first hfirst]
    refine iff_of_false (OperationMarks.not_isRemaining_trivial _) ?_
    obtain ⟨X, hX, hqX⟩ := hfirst
    have hXold := Label.mem_markedOldComponents.1 (hmem X hX)
    by_cases hqn : (q.1 : ℕ) + 1 = n
    · rw [Label.isRemaining_operationIndex_iff hS hm' hqn]
      rintro ⟨Y, hY, hqY, hYfirst⟩
      obtain ⟨x, hx⟩ := q.sites_nonempty
      exact hYfirst ((Label.mem_smallOldComponents.1 (hS hY)).eq_of_mem hXold.1 (hqY hx)
        (hqX hx) ▸ hX)
    · rw [Label.operationIndex_of_forall_not fun _ _ hq' ↦ absurd hq' hqn]
      exact hXold.2 q hqX (hq hXold.1.isActive) (lt_of_le_of_ne q.1.2 hqn)
  · rw [retainedMark_of_not_first hfirst]
    by_cases hqn : (q.1 : ℕ) + 1 = n
    · rw [Label.isRemaining_operationIndex_iff hS hm hqn,
        Label.isRemaining_operationIndex_iff hS hm' hqn]
    · rwa [Label.operationIndex_of_forall_not fun _ _ hq' ↦ absurd hq' hqn,
        Label.operationIndex_of_forall_not fun _ _ hq' ↦ absurd hq' hqn]

end Density

/-- **The retained mark is the index of a part of the operation** on an indexed density (Core,
`lem:operation-gluing`, the proof of `thm:r-operation`(iii), (iv)). -/
theorem StepFrame.operationIndex_eq_retainedMark [NeZero N] [CompactSpace G.carrier]
    (d : IndexedDensity C G n hn) (P : ROperationParams)
    (a : Σ j, (d.density.term j).label.Orientations (d.oldComponents P j) ×
      (d.density.term j).label.SmallOldChoice P.toOperationParams (d.oldComponents P j)) :
    StepFrame.operationIndex d P a =
      d.density.retainedMark hn d.index P (d.oldComponents P) a.1 a.2 :=
  rfl

end Operation

/-! ### The marks along a run -/

variable [NeZero N] [CompactSpace G.carrier]

/-- **A step keeps the agreement on the marks of remaining components**: it leaves the marks of the
earlier orders as they are, and its own marks do not depend on them (Core, `def:local-density`). -/
theorem Density.isRemaining_stepOptIndex_iff {ϱ : Density C G n} {c : DensityConstants C G}
    {hk : n < C.k} {A : Type} {a₀ : A} {s : StepMarks A a₀} {m : OperationMarks A a₀}
    {𝔥 𝔥' : ϱ.Index → C.HistorySlot n hk.le → A} {a : ℝ} {H : ℕ}
    (h : ∀ i q, H ≤ (q.1 : ℕ) + 1 → (m.IsRemaining (𝔥 i q) ↔ m.IsRemaining (𝔥' i q))) :
    ∀ (σ : Option (ϱ.StepData c hk)) (i : ((ϱ.stepOpt σ).mulFactor a).Index)
      (q : C.HistorySlot (n + 1) hk), H ≤ (q.1 : ℕ) + 1 →
        (m.IsRemaining (stepOptIndex s 𝔥 a σ i q) ↔ m.IsRemaining (stepOptIndex s 𝔥' a σ i q))
  | none, i => i.elim
  | some _, i => by
    refine CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q hq ↦ ?_, fun b _ ↦ ?_⟩
    · simpa only [stepOptIndex, Label.StepTermIndex.index_castSucc] using h i.1 q hq
    · simp only [stepOptIndex, Label.StepTermIndex.index_last]

/-! ### The label and the marks of a fresh term -/

namespace Label.StepTermIndex

variable {hk : n < C.k} {ℓ ℓ' : Label C n} {p : ℓ.StepTermIndex hk} {p' : ℓ'.StepTermIndex hk}

/-- **The new label of a step is determined by the old label and the three sets** (Core,
`def:step-operation`). -/
theorem step_choice_eq (hℓ : ℓ = ℓ')
    (hΩ : (p.region : Finset (C.r (n + 1) hk).Idx) = p'.region) (hR : p.R = p'.R)
    (hΛ : p.newΛ = p'.newΛ) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    ℓ.step p.choice hLR = ℓ'.step p'.choice hLR := by
  subst hℓ
  rw [StepTermIndex.ext hΩ hR hΛ]

/-- **The new marks of a step are determined by the old marks and the three sets** (Core,
`def:local-density`). -/
theorem index_eq {A : Type} {a₀ : A} {s : Density.StepMarks A a₀} {𝔥 𝔥' : C.HistorySlot n hk.le → A}
    (h𝔥 : 𝔥 = 𝔥') (hΩ : (p.region : Finset (C.r (n + 1) hk).Idx) = p'.region) (hR : p.R = p'.R)
    (hΛ : p.newΛ = p'.newΛ) : p.index s 𝔥 = p'.index s 𝔥' := by
  have h : p.answers = p'.answers := by
    funext b
    simp only [answers, hΩ, hR, hΛ]
  subst h𝔥
  refine funext (CubeSystem.HistorySlot.forall_succ_iff.2 ⟨fun q ↦ ?_, fun b ↦ ?_⟩)
  · rw [index_castSucc, index_castSucc]
  · rw [index_last, index_last, h]

end Label.StepTermIndex

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The sets `Ω_{n+1}`, `𝖱`, `Λ_{n+1}` of a term of `T ϱ`** (Core, `def:step-operation`), with
optional step data.  Without step data there are no terms. -/
def stepOptRegions : {σ : Option (ϱ.StepData c hk)} → (ϱ.stepOpt σ).Index →
    Finset (C.r (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx × Finset (C.r (n + 1) hk).Idx
  | none, j => isEmptyElim j
  | some _, j => (j.2.region, j.2.R, j.2.newΛ)

@[simp]
theorem stepOptRegions_some {σ : ϱ.StepData c hk} (j : (ϱ.stepOpt (some σ)).Index) :
    stepOptRegions j = (↑j.2.region, j.2.R, j.2.newΛ) :=
  rfl

variable {σ : Option (ϱ.StepData c hk)} {j j' : (ϱ.stepOpt σ).Index}

/-- **The label of a term of `T ϱ` is determined by that of its term of origin and the three sets of
the step** (Core, `thm:step-density`(i)). -/
theorem label_stepOpt_eq
    (hl : (ϱ.term (stepOptParent j)).label = (ϱ.term (stepOptParent j')).label)
    (hr : stepOptRegions j = stepOptRegions j') :
    ((ϱ.stepOpt σ).term j).label = ((ϱ.stepOpt σ).term j').label := by
  cases σ with
  | none => exact isEmptyElim j
  | some σ =>
    simp only [stepOptRegions_some, Prod.mk.injEq] at hr
    exact Label.StepTermIndex.step_choice_eq hl hr.1 hr.2.1 hr.2.2 (σ.setting j.1).hLR

/-- **The marks of a term of `F T ϱ` are determined by those of its term of origin and the three
sets of the step** (Core, `def:local-density`). -/
theorem stepOptIndex_eq {A : Type} {a₀ : A} {s : StepMarks A a₀}
    {𝔥 : ϱ.Index → C.HistorySlot n hk.le → A} {a : ℝ}
    (hm : 𝔥 (stepOptParent j) = 𝔥 (stepOptParent j'))
    (hr : stepOptRegions j = stepOptRegions j') :
    stepOptIndex s 𝔥 a σ j = stepOptIndex s 𝔥 a σ j' := by
  cases σ with
  | none => exact isEmptyElim j
  | some σ =>
    simp only [stepOptRegions_some, Prod.mk.injEq] at hr
    exact Label.StepTermIndex.index_eq hm hr.1 hr.2.1 hr.2.2

end Density

namespace RunData

variable (𝔇 : RunData C G)

section Next

variable {ϱ : Density C G n} (f : ∀ j, (ϱ.term j).ComponentForm) (hk : n < C.k)

/-- **The retained marks of the terms of `𝐑 F T ϱ`** (`Density.retainedMark`), from the retained
marks `kept` of the terms of `ϱ`.  The marks `raw` of the run decide on which components the
operation acts, as in `RunData.next`. -/
def nextRetainedMarks (raw kept : ϱ.TermMarks hk.le) (a : ℝ) : (𝔇.next f hk raw a).TermMarks hk :=
  fun j ↦ (𝔇.fresh f hk a).retainedMark hk (𝔇.freshMarks f hk kept a) (𝔇.op (n + 1))
    (𝔇.oldComponents f hk raw a) j.1.1 j.2

variable {f hk} {raw kept : ϱ.TermMarks hk.le} {H : ℕ}

/-- **The marks of a term of `𝐑 F T ϱ`** (Core, `lem:operation-gluing`), that of the fresh term `i`,
the orientations `r` and the choice `ρ`: those of the operation on the marks of `i`. -/
theorem nextMarks_mk (a : ℝ)
    (i : {i | (𝔇.freshForm f hk a i).HasROperationData (𝔇.op (n + 1))
      (𝔇.oldComponents f hk raw a i) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s})
    (r : ((𝔇.fresh f hk a).term i).label.Orientations (𝔇.oldComponents f hk raw a i))
    (ρ : ((𝔇.fresh f hk a).term i).label.SmallOldChoice (𝔇.op (n + 1)).toOperationParams
      (𝔇.oldComponents f hk raw a i)) :
    𝔇.nextMarks f hk raw a ⟨i, r, ρ⟩ =
      ((𝔇.fresh f hk a).term i).label.operationIndex .historyMark (𝔇.freshMarks f hk raw a i)
        (r, ρ) :=
  rfl

/-- **The retained marks of a term of `𝐑 F T ϱ`**: those of the operation
(`Density.retainedMark`) on the retained marks of the fresh term. -/
theorem nextRetainedMarks_mk (a : ℝ)
    (i : {i | (𝔇.freshForm f hk a i).HasROperationData (𝔇.op (n + 1))
      (𝔇.oldComponents f hk raw a i) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s})
    (r : ((𝔇.fresh f hk a).term i).label.Orientations (𝔇.oldComponents f hk raw a i))
    (ρ : ((𝔇.fresh f hk a).term i).label.SmallOldChoice (𝔇.op (n + 1)).toOperationParams
      (𝔇.oldComponents f hk raw a i)) :
    𝔇.nextRetainedMarks f hk raw kept a ⟨i, r, ρ⟩ =
      (𝔇.fresh f hk a).retainedMark hk (𝔇.freshMarks f hk kept a) (𝔇.op (n + 1))
        (𝔇.oldComponents f hk raw a) i (r, ρ) :=
  rfl

/-- **One step of a run keeps the agreement on the marks of remaining components** at the orders
`j ≥ H`, if the order `h` of the operation is at most `H`. -/
theorem isRemaining_nextRetainedMarks_iff
    (hH : (𝔇.op (n + 1)).IsActive C (n + 1) → (𝔇.op (n + 1)).oldOrder (n + 1) ≤ H)
    (h : ∀ i q, H ≤ (q.1 : ℕ) + 1 →
      (Density.OperationMarks.historyMark.IsRemaining (kept i q) ↔
        Density.OperationMarks.historyMark.IsRemaining (raw i q)))
    (a : ℝ) (j : (𝔇.next f hk raw a).Index) (q : C.HistorySlot (n + 1) hk)
    (hq : H ≤ (q.1 : ℕ) + 1) :
    Density.OperationMarks.historyMark.IsRemaining (𝔇.nextRetainedMarks f hk raw kept a j q) ↔
      Density.OperationMarks.historyMark.IsRemaining (𝔇.nextMarks f hk raw a j q) := by
  obtain ⟨i, r, ρ⟩ := j
  erw [nextRetainedMarks_mk, nextMarks_mk]
  exact Density.isRemaining_retainedMark_iff
    (Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _ _)
    (Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _ _)
    (fun hact ↦ (hH hact).trans hq) (Density.isRemaining_stepOptIndex_iff h _ _ q hq)

/-- **The operation acts on the same components for two families of marks** which agree on the
remaining components at the orders `j ≥ h` (Core, `def:treated-components`(iv)). -/
theorem oldComponents_congr_isRemaining
    (h : (𝔇.op (n + 1)).IsActive C (n + 1) → ∀ i q,
      (𝔇.op (n + 1)).oldOrder (n + 1) ≤ (q.1 : ℕ) + 1 →
        (Density.OperationMarks.historyMark.IsRemaining (kept i q) ↔
          Density.OperationMarks.historyMark.IsRemaining (raw i q))) (a : ℝ) :
    𝔇.oldComponents f hk kept a = 𝔇.oldComponents f hk raw a :=
  funext fun i ↦ Label.markedOldComponents_congr_isRemaining fun hact ↦
    Density.isRemaining_stepOptIndex_iff (h hact) _ i

end Next

variable {ϱ₀ : Density C G 0} (f₀ : ∀ j, (ϱ₀.term j).ComponentForm) (a : ℕ → ℝ)

/-- **The retained marks of the terms of a run** (Core, the proof of `thm:r-operation`(iii), (iv),
"With this convention at the earlier orders"): those which the steps and the operations make, with
the trivial marks in the components of the first class at every operation (`nextRetainedMarks`). -/
def retainedMarks : (n : ℕ) → (h : n ≤ C.k) → (𝔇.run f₀ a n h).TermMarks h
  | 0, _ => fun _ q ↦ q.1.elim0
  | n + 1, h => 𝔇.nextRetainedMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
      (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) (retainedMarks n (Nat.le_of_succ_le h)) (a n)

theorem retainedMarks_succ (n : ℕ) (h : n + 1 ≤ C.k) :
    𝔇.retainedMarks f₀ a (n + 1) h =
      𝔇.nextRetainedMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h))
        (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) (a n) :=
  rfl

/-- **The retained marks and the marks of the run have the same marks of remaining components** at
the orders `j ≥ H`, if the orders `h` of the operations are at most `H` (Core,
`def:treated-components`(iv)).  A component of the first class has no such mark at the orders which
its operation reads, so that its marks there can be dropped. -/
theorem isRemaining_retainedMarks_iff (n : ℕ) (h : n ≤ C.k) {H : ℕ}
    (hH : ∀ j ≤ n, (𝔇.op j).IsActive C j → (𝔇.op j).oldOrder j ≤ H)
    (i : (𝔇.run f₀ a n h).Index) (q : C.HistorySlot n h) (hq : H ≤ (q.1 : ℕ) + 1) :
    Density.OperationMarks.historyMark.IsRemaining (𝔇.retainedMarks f₀ a n h i q) ↔
      Density.OperationMarks.historyMark.IsRemaining (𝔇.runMarks f₀ a n h i q) := by
  induction n with
  | zero => exact q.1.elim0
  | succ n ih =>
    exact 𝔇.isRemaining_nextRetainedMarks_iff (hH (n + 1) le_rfl)
      (ih (Nat.le_of_succ_le h) fun j hj ↦ hH j (hj.trans n.le_succ)) (a n) i q hq

/-- **The components on which the operations of a run act are read from the retained marks** (Core,
`def:treated-components`).  The order `h` of the operation is at least those of the earlier
operations, which for a tube is `ParameterConstants.TubeSetting.IsRunData.oldOrder_mono` and for the
setting of the construction `RunData.IsConstructionSetting.oldOrder_mono`. -/
theorem oldComponents_retainedMarks (n : ℕ) (h : n + 1 ≤ C.k)
    (hh : (𝔇.op (n + 1)).IsActive C (n + 1) → ∀ j ≤ n, (𝔇.op j).IsActive C j →
      (𝔇.op j).oldOrder j ≤ (𝔇.op (n + 1)).oldOrder (n + 1)) (b : ℝ) :
    𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) b =
      𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b :=
  𝔇.oldComponents_congr_isRemaining
    (fun hact ↦ 𝔇.isRemaining_retainedMarks_iff f₀ a n (Nat.le_of_succ_le h) (hh hact)) b

/-- **The label and the retained marks of a fresh term determine the components on which the
operation acts** (Core, `def:treated-components`): two terms of `F_{n+1} T ϱ_n` with the same label
and the same retained marks have the same components, whatever first-class components their
histories have. -/
theorem oldComponents_eq_of_label_eq_of_freshMarks_eq (n : ℕ) (h : n + 1 ≤ C.k)
    (hh : (𝔇.op (n + 1)).IsActive C (n + 1) → ∀ j ≤ n, (𝔇.op j).IsActive C j →
      (𝔇.op j).oldOrder j ≤ (𝔇.op (n + 1)).oldOrder (n + 1)) (b : ℝ)
    {i i' : (𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).Index}
    (hlabel : ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).term i).label =
      ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).term i').label)
    (hmarks : 𝔇.freshMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) b i =
      𝔇.freshMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) b i') :
    𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b i =
      𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b i' := by
  rw [← 𝔇.oldComponents_retainedMarks f₀ a n h hh b]
  ext X
  refine (Label.mem_markedOldComponents (hn := h)).trans
    (Iff.trans ?_ (Label.mem_markedOldComponents (hn := h)).symm)
  rw [hlabel, hmarks]

/-- **The key of a term of a run**: its label and its retained marks (Core, `def:local-density`, the
proof of `thm:r-operation`(iii), (iv)).  Terms with the same key may differ in the histories of the
components which the operations have integrated out, and in the orientations of the components of
the first class and of the untreated components.  The key is shown to determine, with the sets of
the next step, the components on which the next operation acts (`fresh_eq_of_retainedKey_eq`), not
the kernel of the next step or operation. -/
def retainedKey (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index) :
    Label C n × (C.HistorySlot n h → Density.HistoryMark) :=
  (((𝔇.run f₀ a n h).term i).label, 𝔇.retainedMarks f₀ a n h i)

/-- **The key of the term of origin and the three sets of the step determine the components on which
the operation acts** (Core, `def:treated-components`): two terms of `F_{n+1} T ϱ_n` made with the
same sets `Ω_{n+1}`, `𝖱`, `Λ_{n+1}` from terms of `ϱ_n` with the same key have the same label, the
same retained marks and the same components. -/
theorem fresh_eq_of_retainedKey_eq (n : ℕ) (h : n + 1 ≤ C.k)
    (hh : (𝔇.op (n + 1)).IsActive C (n + 1) → ∀ j ≤ n, (𝔇.op j).IsActive C j →
      (𝔇.op j).oldOrder j ≤ (𝔇.op (n + 1)).oldOrder (n + 1)) (b : ℝ)
    {i i' : (𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).Index}
    (hkey : 𝔇.retainedKey f₀ a n (Nat.le_of_succ_le h)
        (Density.stepOptParent (σ := 𝔇.stepData (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h) i) =
      𝔇.retainedKey f₀ a n (Nat.le_of_succ_le h)
        (Density.stepOptParent (σ := 𝔇.stepData (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h) i'))
    (hr : Density.stepOptRegions (σ := 𝔇.stepData (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h) i =
      Density.stepOptRegions (σ := 𝔇.stepData (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h) i') :
    ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).term i).label =
        ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).term i').label ∧
      𝔇.freshMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
          (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) b i =
        𝔇.freshMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
          (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) b i' ∧
      𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
          (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b i =
        𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
          (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b i' := by
  have hlabel := Density.label_stepOpt_eq (congrArg Prod.fst hkey) hr
  have hmarks := Density.stepOptIndex_eq (s := .historyMark) (a := b) (congrArg Prod.snd hkey) hr
  exact ⟨hlabel, hmarks,
    𝔇.oldComponents_eq_of_label_eq_of_freshMarks_eq f₀ a n h hh b hlabel hmarks⟩

end RunData

/-! ### The runs of a tube -/

/-- **The operations of a run act on the components which the retained marks give**, for every run
with the run data of a tube, among them those of the densities `ϱ^h_n` of a history
(`RunData.oldComponents_retainedMarks`), with no condition on the depths. -/
theorem ParameterConstants.TubeSetting.IsRunData.oldComponents_retainedMarks {L : ℕ}
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    (hR : S.IsRunData 𝔇) {ϱ₀ : Density S.cubeSystem G 0} (f₀ : ∀ j, (ϱ₀.term j).ComponentForm)
    (a : ℕ → ℝ) (h : n + 1 ≤ S.k) (b : ℝ) :
    𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.retainedMarks f₀ a n (Nat.le_of_succ_le h)) b =
      𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b :=
  𝔇.oldComponents_retainedMarks f₀ a n h
    (fun hact _ hj hact' ↦ hR.oldOrder_mono (hj.trans n.le_succ) h hact' hact) b

end CoreLean.WilsonLoop

end
