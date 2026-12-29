module

public import CoreLean.WilsonLoop.Core.DensitySeeds
public import CoreLean.WilsonLoop.Core.OperationIndex

/-!
# The marks of the earlier operations in a small and old component

The condition (iv) of `def:treated-components` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) on
a small and old component `X` of the order `n` concerns the formation of the term: for
`h ≤ j < n` the operation of the order `j` has left no small and old component of its label which
lies in `X` untreated, and has made none of them a component of the second class.  An index of a
density records what the operations did (`def:local-density`), and this file states the condition on
the marks at the slots in `X`.

## Main definitions

* `CoreLean.WilsonLoop.Density.OperationMarks.IsRemaining`: the marks of a component which an
  operation has left in the region of large fields, untreated or of the second class.
* `CoreLean.WilsonLoop.CubeSystem.HasNoRemainingMarks`: the condition (iv) for an index and a union
  `X` of cubes of `π_n`.
* `CoreLean.WilsonLoop.CubeSystem.HistorySeed.oldSeeds`: the seeds with the condition (iv).

## Main statements

* `Label.isRemaining_operationIndex_iff`: the marks of an operation at its own
  order are of this kind at the slots in the components which it has left untreated or made
  components of the second class, and at no others.
* `Label.isRemaining_operationIndex_iff_notMem_plain`, `CubeSystem.hasNoRemainingMarks_iff_plain`:
  for indices in which the operations have recorded no component of the first class, the condition
  says that they have set no mark in `X`.
* `CubeSystem.HasNoRemainingMarks.congr`: the condition is decided by the marks at the slots in `X`.
* `CubeSystem.HistorySeed.mem_oldSeeds_iff`: for the seeds of a term it is a condition on the seed.
* `Density.HistoryIndexing.IsSeedTerm.hasNoRemainingMarks`: the components of an admissible family
  satisfy it in the term of the family.

## Implementation notes

* **The components of the earlier labels.**  The Core speaks of the small and old components of the
  order `j` which lie in `X`.  The condition here is about the cubes of `𝗌_j` which lie in `X`.  The
  two are the same if the operations of the earlier orders have asked the condition
  (`CubeSystem.RemainingMarksIn.hasNoRemainingMarks_iff` in `Core/OldOperationComponents`): then a
  remaining component which meets `X` lies in `X`.
* **The first class, and two indexings of `𝐑ϱ`.**  The Core indexes the terms of `𝐑ϱ` in two ways.
  `lem:operation-gluing` has one term for every term of `ϱ` and all sets `𝒳₁ ⊆ 𝒳`, and its index
  keeps the marks of the components of `𝒳₁` and those of `ϱ` in them; without them two terms would
  have the same index.  This is `Label.operationIndex`.  The exponentiation (the proof of
  `thm:r-operation`(iii), (iv)) sums over the families `𝒳₁` and has one term for every term `𝔫` of
  `ϱ` and every set of components of the second class, with the index of `𝔫` and the marks of the
  choice with `𝒳₁ = ∅`; so a component of the first class leaves no mark.  The condition here is
  right for both: a component of the first class satisfies it, with its mark or without one.
  Only for the second indexing does it say that the operations have set no mark in `X`
  (`Label.isRemaining_operationIndex_iff_notMem_plain`, `CubeSystem.hasNoRemainingMarks_iff_plain`).
  The proof of `lem:operation-seeds`(iii) uses this when it counts the seeds with a given component
  by the marks of the orders up to `h`; so that count is about densities with the second indexing,
  and does not apply to a density `𝐑ϱ` before its terms are summed.

## References

* Core, `def:treated-components`(iv), `def:local-density`, `def:r-operation`(ii),
  `lem:operation-gluing`, `lem:local-density-seeds`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

/-! ### The marks -/

namespace Density.OperationMarks

variable {A : Type} {a₀ : A} (m : OperationMarks A a₀)

/-- **The mark of a component which an operation has left in the region of large fields** (Core,
`def:treated-components`(iv)): a mark joined with the answers of a component which is not of the
first class, hence untreated or of the second class. -/
def IsRemaining (a : A) : Prop := ∃ b ∈ m.plain, ∃ o, m.mark b o = a ∧ o.2.1 = false

variable {m}

theorem not_isRemaining_of_mem_plain {a : A} (ha : a ∈ m.plain) : ¬m.IsRemaining a := by
  rintro ⟨b, hb, o, rfl, -⟩
  exact m.mark_notMem b hb o ha

theorem isRemaining_mark_iff {b : A} (hb : b ∈ m.plain) {o : Bool × Bool × SignedPerm (Fin 4)} :
    m.IsRemaining (m.mark b o) ↔ o.2.1 = false := by
  refine ⟨?_, fun ho ↦ ⟨b, hb, o, rfl, ho⟩⟩
  rintro ⟨b', hb', o', h, ho'⟩
  have := m.injOn_mark (x₁ := (b', o')) (x₂ := (b, o)) ⟨hb', trivial⟩ ⟨hb, trivial⟩ h
  rwa [← (Prod.mk.inj this).2]

end Density.OperationMarks

/-! ### The condition on an index -/

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A}

/-- **The condition (iv) of `def:treated-components`** (Core) for an index `𝔥` and a union `X` of
cubes of `π_n`: for `h ≤ j < n` no slot `(j, □)` with `□` in `X` has the mark of a component which
the operation of the order `j` has left untreated or made a component of the second class. -/
def HasNoRemainingMarks (m : Density.OperationMarks A a₀) (P : OperationParams)
    (X : Finset (C.pi n hn).Idx) (𝔥 : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, q.sites ⊆ (C.pi n hn).unionSites X →
    P.oldOrder n ≤ (q.1 : ℕ) + 1 → (q.1 : ℕ) + 1 < n → ¬m.IsRemaining (𝔥 q)

variable {m : Density.OperationMarks A a₀} {P : OperationParams} {X : Finset (C.pi n hn).Idx}
  {𝔥 𝔥' : C.HistorySlot n hn → A}

/-- **The condition (iv) is decided by the marks at the slots in `X`** (Core, the proof of
`lem:local-density-seeds`(i)). -/
theorem HasNoRemainingMarks.congr (h : C.AgreeOn ((C.pi n hn).unionSites X) 𝔥 𝔥') :
    C.HasNoRemainingMarks m P X 𝔥 ↔ C.HasNoRemainingMarks m P X 𝔥' :=
  forall_congr' fun q ↦ forall_congr' fun hq ↦ by rw [h hq]

/-- **The condition (iv) where the operations have recorded no component of the first class**
(Core, the proof of `lem:operation-seeds`(iii): "the operations of the orders `h, …, n − 1` have set
no mark in `X`"): if every mark of an operation is that of a remaining component, the condition says
that there are no marks of these operations at the slots in `X`. -/
theorem hasNoRemainingMarks_iff_plain (h : ∀ q, m.IsRemaining (𝔥 q) ↔ 𝔥 q ∉ m.plain) :
    C.HasNoRemainingMarks m P X 𝔥 ↔ ∀ q : C.HistorySlot n hn,
      q.sites ⊆ (C.pi n hn).unionSites X → P.oldOrder n ≤ (q.1 : ℕ) + 1 → (q.1 : ℕ) + 1 < n →
        𝔥 q ∈ m.plain := by
  simp only [HasNoRemainingMarks, h, not_not]

namespace HistorySeed

variable (m P) in
/-- **The seeds with the condition (iv)** of `def:treated-components` (Core), as a condition on
their marks: the set `𝒮` of `Density.HistoryIndexing.IsSeedTerm`. -/
def oldSeeds : Set (C.HistorySeed n hn A) :=
  {σ | ∀ q, P.oldOrder n ≤ (q.1.1 : ℕ) + 1 → (q.1.1 : ℕ) + 1 < n → ¬m.IsRemaining (σ.marks q)}

/-- A seed has the condition (iv) iff its component has it for the indices with its marks. -/
theorem mem_oldSeeds_iff {σ : C.HistorySeed n hn A}
    (h : ∀ q (hq : q.sites ⊆ (C.r n hn).unionSites σ.cubes), 𝔥 q = σ.marks ⟨q, hq⟩) :
    σ ∈ oldSeeds m P ↔ C.HasNoRemainingMarks m P σ.component 𝔥 := by
  have hc : (C.pi n hn).unionSites σ.component = (C.r n hn).unionSites σ.cubes :=
    unionSites_refine (C.pi_side_dvd_r hn) _
  simp only [HasNoRemainingMarks, hc]
  exact ⟨fun hσ q hq ↦ h q hq ▸ hσ ⟨q, hq⟩, fun hσ q ↦ h q.1 q.2 ▸ hσ q.1 q.2⟩

end HistorySeed

end CubeSystem

/-! ### The seeds of a density -/

namespace Density.HistoryIndexing

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} {A : Type}
  {I : ϱ.HistoryIndexing hn A} {m : OperationMarks A I.trivialMark} {P : OperationParams}

/-- **The components of an admissible family satisfy the condition (iv)** of
`def:treated-components` in the term of the family (Core, `lem:local-density-seeds`). -/
theorem IsSeedTerm.hasNoRemainingMarks {t₀ t : ϱ.Index} {F : Finset (C.HistorySeed n hn A)}
    (h : I.IsSeedTerm P (CubeSystem.HistorySeed.oldSeeds m P) t₀ F t) {σ : C.HistorySeed n hn A}
    (hσ : σ ∈ F) : C.HasNoRemainingMarks m P σ.component (I.index t) :=
  (CubeSystem.HistorySeed.mem_oldSeeds_iff (h.index_of_mem σ hσ)).1 (h.mem_seeds σ hσ)

end Density.HistoryIndexing

/-! ### The marks of an operation -/

/-- **The marks of an operation at its own order** (Core, `def:local-density`,
`def:treated-components`(iv)): in the index of a term of `𝐑ϱ` the mark at a slot of the order `n` is
that of a remaining component iff its cube lies in a component which the operation may treat and
which is not of the first class. -/
theorem Label.isRemaining_operationIndex_iff {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type}
    {a₀ : A} {P : OperationParams} {ℓ : Label C n} {m : Density.OperationMarks A a₀}
    {𝔥 : C.HistorySlot n hn → A} {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (hS : S ⊆ ℓ.smallOldComponents P) (h𝔥 : m.PlainAt 𝔥)
    {p : ℓ.Orientations S × ℓ.SmallOldChoice P S} {q : C.HistorySlot n hn}
    (hq : (q.1 : ℕ) + 1 = n) :
    m.IsRemaining (ℓ.operationIndex m 𝔥 p q) ↔
      ∃ X ∈ S, q.sites ⊆ (C.pi n hn).unionSites X ∧ X ∉ p.2.choice.first := by
  have hp := h𝔥 q hq
  by_cases H : ∃ X ∈ S, q.sites ⊆ (C.pi n hn).unionSites X
  · obtain ⟨X, hX, hqX⟩ := H
    rw [operationIndex_of_mem hS hq hX hqX, Density.OperationMarks.isRemaining_mark_iff hp]
    simp only [operationAnswers, decide_eq_false_iff_not]
    refine ⟨fun h ↦ ⟨X, hX, hqX, h⟩, ?_⟩
    rintro ⟨X', hX', hqX', h⟩
    obtain ⟨x, hx⟩ := q.sites_nonempty
    rwa [(mem_smallOldComponents.1 (hS hX)).eq_of_mem (mem_smallOldComponents.1 (hS hX')) (hqX hx)
      (hqX' hx)]
  · push Not at H
    rw [operationIndex_of_forall_not fun X hX _ ↦ H X hX]
    exact iff_of_false (Density.OperationMarks.not_isRemaining_of_mem_plain hp)
      fun ⟨X, hX, hqX, _⟩ ↦ H X hX hqX

/-- **With no component of the first class every mark of the operation is that of a remaining
component** (Core, `lem:operation-gluing` with `𝒳₁ = ∅`, by which the proof of `thm:r-operation`
indexes the terms after the exponentiation). -/
theorem Label.isRemaining_operationIndex_iff_notMem_plain {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}
    {A : Type} {a₀ : A} {P : OperationParams} {ℓ : Label C n} {m : Density.OperationMarks A a₀}
    {𝔥 : C.HistorySlot n hn → A} {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (hS : S ⊆ ℓ.smallOldComponents P) (h𝔥 : m.PlainAt 𝔥)
    {p : ℓ.Orientations S × ℓ.SmallOldChoice P S} (hp : p.2.choice.first = ∅)
    {q : C.HistorySlot n hn} (hq : (q.1 : ℕ) + 1 = n) :
    m.IsRemaining (ℓ.operationIndex m 𝔥 p q) ↔ ℓ.operationIndex m 𝔥 p q ∉ m.plain := by
  refine ⟨fun h h' ↦ Density.OperationMarks.not_isRemaining_of_mem_plain h' h, fun h ↦ ?_⟩
  rw [isRemaining_operationIndex_iff hS h𝔥 hq]
  by_contra! H
  refine h ?_
  rw [operationIndex_of_forall_not fun X hX _ hqX ↦ notMem_empty X (hp ▸ H X hX hqX)]
  exact h𝔥 q hq

end CoreLean.WilsonLoop
