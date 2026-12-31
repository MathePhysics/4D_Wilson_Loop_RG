module

public import CoreLean.WilsonLoop.Core.ROperationMean
public import CoreLean.WilsonLoop.Core.SmallOldLocality
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.PiecewiseFamily

/-!
# The index of a term after an operation

`def:local-density` and `lem:operation-gluing` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) for one term.  A term with the label `ℓ` and the index
`𝔥`, a function on the pairs `(i, □)`, gives with every choice of the operation of the order `n` a
term of `𝐑ϱ`.  Its index is `𝔥`, joined, at the cubes of `𝗌_n` in a component `X` which the
operation may treat, with the marks of the operation: whether `X` is treated, whether it is of the
first class, and its orientation `r_X`.

## Main definitions

* `CoreLean.WilsonLoop.Label.operationAnswers`: the answers of a component for a choice.
* `CoreLean.WilsonLoop.Density.OperationMarks`: the marks of an operation joined to the marks of the
  indices; `Density.HistoryMark`: marks which carry those of the steps and of the operations.
* `Density.OperationMarks.PlainAt`, `Density.OperationMarks.PlainOn`: indices without marks of an
  operation at the order `n`, or at the orders in a set.
* `CoreLean.WilsonLoop.Label.operationIndex`: the index of the new term.

## Main statements

* `Label.index_eq_of_operationIndex_eq`, `Label.eq_of_operationIndex_eq`: the new index determines
  the old one, the answers of the components, and the choice.
* `Label.mem_region_iff_of_operationIndex_eq`: the treated regions are read from the new index.

## Implementation notes

* **A label and a function.**  The new index is formed from the label and the old index of one term,
  without the density and without the injectivity of its indexing (`Density.HistoryIndexing`): the
  marks of the terms can then be carried along a run of densities which starts from any density.
* **The components which the operation may treat.**  They are a set `S` of small and old
  components, as for `Density.rCoreMeanOn`.  In the Core they are those with the condition (iv) of
  `def:treated-components`, which `Label.IsSmallOld` leaves out, and the marks of the operation are
  at the cubes of these components.
* **The orientations.**  The Core records `r_X` in the second case only.  The terms of
  `Density.rCoreMeanOn` are indexed by the orientations of all the components which the operation
  may treat, the mean over `r` being taken term by term, so `r_X` is recorded in every case;
  otherwise different terms would have the same index.
* **The components of the first class** keep their marks, as in `lem:operation-gluing`: `𝐑ϱ` has a
  term for every term of `ϱ` and every choice, and these would have the same index otherwise.  The
  density after the exponentiation (`thm:r-operation`(iii), (iv)) has other terms, whose index is
  this one with `𝒳₁ = ∅` (`Core/OldOperationMarks.lean`, implementation notes).

## References

* Core, `def:local-density`, `lem:operation-gluing`, `prop:operation-locality`, `def:r-operation`,
  `def:treated-components`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

/-! ### The answers of a component -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n} {P : OperationParams}
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {S' : Finset (Finset (C.pi n ℓ'.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The answers of a component for a choice of the operation** (Core, `lem:operation-gluing`):
whether `X ∈ 𝒳`, whether `X ∈ 𝒳₁`, and the orientation `r_X`. -/
def operationAnswers (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : Bool × Bool × SignedPerm (Fin 4) :=
  (decide (X ∈ p.2.choice.treated), decide (X ∈ p.2.choice.first), p.1.extend X)

theorem operationAnswers_eq_iff {p : ℓ.Orientations S × ℓ.SmallOldChoice P S}
    {p' : ℓ'.Orientations S' × ℓ'.SmallOldChoice P S'} {Y : Finset (C.pi n ℓ'.ord_le).Idx} :
    operationAnswers p X = operationAnswers p' Y ↔
      (X ∈ p.2.choice.treated ↔ Y ∈ p'.2.choice.treated) ∧
        (X ∈ p.2.choice.first ↔ Y ∈ p'.2.choice.first) ∧ p.1.extend X = p'.1.extend Y := by
  simp only [operationAnswers, Prod.mk.injEq, decide_eq_decide]

/-- A choice of the operation is determined by its answers at the components which the operation may
treat. -/
theorem eq_of_operationAnswers_eq {p p' : ℓ.Orientations S × ℓ.SmallOldChoice P S}
    (h : ∀ X ∈ S, operationAnswers p X = operationAnswers p' X) : p = p' := by
  have h := fun X hX ↦ operationAnswers_eq_iff.1 (h X hX)
  refine Prod.ext (funext fun X ↦ ?_) (SmallOldChoice.ext ?_ ?_)
  · simpa using (h X X.2).2.2
  · ext X
    exact ⟨fun hX ↦ (h X (p.2.treated_subset hX)).1.1 hX,
      fun hX ↦ (h X (p'.2.treated_subset hX)).1.2 hX⟩
  · ext X
    exact ⟨fun hX ↦ (h X (p.2.treated_subset (p.2.choice.first_subset hX))).2.1.1 hX,
      fun hX ↦ (h X (p'.2.treated_subset (p'.2.choice.first_subset hX))).2.1.2 hX⟩

open Classical in
/-- **Two choices of the operation can be glued**: a choice which has the answers of `p₁` at the
components of `S` with the property `T` and those of `p₂` at the others. -/
theorem exists_operationAnswers_eq (hS : S ⊆ ℓ.smallOldComponents P) {ℓ₁ ℓ₂ : Label C n}
    {S₁ : Finset (Finset (C.pi n ℓ₁.ord_le).Idx)} {S₂ : Finset (Finset (C.pi n ℓ₂.ord_le).Idx)}
    (T : Finset (C.pi n ℓ.ord_le).Idx → Prop)
    (p₁ : ℓ₁.Orientations S₁ × ℓ₁.SmallOldChoice P S₁)
    (p₂ : ℓ₂.Orientations S₂ × ℓ₂.SmallOldChoice P S₂) :
    ∃ p : ℓ.Orientations S × ℓ.SmallOldChoice P S, ∀ X ∈ S,
      operationAnswers p X = if T X then operationAnswers p₁ X else operationAnswers p₂ X := by
  refine ⟨⟨fun X ↦ if T X then p₁.1.extend X else p₂.1.extend X,
    { choice := RChoice.ofSmallOld P S
        (S.filter fun X ↦ if T X then X ∈ p₁.2.choice.treated else X ∈ p₂.2.choice.treated)
        (S.filter fun X ↦ if T X then X ∈ p₁.2.choice.first else X ∈ p₂.2.choice.first)
        (fun X hX ↦ mem_smallOldComponents.1 (hS (mem_filter.1 hX).1)) (filter_subset _ _)
        (fun X hX ↦ ?_)
      treatsSmallOld := RChoice.treatsSmallOld_ofSmallOld P _ _ _ _ _ _
      treatable_eq := rfl }⟩, fun X hX ↦ ?_⟩
  · obtain ⟨hX, h⟩ := mem_filter.1 hX
    refine mem_filter.2 ⟨hX, ?_⟩
    split_ifs at h ⊢
    exacts [p₁.2.choice.first_subset h, p₂.2.choice.first_subset h]
  · by_cases hT : T X <;> simp [operationAnswers, RChoice.ofSmallOld, hX, hT]

end Label

/-! ### The marks of an operation -/

namespace Density

/-- **The marks of an operation** (Core, `def:local-density`) among the marks `A` with the trivial
mark `a₀`: the marks `plain` which carry none, among them `a₀`, and the mark `mark a o` which a
plain mark `a` and the answers `o` of a component which the operation may treat give: whether it is
treated, whether it is of the first class, and its orientation (`Label.operationAnswers`). -/
structure OperationMarks (A : Type) (a₀ : A) where
  /-- The marks without a mark of an operation. -/
  plain : Set A
  /-- The trivial mark is one of them. -/
  trivial_mem : a₀ ∈ plain
  /-- The mark `a` joined with the answers `o`. -/
  mark : A → Bool × Bool × SignedPerm (Fin 4) → A
  /-- The joined mark determines the plain mark and the answers. -/
  injOn_mark : Set.InjOn (Function.uncurry mark) (plain ×ˢ Set.univ)
  /-- A joined mark is not plain. -/
  mark_notMem : ∀ a ∈ plain, ∀ o, mark a o ∉ plain

/-- **The marks of a step and of an operation** (Core, `def:local-density`): the answers of a cube
to `□ ⊆ Ω_i`, `□ ∈ 𝖱`, `□ ⊆ Λ_i`, and, in a component which the operation may treat, the answers for
the operation.  It is a finite set. -/
abbrev HistoryMark : Type := (Bool × Bool × Bool) × Option (Bool × Bool × SignedPerm (Fin 4))

/-- The trivial mark is that of a cube which lies in `Ω_i` and in `Λ_i`, not in `𝖱`, and in no
component which the operation may treat. -/
def HistoryMark.trivial : HistoryMark := ((true, false, true), none)

/-- The marks of a step among the marks `HistoryMark`. -/
def StepMarks.historyMark : StepMarks HistoryMark .trivial where
  mark := ⟨fun a ↦ (a, none), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  mark_trivial := rfl

/-- The marks of an operation among the marks `HistoryMark`. -/
def OperationMarks.historyMark : OperationMarks HistoryMark .trivial where
  plain := {a | a.2 = none}
  trivial_mem := rfl
  mark a o := (a.1, some o)
  injOn_mark := by
    rintro ⟨⟨a, x⟩, o⟩ ⟨ha, -⟩ ⟨⟨b, y⟩, o'⟩ ⟨hb, -⟩ h
    obtain rfl : x = none := ha
    obtain rfl : y = none := hb
    simp only [Function.uncurry_apply_pair, Prod.mk.injEq, Option.some.injEq] at h
    rw [h.1, h.2]
  mark_notMem a _ o h := by simp at h

/-- The marks of a step among `HistoryMark` are plain. -/
theorem StepMarks.historyMark_mem_plain (b : Bool × Bool × Bool) :
    StepMarks.historyMark.mark b ∈ OperationMarks.historyMark.plain :=
  rfl

end Density

/-! ### The index of a term after an operation -/

/-- **An index without marks of an operation at the order `n`** (Core, `def:local-density`): the
index of a term of a fresh density of the order `n`. -/
def Density.OperationMarks.PlainAt {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A}
    (m : OperationMarks A a₀) (𝔥 : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 = n → 𝔥 q ∈ m.plain

/-- **An index without marks of an operation at the orders in `O`** (Core, `def:local-density`):
the operations of these orders have neither treated nor left a component of the term.  At `O = {n}`
it is `PlainAt` (`plainOn_singleton_iff`). -/
def Density.OperationMarks.PlainOn {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A}
    (m : OperationMarks A a₀) (O : Set ℕ) (𝔥 : C.HistorySlot n hn → A) : Prop :=
  ∀ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 ∈ O → 𝔥 q ∈ m.plain

/-- An index is without marks of an operation at the order `n` alone iff it is `PlainAt`. -/
theorem Density.OperationMarks.plainOn_singleton_iff {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}
    {A : Type} {a₀ : A} {m : OperationMarks A a₀} {𝔥 : C.HistorySlot n hn → A} :
    m.PlainOn {n} 𝔥 ↔ m.PlainAt 𝔥 :=
  Iff.rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k} {A : Type} {a₀ : A} {P : OperationParams}
  (ℓ : Label C n) (m : Density.OperationMarks A a₀) (𝔥 : C.HistorySlot n hn → A)
  {S : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The index of the term after an operation** (Core, `lem:operation-gluing`) which a term with
the label `ℓ` and the index `𝔥` and a choice of the orientations and of the sets `𝒳₁ ⊆ 𝒳` give: the
index `𝔥`, joined at the pairs `(n, □)` with `□` in a component of the set `S` of those which the
operation may treat with the answers of this component. -/
def operationIndex (p : ℓ.Orientations S × ℓ.SmallOldChoice P S) (q : C.HistorySlot n hn) : A :=
  Function.piecewiseFamily
    (fun X q ↦ X ∈ S ∧ (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X)
    (fun X q ↦ m.mark (𝔥 q) (operationAnswers p X)) 𝔥 q

variable {ℓ m 𝔥} {ℓ' : Label C n} {𝔥' : C.HistorySlot n hn → A}
  {S' : Finset (Finset (C.pi n ℓ'.ord_le).Idx)} {p : ℓ.Orientations S × ℓ.SmallOldChoice P S}
  {p' : ℓ'.Orientations S' × ℓ'.SmallOldChoice P S'} {q : C.HistorySlot n hn}

theorem operationIndex_of_forall_not
    (h : ∀ X ∈ S, (q.1 : ℕ) + 1 = n → ¬ q.sites ⊆ (C.pi n hn).unionSites X) :
    ℓ.operationIndex m 𝔥 p q = 𝔥 q :=
  Function.piecewiseFamily_of_forall_not fun X ⟨hX, hq, hqX⟩ ↦ h X hX hq hqX

section

variable (hS : S ⊆ ℓ.smallOldComponents P)

include hS

theorem operationIndex_of_mem {X : Finset (C.pi n hn).Idx} (hq : (q.1 : ℕ) + 1 = n)
    (hX : X ∈ S) (hqX : q.sites ⊆ (C.pi n hn).unionSites X) :
    ℓ.operationIndex m 𝔥 p q = m.mark (𝔥 q) (operationAnswers p X) := by
  obtain ⟨x, hx⟩ := q.sites_nonempty
  exact Function.piecewiseFamily_of_unique ⟨hX, hq, hqX⟩ fun Y ⟨hY, _, hqY⟩ ↦
    (mem_smallOldComponents.1 (hS hY)).eq_of_mem (mem_smallOldComponents.1 (hS hX)) (hqY hx)
      (hqX hx)

/-- Where the new index is trivial, so is the old one. -/
theorem index_eq_of_operationIndex_eq_trivial (h𝔥 : m.PlainAt 𝔥)
    (h : ℓ.operationIndex m 𝔥 p q = a₀) : 𝔥 q = a₀ := by
  by_cases H : ∃ X ∈ S, (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
  · obtain ⟨X, hX, hq, hqX⟩ := H
    rw [operationIndex_of_mem hS hq hX hqX] at h
    refine absurd ?_ (m.mark_notMem _ (h𝔥 q hq) (operationAnswers p X))
    rw [h]
    exact m.trivial_mem
  · push Not at H
    rwa [operationIndex_of_forall_not H] at h

variable (hS' : S' ⊆ ℓ'.smallOldComponents P)

include hS'

/-- Two new indices agree at a pair if the old ones do and the components with its cube which the
operation may treat are the same, with the same answers. -/
theorem operationIndex_congr (h : 𝔥 q = 𝔥' q)
    (hiff : ∀ X, q.sites ⊆ (C.pi n hn).unionSites X → (X ∈ S ↔ X ∈ S'))
    (hans : ∀ X ∈ S, q.sites ⊆ (C.pi n hn).unionSites X →
      operationAnswers p X = operationAnswers p' X) :
    ℓ.operationIndex m 𝔥 p q = ℓ'.operationIndex m 𝔥' p' q := by
  by_cases H : ∃ X ∈ S, (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
  · obtain ⟨X, hX, hq, hqX⟩ := H
    rw [operationIndex_of_mem hS hq hX hqX, operationIndex_of_mem hS' hq ((hiff X hqX).1 hX) hqX,
      h, hans X hX hqX]
  · push Not at H
    rw [operationIndex_of_forall_not H, operationIndex_of_forall_not fun X hX hq hqX ↦
      H X ((hiff X hqX).2 hX) hq hqX, h]

variable (h𝔥 : m.PlainAt 𝔥) (h𝔥' : m.PlainAt 𝔥')

include h𝔥 h𝔥'

/-- **The new index determines the old one and the answers of the components** which the operation
may treat. -/
theorem index_eq_of_operationIndex_eq
    (h : ℓ.operationIndex m 𝔥 p q = ℓ'.operationIndex m 𝔥' p' q) :
    𝔥 q = 𝔥' q ∧ ∀ X ∈ S, (q.1 : ℕ) + 1 = n → q.sites ⊆ (C.pi n hn).unionSites X →
      ∃ X' ∈ S', q.sites ⊆ (C.pi n hn).unionSites X' ∧
        operationAnswers p X = operationAnswers p' X' := by
  have hmark : ∀ {o o'}, (q.1 : ℕ) + 1 = n → m.mark (𝔥 q) o = m.mark (𝔥' q) o' →
      𝔥 q = 𝔥' q ∧ o = o' := fun {o o'} hq h ↦ Prod.mk.inj (m.injOn_mark (x₁ := (𝔥 q, o))
    (x₂ := (𝔥' q, o')) ⟨h𝔥 q hq, trivial⟩ ⟨h𝔥' q hq, trivial⟩ h)
  by_cases H : ∃ X ∈ S, (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
  · obtain ⟨X, hX, hq, hqX⟩ := H
    rw [operationIndex_of_mem hS hq hX hqX] at h
    by_cases H' : ∃ X ∈ S', (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
    · obtain ⟨X', hX', -, hqX'⟩ := H'
      rw [operationIndex_of_mem hS' hq hX' hqX'] at h
      obtain ⟨h, ho⟩ := hmark hq h
      obtain ⟨x, hx⟩ := q.sites_nonempty
      refine ⟨h, fun Y hY _ hqY ↦ ⟨X', hX', hqX', ?_⟩⟩
      rw [(mem_smallOldComponents.1 (hS hY)).eq_of_mem (mem_smallOldComponents.1 (hS hX))
        (hqY hx) (hqX hx), ho]
    · push Not at H'
      rw [operationIndex_of_forall_not H'] at h
      exact absurd (h ▸ h𝔥' q hq) (m.mark_notMem _ (h𝔥 q hq) _)
  · push Not at H
    refine ⟨?_, fun X hX hq hqX ↦ absurd hqX (H X hX hq)⟩
    rw [operationIndex_of_forall_not H] at h
    by_cases H' : ∃ X ∈ S', (q.1 : ℕ) + 1 = n ∧ q.sites ⊆ (C.pi n hn).unionSites X
    · obtain ⟨X', hX', hq, hqX'⟩ := H'
      rw [operationIndex_of_mem hS' hq hX' hqX'] at h
      exact absurd (h ▸ h𝔥 q hq) (m.mark_notMem _ (h𝔥' q hq) _)
    · push Not at H'
      rwa [operationIndex_of_forall_not H'] at h

/-- A treated component with the site `x` gives one of the other choice, if the new indices agree at
the pairs with `x` in their cube. -/
private theorem exists_treated_of_operationIndex_eq {x : Site C.size}
    (h : ∀ q : C.HistorySlot n hn, x ∈ q.sites →
      ℓ.operationIndex m 𝔥 p q = ℓ'.operationIndex m 𝔥' p' q)
    {X : Finset (C.pi n hn).Idx} (hX : X ∈ p.2.choice.treated)
    (hxX : x ∈ (C.pi n hn).unionSites X) :
    ∃ X' ∈ p'.2.choice.treated, x ∈ (C.pi n hn).unionSites X' ∧
      (X ∈ p.2.choice.first → X' ∈ p'.2.choice.first) := by
  have hXs := p.2.treatsSmallOld X hX
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn hXs.one_le x
  obtain ⟨X', -, hqX', ho⟩ := (index_eq_of_operationIndex_eq hS hS' h𝔥 h𝔥' (h q hxq)).2 X
    (p.2.treated_subset hX) hq ((q.sites_subset_iff_of_mem hxq hXs.isUnion_r).2 hxX)
  have ho := operationAnswers_eq_iff.1 ho
  exact ⟨X', ho.1.1 hX, hqX' hxq, ho.2.1.1⟩

/-- **The treated components which contain a site are read from the new index** at the pairs with
the site in their cube (Core, the proof of `prop:operation-locality`). -/
theorem mem_region_iff_of_operationIndex_eq {x : Site C.size}
    (h : ∀ q : C.HistorySlot n hn, x ∈ q.sites →
      ℓ.operationIndex m 𝔥 p q = ℓ'.operationIndex m 𝔥' p' q) :
    (x ∈ p.2.choice.region ↔ x ∈ p'.2.choice.region) ∧
      (x ∈ p.2.choice.firstRegion ↔ x ∈ p'.2.choice.firstRegion) := by
  have h' := fun q hq ↦ (h q hq).symm
  simp only [RChoice.mem_region, RChoice.mem_firstRegion]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rintro ⟨X, hX, hxX⟩
  · obtain ⟨X', hX', hxX', -⟩ := exists_treated_of_operationIndex_eq hS hS' h𝔥 h𝔥' h hX hxX
    exact ⟨X', hX', hxX'⟩
  · obtain ⟨X', hX', hxX', -⟩ := exists_treated_of_operationIndex_eq hS' hS h𝔥' h𝔥 h' hX hxX
    exact ⟨X', hX', hxX'⟩
  · obtain ⟨X', -, hxX', hX'⟩ := exists_treated_of_operationIndex_eq hS hS' h𝔥 h𝔥' h
      (p.2.choice.first_subset hX) hxX
    exact ⟨X', hX' hX, hxX'⟩
  · obtain ⟨X', -, hxX', hX'⟩ := exists_treated_of_operationIndex_eq hS' hS h𝔥' h𝔥 h'
      (p'.2.choice.first_subset hX) hxX
    exact ⟨X', hX' hX, hxX'⟩

end

/-- **The new index determines the choice of the operation** (Core, `lem:operation-gluing`). -/
theorem eq_of_operationIndex_eq {p p' : ℓ.Orientations S × ℓ.SmallOldChoice P S}
    (hS : S ⊆ ℓ.smallOldComponents P) (h𝔥 : m.PlainAt 𝔥)
    (h : ℓ.operationIndex m 𝔥 p = ℓ.operationIndex m 𝔥 p') : p = p' := by
  refine eq_of_operationAnswers_eq fun X hXS ↦ ?_
  have hX := mem_smallOldComponents.1 (hS hXS)
  obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents hX.mem_largeComponents
  have hx : (C.pi n hn).centre c ∈ (C.pi n hn).unionSites X :=
    mem_unionSites.2 (by rwa [cubeOf_centre])
  obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn hX.one_le ((C.pi n hn).centre c)
  obtain ⟨X', hX', hqX', ho⟩ := (index_eq_of_operationIndex_eq hS hS h𝔥 h𝔥 (congrFun h q)).2 X hXS
    hq ((q.sites_subset_iff_of_mem hxq hX.isUnion_r).2 hx)
  rw [ho, hX.eq_of_mem (mem_smallOldComponents.1 (hS hX')) hx (hqX' hxq)]

end Label

end WilsonLoop

end CoreLean
