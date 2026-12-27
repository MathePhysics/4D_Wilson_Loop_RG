module

public import Mathlib.Data.Finset.Sum
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Functions on the elements of `s.disjSum t` and of `s.map f`

A function on the elements of `s.disjSum t`, a finite set of `κ ⊕ κ'`, is the pair of its
restrictions to `s` and to `t` (`MeasurableEquiv.piFinsetDisjSum`); a function on the elements of
`s.map f` is a function on those of `s` (`MeasurableEquiv.piFinsetMap`).  Both preserve the product
measures.

## Main definitions

* `Finset.disjSumEquiv`: the elements of `s.disjSum t` as those of `s` and those of `t`.
* `MeasurableEquiv.piFinsetDisjSum`: a function on the elements of `s.disjSum t` as a pair of
  functions on the elements of `s` and of `t`.
* `MeasurableEquiv.piFinsetMap`: a function on the elements of `s.map f` as a function on those
  of `s`.

## Main statements

* `MeasureTheory.measurePreserving_piFinsetDisjSum`, `MeasureTheory.measurePreserving_piFinsetMap`:
  they preserve the product measures.
-/

@[expose] public section

open MeasureTheory

namespace Finset

variable {κ κ' : Type*}

/-- **The elements of `s.disjSum t`** as the elements of `s` and those of `t`. -/
def disjSumEquiv (s : Finset κ) (t : Finset κ') : s ⊕ t ≃ s.disjSum t where
  toFun
    | .inl a => ⟨.inl a, inl_mem_disjSum.2 a.2⟩
    | .inr b => ⟨.inr b, inr_mem_disjSum.2 b.2⟩
  invFun
    | ⟨.inl a, h⟩ => .inl ⟨a, inl_mem_disjSum.1 h⟩
    | ⟨.inr b, h⟩ => .inr ⟨b, inr_mem_disjSum.1 h⟩
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨a | b, h⟩ <;> rfl

@[simp]
theorem disjSumEquiv_inl (s : Finset κ) (t : Finset κ') (a : s) :
    s.disjSumEquiv t (.inl a) = ⟨.inl a, inl_mem_disjSum.2 a.2⟩ :=
  rfl

@[simp]
theorem disjSumEquiv_inr (s : Finset κ) (t : Finset κ') (b : t) :
    s.disjSumEquiv t (.inr b) = ⟨.inr b, inr_mem_disjSum.2 b.2⟩ :=
  rfl

end Finset

namespace MeasurableEquiv

variable {κ κ' : Type*}

section DisjSum

variable (α : κ ⊕ κ' → Type*) [∀ i, MeasurableSpace (α i)] (s : Finset κ) (t : Finset κ')

/-- **A function on the elements of `s.disjSum t`** as the pair of its restrictions to `s` and to
`t`. -/
def piFinsetDisjSum :
    ((i : s.disjSum t) → α i.1) ≃ᵐ ((i : s) → α (.inl i)) × ((i : t) → α (.inr i)) :=
  (piCongrLeft (fun i : s.disjSum t ↦ α i.1) (s.disjSumEquiv t)).symm.trans
    (sumPiEquivProdPi fun i ↦ α (s.disjSumEquiv t i).1)

variable {α s t}

@[simp]
theorem piFinsetDisjSum_apply_fst (x : (i : s.disjSum t) → α i.1) (a : s) :
    (piFinsetDisjSum α s t x).1 a = x ⟨.inl a, Finset.inl_mem_disjSum.2 a.2⟩ :=
  rfl

@[simp]
theorem piFinsetDisjSum_apply_snd (x : (i : s.disjSum t) → α i.1) (b : t) :
    (piFinsetDisjSum α s t x).2 b = x ⟨.inr b, Finset.inr_mem_disjSum.2 b.2⟩ :=
  rfl

@[simp]
theorem piFinsetDisjSum_symm_apply_inl (y : ((i : s) → α (.inl i)) × ((i : t) → α (.inr i)))
    {a : κ} (h : .inl a ∈ s.disjSum t) :
    (piFinsetDisjSum α s t).symm y ⟨.inl a, h⟩ = y.1 ⟨a, Finset.inl_mem_disjSum.1 h⟩ :=
  Equiv.piCongrLeft_apply_apply (P := fun i : s.disjSum t ↦ α i.1) (s.disjSumEquiv t)
    ((Equiv.sumPiEquivProdPi _).symm y) (.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩)

@[simp]
theorem piFinsetDisjSum_symm_apply_inr (y : ((i : s) → α (.inl i)) × ((i : t) → α (.inr i)))
    {b : κ'} (h : .inr b ∈ s.disjSum t) :
    (piFinsetDisjSum α s t).symm y ⟨.inr b, h⟩ = y.2 ⟨b, Finset.inr_mem_disjSum.1 h⟩ :=
  Equiv.piCongrLeft_apply_apply (P := fun i : s.disjSum t ↦ α i.1) (s.disjSumEquiv t)
    ((Equiv.sumPiEquivProdPi _).symm y) (.inr ⟨b, Finset.inr_mem_disjSum.1 h⟩)

end DisjSum

section Map

variable (β : κ' → Type*) [∀ i, MeasurableSpace (β i)] (f : κ ↪ κ') (s : Finset κ)

/-- **A function on the elements of `s.map f`** as a function on those of `s`. -/
noncomputable def piFinsetMap : ((i : s.map f) → β i) ≃ᵐ ((i : s) → β (f i)) :=
  (piCongrLeft (fun i : s.map f ↦ β i) (s.equivMap f)).symm

variable {β f s}

@[simp]
theorem piFinsetMap_apply (x : (i : s.map f) → β i) (a : s) :
    piFinsetMap β f s x a = x ⟨f a, Finset.mem_map_of_mem f a.2⟩ :=
  rfl

theorem piFinsetMap_symm_apply (y : (i : s) → β (f i)) {a : κ} (h : f a ∈ s.map f) :
    (piFinsetMap β f s).symm y ⟨f a, h⟩ = y ⟨a, (Finset.mem_map' f).1 h⟩ :=
  Equiv.piCongrLeft_apply_apply (P := fun i : s.map f ↦ β i) (s.equivMap f) _
    ⟨a, (Finset.mem_map' f).1 h⟩

end Map

end MeasurableEquiv

namespace MeasureTheory

variable {κ κ' : Type*}

/-- **The restrictions to `s` and to `t` of a function on the elements of `s.disjSum t` preserve
the product measures.** -/
theorem measurePreserving_piFinsetDisjSum {α : κ ⊕ κ' → Type*} [∀ i, MeasurableSpace (α i)]
    {s : Finset κ} {t : Finset κ'}
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (MeasurableEquiv.piFinsetDisjSum α s t)
      (Measure.pi fun i : s.disjSum t ↦ μ i.1)
      ((Measure.pi fun i : s ↦ μ (.inl i)).prod (Measure.pi fun i : t ↦ μ (.inr i))) :=
  (measurePreserving_piCongrLeft (fun i : s.disjSum t ↦ μ i.1) (s.disjSumEquiv t)).symm _ |>.trans
    (measurePreserving_sumPiEquivProdPi fun i ↦ μ (s.disjSumEquiv t i).1)

/-- **A function on the elements of `s.map f` as one on those of `s` preserves the product
measures.** -/
theorem measurePreserving_piFinsetMap {β : κ' → Type*} [∀ i, MeasurableSpace (β i)] {f : κ ↪ κ'}
    {s : Finset κ} (μ : ∀ i, Measure (β i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (MeasurableEquiv.piFinsetMap β f s)
      (Measure.pi fun i : s.map f ↦ μ i) (Measure.pi fun i : s ↦ μ (f i)) :=
  (measurePreserving_piCongrLeft (fun i : s.map f ↦ μ i) (s.equivMap f)).symm _

end MeasureTheory
