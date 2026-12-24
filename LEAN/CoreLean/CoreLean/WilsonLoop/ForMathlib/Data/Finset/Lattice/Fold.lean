module

public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Suprema of families which agree above a threshold

If two families `f`, `g` on a finite set are at every index equal or both at most `t`, their
suprema have the same join with `t`: `s.sup f ⊔ t = s.sup g ⊔ t`.  In a linear order this says that
the suprema are equal or both at most `t`.  A Mathlib candidate, for
`Mathlib/Data/Finset/Lattice/Fold.lean`.

## Main statements

* `Finset.sup_sup_le_sup_sup_of_forall_eq_or_le`, `Finset.sup_sup_eq_sup_sup_of_forall_eq_or_le`.
-/

namespace Finset

variable {α ι : Type*} [SemilatticeSup α] [OrderBot α] {s : Finset ι} {f g : ι → α} {t : α}

/-- If at every index `f i = g i` or `f i ≤ t`, then `s.sup f ⊔ t ≤ s.sup g ⊔ t`. -/
theorem sup_sup_le_sup_sup_of_forall_eq_or_le (h : ∀ i ∈ s, f i = g i ∨ f i ≤ t) :
    s.sup f ⊔ t ≤ s.sup g ⊔ t := by
  refine sup_le (Finset.sup_le fun i hi ↦ ?_) le_sup_right
  rcases h i hi with e | hle
  · exact e ▸ (le_sup (f := g) hi).trans le_sup_left
  · exact hle.trans le_sup_right

/-- **Two families which at every index are equal or both at most `t` have suprema with the same
join with `t`.** -/
theorem sup_sup_eq_sup_sup_of_forall_eq_or_le (h : ∀ i ∈ s, f i = g i ∨ f i ≤ t ∧ g i ≤ t) :
    s.sup f ⊔ t = s.sup g ⊔ t :=
  le_antisymm (sup_sup_le_sup_sup_of_forall_eq_or_le fun i hi ↦ (h i hi).imp_right And.left)
    (sup_sup_le_sup_sup_of_forall_eq_or_le fun i hi ↦ (h i hi).imp Eq.symm And.right)

end Finset
