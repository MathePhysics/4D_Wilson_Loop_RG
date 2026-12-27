module

public import Mathlib.Data.Finset.Pi

/-!
# The inverse of `Equiv.piFinsetUnion`

`Equiv.piFinsetUnion` glues a function on `s` and a function on `t`, for disjoint `s` and `t`, into
a function on `s ∪ t`; its inverse is the pair of the restrictions
(`Equiv.piFinsetUnion_symm_apply`).

A Mathlib candidate, next to `Equiv.piFinsetUnion_left` and `Equiv.piFinsetUnion_right` in
`Mathlib/Data/Finset/Basic.lean` (it needs `Finset.restrict₂`, from `Mathlib/Data/Finset/Pi.lean`).
-/

@[expose] public section

namespace Equiv

variable {ι : Type*} [DecidableEq ι] (α : ι → Type*) {s t : Finset ι}

/-- The inverse of `Equiv.piFinsetUnion` is the pair of the restrictions. -/
@[simp]
theorem piFinsetUnion_symm_apply (h : Disjoint s t) (v : (i : ↥(s ∪ t)) → α i) :
    (piFinsetUnion α h).symm v =
      (Finset.restrict₂ Finset.subset_union_left v,
        Finset.restrict₂ Finset.subset_union_right v) := by
  rw [symm_apply_eq]
  ext ⟨i, hi⟩
  rcases Finset.mem_union.1 hi with h' | h'
  · rw [piFinsetUnion_left _ _ h']; rfl
  · rw [piFinsetUnion_right _ _ h']; rfl

end Equiv
