module

public import Mathlib.Data.Finset.Image

/-!
# Membership in the image of a finite set under an equivalence

`Equiv.finsetCongr e` maps a finite set `s` to its image `s.map e`; an element `b` lies in it
exactly when `e.symm b ∈ s` (`Equiv.mem_finsetCongr`).  Mathlib candidate for
`Mathlib/Data/Finset/Image.lean`, next to `Equiv.finsetCongr_apply`.
-/

@[expose] public section

namespace Equiv

variable {α β : Type*}

@[simp]
theorem mem_finsetCongr (e : α ≃ β) (s : Finset α) (b : β) :
    b ∈ e.finsetCongr s ↔ e.symm b ∈ s := by
  rw [finsetCongr_apply, Finset.mem_map_equiv]

end Equiv
