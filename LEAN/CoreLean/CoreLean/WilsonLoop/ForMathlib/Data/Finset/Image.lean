module

public import Mathlib.Data.Finset.Image

/-!
# Images of finite sets under an equivalence

`Equiv.finsetCongr e` maps a finite set `s` to its image `s.map e`; an element `b` lies in it
exactly when `e.symm b ∈ s` (`Equiv.mem_finsetCongr`).  The image of `t` under `f.symm` is `s`
exactly when `t` is the image of `s` under `f` (`Finset.map_symm_eq_iff`, a sibling of Mathlib's
`Finset.map_symm_subset`).  Mathlib candidates for `Mathlib/Data/Finset/Image.lean`.
-/

@[expose] public section

namespace Equiv

variable {α β : Type*}

@[simp]
theorem mem_finsetCongr (e : α ≃ β) (s : Finset α) (b : β) :
    b ∈ e.finsetCongr s ↔ e.symm b ∈ s := by
  rw [finsetCongr_apply, Finset.mem_map_equiv]

end Equiv

namespace Finset

variable {α β : Type*}

/-- **The image under the inverse of an equivalence is `s` iff the set is the image of `s`.** -/
theorem map_symm_eq_iff (f : α ≃ β) {s : Finset α} {t : Finset β} :
    t.map f.symm.toEmbedding = s ↔ t = s.map f.toEmbedding := by
  constructor <;> rintro rfl <;> simp [map_map]

end Finset
