module

public import CoreLean.WilsonLoop.Core.Localisation

/-!
# The collar about the boundary of a set of cubes

For a set `K` of cubes of the torus the *collar* of `w` layers is `K^{∼w} \ K^{∼-w}`, the cubes at a
distance of at most `w` cubes from the boundary (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-gluing`, `lem:operation-gluing`).

## Main statements

* `Cubes.collar_compl`: `K` and its complement have the same collar.
* `Cubes.collar_mono`: the collar grows with the number of its layers.

## References

* Core, `def:localisation`, `lem:step-gluing`, `lem:operation-gluing`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- The collar of `w` layers on both sides of the boundary is that of the complement. -/
theorem collar_compl (w : ℕ) (K : Finset (Fin 4 → ZMod m)) :
    enlargeIter w Kᶜ \ shrink w Kᶜ = enlargeIter w K \ shrink w K := by
  rw [← compl_shrink, shrink_compl, sdiff_eq_inter_compl, compl_compl, sdiff_eq_inter_compl,
    inter_comm]

/-- The collar grows with the number of its layers. -/
theorem collar_mono {w w' : ℕ} (h : w ≤ w') (K : Finset (Fin 4 → ZMod m)) :
    enlargeIter w K \ shrink w K ⊆ enlargeIter w' K \ shrink w' K :=
  sdiff_subset_sdiff (enlargeIter_mono_left h K) (shrink_anti_left h K)

end Cubes

end WilsonLoop

end CoreLean
