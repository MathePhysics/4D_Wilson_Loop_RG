module

public import CoreLean.WilsonLoop.Core.TouchComponents

/-!
# A box is not the union of two separated sets

A union of cubes in the form of a product of intervals (`Cubes.IsBox`) is connected for the chains
of touching cubes: it has no proper nonempty part which is closed under touching
(`Cubes.IsTouchClosed.eq_of_isBox`).  So two nonempty sets of cubes, or of sites, at an
`ℓ^∞`-distance of at least two have a union which is not a box (`Cubes.not_isBox_union_of_distGE`).

A small and old component has a box as its region of large fields at every scale from its old order
on (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:treated-components`(ii)); two separated
regions of large fields at one of these scales exclude it.

## Implementation notes

The home of these lemmas is next to `Cubes.IsBox.mem_touchComponents`
(`Core/TouchComponents.lean`); they are here to spare the dependents of that file a rebuild.

## References

* Core `def:treated-components`, `def:localisation`; [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {X Y U : Finset (Fin 4 → ZMod m)}

/-- **A nonempty touch-closed part of a box is the box.** -/
theorem IsTouchClosed.eq_of_isBox (h : IsTouchClosed X U) (hU : IsBox U) (hX : X.Nonempty) :
    X = U := by
  obtain ⟨a, l, rfl⟩ := hU
  obtain ⟨c, hc⟩ := hX
  exact h.subset.antisymm (h.box_subset Subset.rfl hc (h.subset hc))

omit [NeZero m] in
/-- Of two sets at a positive distance `DistGE`, that is at an `ℓ^∞`-distance of at least two, each
is a touch-closed part of the union. -/
theorem isTouchClosed_union_of_distGE {D : ℕ} (hD : 0 < D) (h : DistGE D X Y) :
    IsTouchClosed X (X ∪ Y) where
  subset := subset_union_left
  mem_of_touch c hc d hd hcd := (mem_union.1 hd).resolve_right fun hdY ↦ by
    have h₁ := h c hc d hdY
    have h₂ : Blocks.dinf c d ≤ 1 := hcd
    omega

/-- **The union of two nonempty sets at an `ℓ^∞`-distance of at least two is not a box**
(`DistGE D` is the distance `D + 1` of the points). -/
theorem not_isBox_union_of_distGE {D : ℕ} (hD : 0 < D) (h : DistGE D X Y) (hX : X.Nonempty)
    (hY : Y.Nonempty) : ¬IsBox (X ∪ Y) := fun hU ↦ by
  have hXU := (isTouchClosed_union_of_distGE hD h).eq_of_isBox hU hX
  obtain ⟨y, hy⟩ := hY
  exact disjoint_left.1 (h.disjoint hD) (hXU ▸ mem_union_right X hy) hy

end CoreLean.WilsonLoop.Cubes
