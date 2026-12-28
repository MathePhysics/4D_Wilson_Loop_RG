module

public import CoreLean.WilsonLoop.Core.ComponentStep

/-!
# Touch-connected unions of cubes: their components and their enlargements

A touch-connected part of a union of cubes lies in one of its components for the touching
(`Cubes.touchComponents`), and is one of them if nothing else of the union touches it.

A union of cubes connected through touching cubes (`Cubes.IsTouchConn`; Core,
`def:component-weight`(ii)) need not be connected in the sense of the Core, through walls
(`Cubes.IsConn`; Core, `def:localisation`(i)): two cubes may touch at a corner only.  One layer of
cubes about it repairs this: the cubes which touch a cube form a box, which is connected through
walls, and the boxes of two touching cubes share both cubes.  So the components of the region of
large fields, which are touch-connected, have wall-connected enlargements, which is what the domains
built on them use.

## Main statements

* `Cubes.IsTouchConn.subset_touchComponent`, `Cubes.IsTouchConn.subset_of_mem_touchComponents`:
  a touch-connected part of a union lies in one of its components.
* `Cubes.IsTouchConn.mem_touchComponents`: a touch-connected touch-closed part of a union is one of
  its components; `Cubes.mem_touchComponents_of_forall_mem_enlarge_iff`: a component of a union is
  a component of every union which agrees with it on the enlargement of the component.
* `Cubes.IsTouchConn.isConn_enlarge`: the enlargement of a touch-connected union is connected.
* `Cubes.IsTouchConn.isConn_enlargeIter`: so are its enlargements by at least one layer.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {X : Finset (Fin 4 → ZMod m)}

/-- **A touch-connected part of a union lies in the component of each of its cubes**
(`SimpleGraph.subset_part_componentsIn_of_connected`). -/
theorem IsTouchConn.subset_touchComponent {Y U : Finset (Fin 4 → ZMod m)} (hY : IsTouchConn Y)
    (hYU : Y ⊆ U) {c : Fin 4 → ZMod m} (hc : c ∈ Y) : Y ⊆ touchComponent U c := by
  rw [touchComponent_eq_part]
  exact SimpleGraph.subset_part_componentsIn_of_connected hY hYU hc

/-- **A touch-connected part of a union lies in each component which it meets.** -/
theorem IsTouchConn.subset_of_mem_touchComponents {Y U Z : Finset (Fin 4 → ZMod m)}
    (hY : IsTouchConn Y) (hYU : Y ⊆ U) (hZ : Z ∈ touchComponents U) (hYZ : (Y ∩ Z).Nonempty) :
    Y ⊆ Z := by
  obtain ⟨c, hc⟩ := hYZ
  rw [← touchComponent_eq_of_mem_touchComponents hZ (mem_inter.1 hc).2]
  exact hY.subset_touchComponent hYU (mem_inter.1 hc).1

/-- **A touch-connected and touch-closed part of a union is one of its components.** -/
theorem IsTouchConn.mem_touchComponents {U : Finset (Fin 4 → ZMod m)} (hX : IsTouchConn X)
    (h : IsTouchClosed X U) : X ∈ touchComponents U := by
  obtain ⟨c, hc⟩ := hX.nonempty
  have hmem : ∀ d, Relation.ReflTransGen (fun u v ↦ Touch u v ∧ u ∈ U ∧ v ∈ U) c d → d ∈ X :=
    fun d hcd ↦ by
      induction hcd with
      | refl => exact hc
      | tail _ huv ih => exact h.mem_of_touch ih huv.2.2 huv.1
  refine Cubes.mem_touchComponents.2 ⟨c, h.subset hc, Subset.antisymm (fun d hd ↦ ?_)
    (hX.subset_touchComponent h.subset hc)⟩
  exact hmem d (mem_touchComponent.1 hd).2

/-- **A component of a union is a component of every union which agrees with it on the enlargement
of the component.** -/
theorem mem_touchComponents_of_forall_mem_enlarge_iff {Z Z' : Finset (Fin 4 → ZMod m)}
    (hX : X ∈ touchComponents Z) (h : ∀ c ∈ enlarge X, c ∈ Z ↔ c ∈ Z') :
    X ∈ touchComponents Z' :=
  (isTouchConn_of_mem_touchComponents hX).mem_touchComponents
    ⟨fun d hd ↦ (h d (subset_enlarge X hd)).1 (subset_of_mem_touchComponents hX hd),
      fun c hc d hd hcd ↦ (isTouchClosed_of_mem_touchComponents hX).mem_of_touch hc
        ((h d (mem_enlarge.2 ⟨c, hc, hcd⟩)).2 hd) hcd⟩

/-- Two touching cubes, the first of `X`, are joined through walls in the enlargement of `X`: both
lie in the enlargement of the first, which is connected. -/
theorem reachableIn_enlarge_of_touch {u v : Fin 4 → ZMod m} (hu : u ∈ X) (huv : Touch u v) :
    (wallGraph (ZMod m)).ReachableIn (enlarge X : Set (Fin 4 → ZMod m)) u v := by
  have hY := (SimpleGraph.connected_induce_iff_reachableIn.1 (isConn_singleton u).enlarge).2
  refine (hY u (subset_enlarge _ (mem_singleton_self u))
    v (mem_enlarge.2 ⟨u, mem_singleton_self u, huv⟩)).mono le_rfl ?_
  exact coe_subset.2 (enlarge_mono (singleton_subset_iff.2 hu))

/-- **The enlargement of a touch-connected union is connected through walls.** -/
theorem IsTouchConn.isConn_enlarge (hX : IsTouchConn X) : IsConn (enlarge X) := by
  obtain ⟨c, hc⟩ := hX.nonempty
  have hreach : ∀ x ∈ X,
      (wallGraph (ZMod m)).ReachableIn (enlarge X : Set (Fin 4 → ZMod m)) c x := by
    intro x hx
    have hcx := (SimpleGraph.connected_induce_iff_reachableIn.1 hX).2 c hc x hx
    clear hx
    induction hcx with
    | refl => exact .rfl
    | tail _ huv ih =>
      exact ih.trans (reachableIn_enlarge_of_touch huv.2.1 (touchGraph_adj.1 huv.1).2)
  have hall : ∀ a ∈ enlarge X,
      (wallGraph (ZMod m)).ReachableIn (enlarge X : Set (Fin 4 → ZMod m)) c a := fun a ha ↦ by
    obtain ⟨x, hx, hxa⟩ := mem_enlarge.1 ha
    exact (hreach x hx).trans (reachableIn_enlarge_of_touch hx hxa)
  exact SimpleGraph.connected_induce_iff_reachableIn.2
    ⟨⟨c, subset_enlarge _ hc⟩, fun a ha b hb ↦ (hall a ha).symm.trans (hall b hb)⟩

/-- **The enlargements of a touch-connected union by at least one layer are connected through
walls.** -/
theorem IsTouchConn.isConn_enlargeIter (hX : IsTouchConn X) {k : ℕ} (hk : k ≠ 0) :
    IsConn (Cubes.enlargeIter k X) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [enlargeIter_succ]
  exact (hX.enlargeIter k).isConn_enlarge

end Cubes

end WilsonLoop

end CoreLean
