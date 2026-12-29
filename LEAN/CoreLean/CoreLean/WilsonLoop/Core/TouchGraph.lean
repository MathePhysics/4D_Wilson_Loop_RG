module

public import CoreLean.WilsonLoop.Core.LinearSize
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn

/-!
# The graph of the touching cubes and the components of a union of cubes

The Core (`sec:step-locality`, `lem:region-components`) divides a region of large fields into "the
maximal unions of its cubes which are joined by chains of touching cubes".  This file defines them
as the components of the union in the graph of the touching cubes, and connects them with the
component `Cubes.touchComponent U c` of a cube (`Core/LinearSize.lean`), the cubes of `U` joined to
`c` by chains of touching cubes of `U`.  The theory of the components (touch-closed sets, boxes,
enlargements) is in `Core/TouchComponents.lean`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.touchGraph m`: the graph on the cubes of a grid whose edges are the
  pairs of distinct cubes which touch.
* `CoreLean.WilsonLoop.Cubes.touchComponents U`: the components of `U` in this graph
  (`SimpleGraph.componentsIn`).

## Main statements

* `Cubes.exists_mem_touchComponents`, `Cubes.biUnion_touchComponents`,
  `Cubes.disjoint_of_mem_touchComponents`: the components cover `U` and are disjoint.
* `Cubes.touchComponent_eq_part`: the component of a cube is its part in the components;
  `Cubes.mem_touchComponents`, `Cubes.touchComponent_eq_of_mem_touchComponents`,
  `Cubes.touchComponent_eq_iff`, `Cubes.not_touch_of_mem_touchComponents`: the components through
  the components of their cubes.
* `Cubes.component_subset_touchComponent`: a component for the walls lies in the component for the
  touching.

## References

* Core, `lem:region-components`, `def:component-weight`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {X U A Y : Finset (Fin 4 → ZMod m)} {c d : Fin 4 → ZMod m}

omit [NeZero m] in
variable (m) in
/-- **The graph of the touching cubes** of a grid of `m⁴` cubes: two distinct cubes are joined if
they touch (`Cubes.Touch`).  The graph `wallGraph` of the walls is a part of it
(`wallGraph_le_touchGraph`). -/
def touchGraph : SimpleGraph (Fin 4 → ZMod m) :=
  SimpleGraph.fromRel Touch

@[simp]
theorem touchGraph_adj : (touchGraph m).Adj c d ↔ c ≠ d ∧ Touch c d := by
  rw [touchGraph, SimpleGraph.fromRel_adj, or_iff_left_of_imp fun h ↦ Near.symm h]

/-! ### The components -/

/-- **The components of a union `U` of cubes for the chains of touching cubes** (Core,
`lem:region-components`): "the maximal unions of its cubes which are joined by chains of touching
cubes", the components of `U` in the graph of the touching cubes. -/
noncomputable def touchComponents (U : Finset (Fin 4 → ZMod m)) :
    Finset (Finset (Fin 4 → ZMod m)) :=
  ((touchGraph m).componentsIn U).parts

section Cover

omit [NeZero m]

/-- Every cube of the union lies in a component. -/
theorem exists_mem_touchComponents (hc : c ∈ U) : ∃ X ∈ touchComponents U, c ∈ X :=
  ((touchGraph m).componentsIn U).exists_mem hc

/-- The components cover the union. -/
theorem biUnion_touchComponents (U : Finset (Fin 4 → ZMod m)) :
    (touchComponents U).biUnion id = U :=
  ((touchGraph m).componentsIn U).biUnion_parts

/-- Distinct components are disjoint. -/
theorem disjoint_of_mem_touchComponents (hX : X ∈ touchComponents U) (hY : Y ∈ touchComponents U)
    (hXY : X ≠ Y) : Disjoint X Y :=
  ((touchGraph m).componentsIn U).disjoint hX hY hXY

/-- There are no components exactly when the union is empty. -/
@[simp]
theorem touchComponents_eq_empty_iff : touchComponents U = ∅ ↔ U = ∅ := by
  rw [touchComponents, Finpartition.parts_eq_empty_iff, Finset.bot_eq_empty]

/-- A component is a part of the union. -/
theorem subset_of_mem_touchComponents (h : X ∈ touchComponents U) : X ⊆ U :=
  ((touchGraph m).componentsIn U).le h

/-- A component is nonempty. -/
theorem nonempty_of_mem_touchComponents (h : X ∈ touchComponents U) : X.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 (((touchGraph m).componentsIn U).ne_bot h)

end Cover

/-! ### The component of a cube -/

section Component

omit [NeZero m] in
/-- The component of a cube which is not in the union is empty. -/
theorem touchComponent_eq_empty (h : c ∉ U) : touchComponent U c = ∅ :=
  eq_empty_of_forall_notMem fun _ hd ↦ by
    obtain ⟨hd, hcd⟩ := mem_touchComponent.1 hd
    rcases Relation.ReflTransGen.cases_head hcd with rfl | ⟨_, h1, -⟩
    exacts [h hd, h h1.2.1]

/-- **The component of a cube of `U` is its part in the components of `U`**: `touchComponent U c`
(the cubes of `U` joined to `c` by chains of touching cubes of `U`) is the part of `c` in
`(touchGraph m).componentsIn U`, and both are empty for `c ∉ U`. -/
theorem touchComponent_eq_part (U : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) :
    touchComponent U c = ((touchGraph m).componentsIn U).part c := by
  have key : ∀ {d}, Relation.ReflTransGen (fun u v ↦ Touch u v ∧ u ∈ U ∧ v ∈ U) c d ↔
      (touchGraph m).ReachableIn (U : Set (Fin 4 → ZMod m)) c d := by
    intro d
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b e _ h ih =>
        by_cases hne : b = e
        · exact hne ▸ ih
        · exact Relation.ReflTransGen.tail ih ⟨touchGraph_adj.2 ⟨hne, h.1⟩, h.2.1, h.2.2⟩
    · intro h
      exact Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨(touchGraph_adj.1 h.1).2, h.2.1, h.2.2⟩) _ _ h
  ext d
  rw [mem_touchComponent, SimpleGraph.mem_part_componentsIn, key]
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨?_, hd, h⟩
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, h1, -⟩
    · exact hd
    · exact h1.2.1
  · rintro ⟨-, hd, h⟩
    exact ⟨hd, h⟩

/-- The components are the components of the cubes of the union. -/
theorem mem_touchComponents : X ∈ touchComponents U ↔ ∃ c ∈ U, touchComponent U c = X := by
  simp only [touchComponent_eq_part, touchComponents]
  exact ⟨fun h ↦ ((touchGraph m).componentsIn U).part_surjOn h,
    fun ⟨c, hc, h⟩ ↦ h ▸ ((touchGraph m).componentsIn U).part_mem.2 hc⟩

/-- A component is the component of each of its cubes. -/
theorem touchComponent_eq_of_mem_touchComponents (h : X ∈ touchComponents U) (hc : c ∈ X) :
    touchComponent U c = X := by
  rw [touchComponent_eq_part]
  exact ((touchGraph m).componentsIn U).part_eq_of_mem h hc

/-- **A component is the component of a cube iff it contains the cube.** -/
theorem touchComponent_eq_iff (h : X ∈ touchComponents U) : touchComponent U c = X ↔ c ∈ X := by
  refine ⟨fun hc ↦ ?_, touchComponent_eq_of_mem_touchComponents h⟩
  by_cases hcU : c ∈ U
  · exact hc ▸ self_mem_touchComponent hcU
  · exact ((nonempty_of_mem_touchComponents h).ne_empty (hc ▸ touchComponent_eq_empty hcU)).elim

end Component

/-- **A component for the walls lies in the component for the touching**: cubes which share a wall
touch (`Cubes.touch_of_adj`). -/
theorem component_subset_touchComponent (U : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) :
    component U c ⊆ touchComponent U c := fun _ hd ↦
  mem_touchComponent.2 ⟨(mem_component.1 hd).1,
    Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨touch_of_adj h.1, h.2⟩) _ _ (mem_component.1 hd).2⟩

/-- No cube of a component touches a cube of another component. -/
theorem not_touch_of_mem_touchComponents (hX : X ∈ touchComponents U) (hY : Y ∈ touchComponents U)
    (h : X ≠ Y) {c' : Fin 4 → ZMod m} (hc : c ∈ X) (hc' : c' ∈ Y) : ¬ Touch c c' := fun h1 ↦
  h ((touchComponent_eq_of_mem_touchComponents hX hc).symm.trans
    ((touchComponent_eq (subset_of_mem_touchComponents hX hc) (subset_of_mem_touchComponents hY hc')
      h1).symm.trans (touchComponent_eq_of_mem_touchComponents hY hc')))

end Cubes

end WilsonLoop

end CoreLean
