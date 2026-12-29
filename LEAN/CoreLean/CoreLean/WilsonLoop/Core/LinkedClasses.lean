module

public import CoreLean.WilsonLoop.Core.FluctuationGeometry
public import CoreLean.WilsonLoop.Core.PolymerExpansion

/-!
# Linked classes, marked polymers, and unions of cubes as families of polymers

The polymer representation of a fluctuation integral (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `lem:fluctuation-identity`) sorts the unions `Z` of cubes of the grid
`π_{n+1}` by their connected components, and, when there are marked factors `G ∈ 𝔊` with sets
`D_G`, by their *linked classes*: two components of `Z` are linked if a set `D_G` has cubes in
both, and the linked classes are the classes of the equivalence relation which this generates.
This file gives these notions and the bijection behind `eq:fluctuation-polymers`: the unions of
cubes are in bijection with the families of pairwise compatible polymers, so that a sum over the
unions of the products of the activities of their components is the polymer sum `Ξ` of
`thm:polymer-logarithm`.

The combinatorics is that of the components of a finite set of vertices of a graph
(`SimpleGraph.componentsIn`, `SimpleGraph.IsComponentFamily`, `SimpleGraph.LinkedThrough`, in
`ForMathlib/Combinatorics/SimpleGraph/`): the components of `Z` are its components in the graph
`wallGraph` of the walls, and its linked classes are its components in the graph
`wallGraph ⊔ fromSets D` in which, in addition, any two cubes of a common set `D_G` are adjacent.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.linkGraph D`, `Cubes.linkedClasses D Z`: the linked classes of a
  union `Z` of cubes, for a family `D` of unions of cubes, as a `Finpartition Z`.
* `Cubes.marksIn D C`: the set `𝔊(C)` of the marks `G` with `D_G ⊆ C`.
* `Cubes.IsMarkedPolymer D M`: `M` is a single linked class and contains a set `D_G`.

For the data of a fluctuation integral the family `D` is
`CoreLean.WilsonLoop.FluctuationGeometry.markedCover`, the sets `D_G` on the coarser grid
(`Core/FluctuationGeometry.lean`).

## Main statements

* `Cubes.components_eq_parts_componentsIn`: the components of `def:localisation`(iii) are the
  components in the graph of the walls.
* `Cubes.sum_prod_components_eq_polymerSum`: **the bijection behind `eq:fluctuation-polymers`**:
  the sum over the unions `Z` of cubes whose components belong to a set `P` of polymers of the
  product of `H` over the components is the polymer sum `Ξ` of `H` on `P`.
* `Cubes.part_linkedClasses_eq_iff`, `Cubes.linkedThrough_wallGraph_iff`: the linked classes are
  those of the Core's definition.
* `Cubes.parts_linkedClasses_of_isEmpty`: without marks, the linked classes are the components.
* `Cubes.isMarkedPolymer_iff`: the marked polymers are those of the Core's definition: single
  linked classes `M` with a nonempty set `𝔊(M)`.
* `Cubes.existsUnique_mem_marksIn`, `Cubes.mem_components_of_marksIn_eq_empty`,
  `Cubes.isMarkedPolymer_of_mem_parts`: if `D^# ⊆ Z`, every mark belongs to `𝔊(C)` for exactly one
  linked class `C` of `Z`; a class without marks is a component (a polymer), and a class with
  marks is a marked polymer (the proof of `lem:fluctuation-identity`(iv)).

## Implementation notes

* **`D_G` on the coarser grid.**  The Core's sets `D_G` are unions of cubes of `π_n`, and two
  components of a union of cubes of `π_{n+1}` are linked if `D_G` has cubes of `π_n` in both.
  When the side of the grid `π_n` divides that of `π_{n+1}` (`CubeGrid.parent_cubeOf`), a union of
  cubes of `π_{n+1}` contains a cube of `π_n` iff it contains its parent cube, so the linking is
  through the cubes of `π_{n+1}` which contain a cube of `D_G`, `FluctuationGeometry.markedCover`,
  and `D_G ⊆ Z` iff `markedCover ⊆ Z` (`FluctuationGeometry.markedCover_subset_iff`).  The
  definitions here take any family of unions of cubes.
* **Marked polymers** are defined by connectedness in `linkGraph D` and `∃ G, D_G ⊆ M`, which
  needs no finiteness of the marks; `isMarkedPolymer_iff` is the Core's wording.

## References

* Core, `lem:fluctuation-identity` (the definitions of linked classes, `𝔊(C)` and marked
  polymers, and the proofs of (iii) and (iv)), `eq:marked-polymer-sum`, `eq:fluctuation-polymers`,
  `def:polymers`, `def:localisation`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open PolymerGrid SimpleGraph

namespace Cubes

/-! ### Components and the polymer sum -/

section Components

variable {m : ℕ}

/-- `Cubes.Linked` is reachability inside `X` in the graph of the walls. -/
theorem linked_iff_reachableIn {X : Finset (Fin 4 → ZMod m)} {a b : Fin 4 → ZMod m} :
    Linked X a b ↔ (wallGraph (ZMod m)).ReachableIn X a b :=
  Iff.rfl

/-- **The component of a cube** is its part in the components in the graph of the walls. -/
theorem component_eq_part_componentsIn (X : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) :
    component X c = ((wallGraph (ZMod m)).componentsIn X).part c := by
  ext d
  rw [mem_component, mem_part_componentsIn, linked_iff_reachableIn]
  constructor
  · rintro ⟨hd, h⟩
    exact ⟨h.symm.mem hd, hd, h⟩
  · rintro ⟨-, hd, h⟩
    exact ⟨hd, h⟩

/-- **The components of `def:localisation`(iii)** are the components in the graph of the walls. -/
theorem components_eq_parts_componentsIn (X : Finset (Fin 4 → ZMod m)) :
    components X = ((wallGraph (ZMod m)).componentsIn X).parts := by
  ext C
  rw [mem_components]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact component_eq_part_componentsIn X c ▸ (Finpartition.part_mem _).2 hc
  · intro hC
    obtain ⟨c, hc, rfl⟩ := ((wallGraph (ZMod m)).componentsIn X).part_surjOn hC
    exact ⟨c, hc, component_eq_part_componentsIn X c⟩

/-- **The bijection behind `eq:fluctuation-polymers`** (Core, the proof of
`lem:fluctuation-identity`(iv) for `𝔊 = ∅`): for a set `P` of polymers and activities `H`, the sum
over the unions `Z` of cubes whose connected components belong to `P` of the product of `H` over
the components of `Z` is the polymer sum `Ξ` of `H` on `P` (`Cubes.polymerSum`, the sum over the
pairwise compatible subsets of `P`; the Core's sum over sequences with the weights `1/m!` is
`Cubes.polymerSum_eq_sum_sequences`).  A union is the union of its components, which are pairwise
compatible, and a family of pairwise compatible polymers is the set of components of its union
(`SimpleGraph.sum_parts_componentsIn`). -/
theorem sum_prod_components_eq_polymerSum [NeZero m] (P : Finset (Finset (Fin 4 → ZMod m)))
    (hP : ∀ Z ∈ P, IsConn Z) (H : Finset (Fin 4 → ZMod m) → ℂ) :
    ∑ Z with components Z ⊆ P, ∏ C ∈ components Z, H C = polymerSum P fun Z ↦ H Z := by
  classical
  simp_rw [components_eq_parts_componentsIn]
  rw [polymerSum_eq_sum_isComponentFamily P hP]
  exact sum_parts_componentsIn P fun S ↦ ∏ C ∈ S, H C

end Components

/-! ### Linked classes -/

variable {m : ℕ} {𝔊 : Type*} (D : 𝔊 → Finset (Fin 4 → ZMod m))

/-- **The graph of the linking** of the cubes by a family `D` of unions of cubes (Core,
`lem:fluctuation-identity`): two cubes are adjacent if they share a wall or lie in a common set
`D_G`. -/
def linkGraph : SimpleGraph (Fin 4 → ZMod m) :=
  wallGraph (ZMod m) ⊔ fromSets D

/-- **The linked classes** of a union `Z` of cubes (Core, `lem:fluctuation-identity`): two
components of `Z` are linked if a set `D_G` has cubes in both, and the linked classes are the
classes of the equivalence relation which this generates (`part_linkedClasses_eq_iff`).  They are
the components of `Z` in the graph `linkGraph D`. -/
noncomputable def linkedClasses (Z : Finset (Fin 4 → ZMod m)) : Finpartition Z :=
  (linkGraph D).componentsIn Z

/-- **The marks of a union** `C` of cubes, `𝔊(C)` (Core, `lem:fluctuation-identity`): the `G` with
`D_G ⊆ C`. -/
def marksIn [Fintype 𝔊] (C : Finset (Fin 4 → ZMod m)) : Finset 𝔊 :=
  {x | D x ⊆ C}

/-- **A marked polymer** (Core, `lem:fluctuation-identity`): a union `M` of cubes which is a
single linked class and contains a set `D_G`, that is, whose set `𝔊(M)` of marks is nonempty
(`isMarkedPolymer_iff`). -/
def IsMarkedPolymer (M : Finset (Fin 4 → ZMod m)) : Prop :=
  ((linkGraph D).induce (M : Set (Fin 4 → ZMod m))).Connected ∧ ∃ x, D x ⊆ M

variable {D} {Z C M : Finset (Fin 4 → ZMod m)}

theorem wallGraph_le_linkGraph : wallGraph (ZMod m) ≤ linkGraph D :=
  le_sup_left

/-- Without marks the graph of the linking is the graph of the walls. -/
@[simp]
theorem linkGraph_of_isEmpty [IsEmpty 𝔊] : linkGraph D = wallGraph (ZMod m) := by
  simp [linkGraph]

@[simp]
theorem mem_marksIn [Fintype 𝔊] {x : 𝔊} : x ∈ marksIn D C ↔ D x ⊆ C := by
  simp [marksIn]

/-- `𝔊(C)` is nonempty iff `C` contains a set `D_G`. -/
theorem marksIn_nonempty_iff [Fintype 𝔊] : (marksIn D C).Nonempty ↔ ∃ x, D x ⊆ C := by
  simp [Finset.Nonempty]

theorem marksIn_mono [Fintype 𝔊] (h : C ⊆ M) : marksIn D C ⊆ marksIn D M :=
  fun _ hx ↦ mem_marksIn.2 ((mem_marksIn.1 hx).trans h)

/-- A connected union is a single linked class. -/
theorem IsConn.connected_induce_linkGraph (h : IsConn Z) :
    ((linkGraph D).induce (Z : Set (Fin 4 → ZMod m))).Connected := by
  obtain ⟨hne, hZ⟩ := connected_induce_iff_reachableIn.1 h
  exact connected_induce_iff_reachableIn.2
    ⟨hne, fun a ha b hb ↦ (hZ a ha b hb).mono le_sup_left subset_rfl⟩

/-- **The linking of components in the Core's words**: two unions `C`, `C'` of cubes are linked
through `D` in the graph of the walls iff both are components of `Z` (`def:localisation`(iii)) and
a set `D_G` has cubes in both. -/
theorem linkedThrough_wallGraph_iff {C C' : Finset (Fin 4 → ZMod m)} :
    (wallGraph (ZMod m)).LinkedThrough Z D C C' ↔
      C ∈ components Z ∧ C' ∈ components Z ∧ ∃ x, (∃ c ∈ C, c ∈ D x) ∧ ∃ c ∈ C', c ∈ D x := by
  rw [LinkedThrough, components_eq_parts_componentsIn]

/-- **The linked classes are those of the Core's definition**: two cubes of `Z` lie in one linked
class iff their components are related by the equivalence relation generated by the linking of
components through the sets `D_G` (`linkedThrough_wallGraph_iff`: both are components of `Z`
and a set `D_G` has cubes in both). -/
theorem part_linkedClasses_eq_iff {c c' : Fin 4 → ZMod m} (hc : c ∈ Z) (hc' : c' ∈ Z) :
    (linkedClasses D Z).part c = (linkedClasses D Z).part c' ↔
      Relation.EqvGen ((wallGraph (ZMod m)).LinkedThrough Z D) (component Z c)
        (component Z c') := by
  rw [eq_comm, ← (linkedClasses D Z).mem_part_iff_part_eq_part hc' hc, linkedClasses,
    mem_part_componentsIn, and_iff_right hc, and_iff_right hc', linkGraph,
    reachableIn_sup_fromSets_iff hc hc', component_eq_part_componentsIn,
    component_eq_part_componentsIn]

/-- **Without marks the linked classes are the components** (Core,
`lem:fluctuation-identity`(iii): "`𝖧(Z) = 𝖧(Z¹) ⋯ 𝖧(Zᵐ)` for the connected components `Zⁱ` of
`Z` if `𝔊 = ∅`"). -/
theorem parts_linkedClasses_of_isEmpty [IsEmpty 𝔊] (Z : Finset (Fin 4 → ZMod m)) :
    (linkedClasses D Z).parts = components Z := by
  rw [linkedClasses, linkGraph_of_isEmpty, components_eq_parts_componentsIn]

/-- **A linked class is a union of components**: the component of a cube lies in its linked
class. -/
theorem component_subset_part_linkedClasses (Z : Finset (Fin 4 → ZMod m)) (c : Fin 4 → ZMod m) :
    component Z c ⊆ (linkedClasses D Z).part c := by
  rw [component_eq_part_componentsIn]
  exact part_componentsIn_mono wallGraph_le_linkGraph c

/-- The linked classes are single linked classes. -/
theorem connected_induce_linkGraph_of_mem_parts (hC : C ∈ (linkedClasses D Z).parts) :
    ((linkGraph D).induce (C : Set (Fin 4 → ZMod m))).Connected :=
  connected_induce_of_mem_parts hC

/-- **Distinct linked classes are compatible** (share no cube and no wall), and no set `D_G` has
cubes in both. -/
theorem separated_of_mem_parts_linkedClasses {C C' : Finset (Fin 4 → ZMod m)}
    (hC : C ∈ (linkedClasses D Z).parts) (hC' : C' ∈ (linkedClasses D Z).parts) (h : C ≠ C') :
    (wallGraph (ZMod m)).Separated C C' ∧
      ∀ x, ¬((∃ c ∈ C, c ∈ D x) ∧ ∃ c ∈ C', c ∈ D x) :=
  separated_sup_fromSets_iff.1 (separated_of_mem_parts hC hC' h)

/-- **A marked polymer is its only linked class.** -/
theorem IsMarkedPolymer.parts_linkedClasses (h : IsMarkedPolymer D M) :
    (linkedClasses D M).parts = {M} :=
  parts_componentsIn_eq_singleton h.1

variable [Fintype 𝔊]

/-- **Marked polymers in the Core's words** (`lem:fluctuation-identity`): a union `M` of cubes
is a marked polymer iff it is its only linked class and `𝔊(M)` is nonempty. -/
theorem isMarkedPolymer_iff :
    IsMarkedPolymer D M ↔ (linkedClasses D M).parts = {M} ∧ (marksIn D M).Nonempty := by
  rw [marksIn_nonempty_iff]
  exact ⟨fun h ↦ ⟨h.parts_linkedClasses, h.2⟩, fun ⟨h, hx⟩ ↦
    ⟨connected_induce_linkGraph_of_mem_parts (h ▸ mem_singleton_self M), hx⟩⟩

/-- **Every mark belongs to `𝔊(C)` for exactly one linked class `C`** of a union `Z ⊇ D^#` (Core,
the proof of `lem:fluctuation-identity`(iii): "each `G ∈ 𝔊` belongs to exactly one of the sets
`𝔊(Cⁱ)`"), the sets `D_G` being nonempty, as `def:fluctuation-data`(iii) has them
(`FluctuationGeometry.IsProper.markedCover_nonempty`). -/
theorem existsUnique_mem_marksIn {x : 𝔊} (hD : D x ⊆ Z) (hne : (D x).Nonempty) :
    ∃! C, C ∈ (linkedClasses D Z).parts ∧ x ∈ marksIn D C := by
  simp only [mem_marksIn]
  exact existsUnique_subset_parts_componentsIn_sup_fromSets hD hne

/-- **A linked class without marks is a component** of a union `Z ⊇ D^#` (Core, the proof of
`lem:fluctuation-identity`(iv): "a class `C` with `𝔊(C) = ∅` is a single component, since
components linked through a set `D_G` belong to a class which contains `D_G`"), hence a
polymer. -/
theorem mem_components_of_marksIn_eq_empty (hD : ∀ x, D x ⊆ Z)
    (hC : C ∈ (linkedClasses D Z).parts) (h : marksIn D C = ∅) : C ∈ components Z := by
  obtain ⟨c, hc, rfl⟩ := (linkedClasses D Z).part_surjOn hC
  rw [linkedClasses, linkGraph, part_componentsIn_sup_fromSets_eq hD fun x hx ↦
    (eq_empty_iff_forall_notMem.1 h) x (mem_marksIn.2 hx), components_eq_parts_componentsIn]
  exact Finpartition.part_mem _ |>.2 hc

/-- **A linked class with marks is a marked polymer** (Core, the proof of
`lem:fluctuation-identity`(iv)). -/
theorem isMarkedPolymer_of_mem_parts (hC : C ∈ (linkedClasses D Z).parts)
    (h : (marksIn D C).Nonempty) : IsMarkedPolymer D C :=
  ⟨connected_induce_linkGraph_of_mem_parts hC, marksIn_nonempty_iff.1 h⟩

end Cubes

end CoreLean.WilsonLoop
