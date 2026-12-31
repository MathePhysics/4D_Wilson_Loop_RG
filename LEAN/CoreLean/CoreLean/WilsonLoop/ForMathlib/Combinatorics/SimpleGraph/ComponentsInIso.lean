module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

/-!
# The components of a finite set of vertices under an isomorphism

An isomorphism of graphs carries the walks inside a set to the walks inside its image, hence the
components of a finite set to the components of its image, and the part of a set which touches
another one to the part of the images.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.reachableIn_image_iff`: walks inside a set and inside its image.
* `SimpleGraph.Iso.induceComapImage`, `SimpleGraph.connected_induce_comap_iff`: the graph induced
  on a set by the pull-back along an injective map is isomorphic to the graph induced on its image.
* `SimpleGraph.part_componentsIn_image`, `SimpleGraph.parts_componentsIn_image`: the components of
  the image.
* `SimpleGraph.touchingPart_image`: the touching part of the images.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V V' : Type*} {Γ : SimpleGraph V} {Γ' : SimpleGraph V'} (e : Γ ≃g Γ') {a b : V}

/-- An isomorphism carries the walks inside `s` to walks inside its image. -/
theorem ReachableIn.map_iso {s : Set V} (h : Γ.ReachableIn s a b) :
    Γ'.ReachableIn (e '' s) (e a) (e b) := by
  induction h with
  | refl => exact .rfl
  | tail _ h ih =>
    exact ih.trans (Adj.reachableIn (e.map_rel_iff.2 h.1) (Set.mem_image_of_mem e h.2.1)
      (Set.mem_image_of_mem e h.2.2))

theorem reachableIn_image_iff {s : Set V} :
    Γ'.ReachableIn (e '' s) (e a) (e b) ↔ Γ.ReachableIn s a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso e⟩
  have := h.map_iso e.symm
  simpa [Set.image_image] using this

section Comap

variable {α β : Type*} {Γ : SimpleGraph β} {f : α → β}

/-- **The graph induced on a set by the pull-back along an injective map is the graph induced on
its image.** -/
noncomputable def Iso.induceComapImage (hf : Function.Injective f) (s : Set α) :
    (Γ.comap f).induce s ≃g Γ.induce (f '' s) where
  toEquiv := Equiv.Set.image f s hf
  map_rel_iff' := Iff.rfl

/-- **The graph induced on a set by the pull-back along an injective map is connected iff the graph
induced on its image is.** -/
theorem connected_induce_comap_iff (hf : Function.Injective f) {s : Set α} :
    ((Γ.comap f).induce s).Connected ↔ (Γ.induce (f '' s)).Connected :=
  (Iso.induceComapImage hf s).connected_iff

end Comap

variable [DecidableEq V] [DecidableEq V'] {s t : Finset V}

/-- **The component of the image of a vertex in the image of a set** is the image of its component.
-/
theorem part_componentsIn_image (a : V) :
    (Γ'.componentsIn (s.image e)).part (e a) = ((Γ.componentsIn s).part a).image e := by
  ext b
  obtain ⟨b, rfl⟩ := e.surjective b
  simp only [mem_part_componentsIn, e.injective.mem_finset_image, coe_image, reachableIn_image_iff]

/-- **The components of the image of a set** are the images of its components. -/
theorem parts_componentsIn_image :
    (Γ'.componentsIn (s.image e)).parts = (Γ.componentsIn s).parts.image (Finset.image e) := by
  ext C
  rw [mem_image]
  constructor
  · intro hC
    obtain ⟨b, hb, rfl⟩ := (Γ'.componentsIn (s.image e)).part_surjOn hC
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    exact ⟨_, (Γ.componentsIn s).part_mem.2 ha, (part_componentsIn_image e a).symm⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Γ.componentsIn s).part_surjOn hC
    rw [← part_componentsIn_image]
    exact (Γ'.componentsIn _).part_mem.2 (mem_image_of_mem e ha)

/-- The part of the image of `s` which touches the image of `t` is the image of the part of `s`
which touches `t`. -/
theorem touchingPart_image :
    Γ'.touchingPart (s.image e) (t.image e) = (Γ.touchingPart s t).image e := by
  ext a
  obtain ⟨a, rfl⟩ := e.surjective a
  simp only [e.injective.mem_finset_image, mem_touchingPart, part_componentsIn_image,
    disjoint_image e.injective]

end SimpleGraph
