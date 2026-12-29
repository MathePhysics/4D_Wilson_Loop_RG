module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

/-!
# Connected sets in a union of separated sets

Two sets of vertices are *separated* (`SimpleGraph.Separated`) if they are disjoint and no edge
joins them.  A walk inside the union of two separated sets never crosses from one to the other, so
a connected set in the union lies in one of them, and a component of a finite set is separated
from the rest of the set.  For the graph of the walls of the cubes of a grid these are the facts
behind the factorisation of the activities of a fluctuation integral over the linked classes
(Core, `lem:fluctuation-identity`(iii)).

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.ReachableIn.of_union_of_separated`: a walk inside `s ∪ t`, `s` and `t` separated,
  which starts in `s` stays in `s`.
* `SimpleGraph.Separated.subset_or_subset`: a connected set in `s ∪ t` lies in `s` or in `t`.
* `SimpleGraph.separated_sdiff_of_mem_parts`: a component of `s` is separated from the rest of
  `s`, also in every smaller graph.
* `SimpleGraph.ReachableIn.inter_of_separated`, `SimpleGraph.part_componentsIn_inter`: a walk inside
  `s` from a vertex of a part `s ∩ t` separated from the rest of `s` is a walk inside `s ∩ t`, and
  the component of the vertex is the same in `s` and in `s ∩ t`.
* `SimpleGraph.eq_prod_parts_componentsIn`: a function multiplicative on separated unions is the
  product of its values on the components.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii) and its proof
  (the linked classes), `def:localisation`(iii) (the components of a union of cubes).
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α : Type*} {Γ Γ' : SimpleGraph α} {s t W : Set α} {a b : α}

/-- **A walk inside a union of separated sets stays in the set where it starts.** -/
theorem ReachableIn.of_union_of_separated (h : Γ.ReachableIn (s ∪ t) a b) (hst : Γ.Separated s t)
    (ha : a ∈ s) : Γ.ReachableIn s a b := by
  induction h with
  | refl => exact ReachableIn.rfl
  | @tail u v _ huv ih =>
    have hu := ih.mem ha
    have hv : v ∈ s := huv.2.2.resolve_right fun hvt ↦ (hst u hu v hvt).2 huv.1
    exact ih.trans (huv.1.reachableIn hu hv)

/-- **A connected set in a union of separated sets lies in one of them.** -/
theorem Separated.subset_or_subset (h : Γ.Separated s t) (hW : (Γ.induce W).Connected)
    (hWst : W ⊆ s ∪ t) : W ⊆ s ∨ W ⊆ t := by
  obtain ⟨⟨a, ha⟩, hW⟩ := connected_induce_iff_reachableIn.1 hW
  rcases hWst ha with has | hat
  · exact Or.inl fun b hb ↦ (((hW a ha b hb).mono le_rfl hWst).of_union_of_separated h has).mem has
  · refine Or.inr fun b hb ↦ ?_
    have hab := (hW a ha b hb).mono le_rfl (hWst.trans (Set.union_comm s t).subset)
    exact (hab.of_union_of_separated h.symm hat).mem hat

/-- **A component of a finite set is separated from the rest of the set**, also in every smaller
graph: no vertex of the rest is joined to it by an edge. -/
theorem separated_sdiff_of_mem_parts [DecidableEq α] {s C : Finset α}
    (hC : C ∈ (Γ'.componentsIn s).parts) (hΓ : Γ ≤ Γ') : Γ.Separated (C : Set α) ↑(s \ C) := by
  obtain ⟨a, -, rfl⟩ := (Γ'.componentsIn s).part_surjOn hC
  intro x hx y hy
  simp only [mem_coe, mem_sdiff] at hx hy
  have hx' := mem_part_componentsIn.1 hx
  refine ⟨by rintro rfl; exact hy.2 hx, fun hxy ↦ hy.2 ?_⟩
  exact mem_part_componentsIn.2 ⟨hx'.1, hy.1, hx'.2.2.trans ((hΓ hxy).reachableIn hx'.2.1 hy.1)⟩

/-- **A walk inside `s` from a vertex of a part `s ∩ t` separated from the rest is a walk inside the
part.** -/
theorem ReachableIn.inter_of_separated (h : Γ.ReachableIn s a b)
    (hst : Γ.Separated (s ∩ t) (s \ t)) (ha : a ∈ s ∩ t) : Γ.ReachableIn (s ∩ t) a b := by
  rw [← Set.inter_union_sdiff s t] at h
  exact h.of_union_of_separated hst ha

/-- **The components in a part `s ∩ t` separated from the rest of `s`** are components of `s`: a
vertex of the part has the same component in `s ∩ t` and in `s`. -/
theorem part_componentsIn_inter [DecidableEq α] {s t : Finset α} {a : α}
    (hst : Γ.Separated (↑(s ∩ t) : Set α) ↑(s \ t)) (ha : a ∈ s ∩ t) :
    (Γ.componentsIn (s ∩ t)).part a = (Γ.componentsIn s).part a := by
  refine Subset.antisymm (part_componentsIn_subset_of_subset inter_subset_left a) fun b hb ↦ ?_
  obtain ⟨-, -, hab⟩ := mem_part_componentsIn.1 hb
  rw [coe_inter, coe_sdiff] at hst
  have h := hab.inter_of_separated hst (by simpa using ha)
  rw [← coe_inter] at h
  exact mem_part_componentsIn.2 ⟨ha, h.mem ha, h⟩

/-- **A function multiplicative on separated unions is the product over the components**: if
`φ (t ∪ u) = φ t * φ u` for nonempty separated `t`, `u`, then `φ s` is the product of `φ` over the
components of a nonempty finite set `s`. -/
theorem eq_prod_parts_componentsIn [DecidableEq α] {M : Type*} [CommMonoid M]
    {φ : Finset α → M}
    (hφ : ∀ t u : Finset α, Γ.Separated (t : Set α) u → t.Nonempty → u.Nonempty →
      φ (t ∪ u) = φ t * φ u)
    {s : Finset α} (hs : s.Nonempty) : φ s = ∏ C ∈ (Γ.componentsIn s).parts, φ C := by
  -- the statement for the union of a nonempty family of components
  have key : ∀ S : Finset (Finset α), S.Nonempty → Γ.IsComponentFamily S →
      φ (S.sup id) = ∏ C ∈ S, φ C := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton C => simp
    | cons C S hC hS ih =>
      intro hF
      have hF' : Γ.IsComponentFamily S := hF.subset (subset_cons hC)
      have hne : ∀ C' ∈ cons C S hC, C'.Nonempty := fun C' h' ↦ by
        obtain ⟨⟨a, ha⟩⟩ := (hF.1 C' h').nonempty
        exact ⟨a, ha⟩
      rw [sup_cons, prod_cons, id, hφ, ih hF']
      · exact separated_sup_right.2 fun C' hC' ↦
          hF.2 (mem_cons_self C S) (mem_cons_of_mem hC') fun h ↦ hC (h ▸ hC')
      · exact hne C (mem_cons_self C S)
      · obtain ⟨C', hC'⟩ := hS
        exact (hne C' (mem_cons_of_mem hC')).mono (le_sup (f := id) hC')
  have h := key _ ((Γ.componentsIn s).parts_nonempty hs.ne_empty)
    (isComponentFamily_parts_componentsIn s)
  rwa [(Γ.componentsIn s).sup_parts] at h

end SimpleGraph
