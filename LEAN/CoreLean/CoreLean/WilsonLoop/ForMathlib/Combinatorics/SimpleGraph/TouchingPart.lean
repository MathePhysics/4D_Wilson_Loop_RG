module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

/-!
# Splitting a finite set of vertices into the components which meet a set and the others

A finite set `s` of vertices of a graph `Γ` is the union of `SimpleGraph.touchingPart Γ s t`, the
union of its components which meet a set `t`, and of the rest.  The two parts are separated, every
component of the first meets `t`, and the second is disjoint from `t`; conversely two sets with
these properties are the two parts of their union.  So a sum over the finite sets is a double sum
over such pairs.  This is the resummation behind the quotient of a marked polymer sum by the
unmarked one: the second sum is a polymer sum over the polymers which touch neither the marked set
nor the first part.

A Mathlib candidate, with `ComponentFamilies.lean`.

## Main statements

* `SimpleGraph.touchingPart_union_of_separated`: the part touching `t` of a union of two such sets.
* `SimpleGraph.sum_touchingPart_sdiff`: the double sum.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] {Γ : SimpleGraph α} {s t v w : Finset α}

/-- `s` is separated from a union of a family of finite sets iff it is separated from each of them
(for a family of sets, `separated_sup_right`). -/
theorem separated_biUnion_right {ι : Type*} {r : Set α} {u : Finset ι} {Q : ι → Finset α} :
    Γ.Separated r (u.biUnion Q : Finset α) ↔ ∀ i ∈ u, Γ.Separated r (Q i) := by
  simp only [Separated, mem_coe, mem_biUnion]
  exact ⟨fun h i hi a ha b hb ↦ h a ha b ⟨i, hi, hb⟩, fun h a ha b ⟨i, hi, hb⟩ ↦ h i hi a ha b hb⟩

/-- Every component of the part of `s` touching `t` meets `t`. -/
theorem componentsMeet_touchingPart : Γ.ComponentsMeet (Γ.touchingPart s t) t :=
  ((isComponentFamily_parts_componentsIn s).subset
    componentsMeeting_subset).componentsMeet_sup_iff.2 fun _ hC ↦ (mem_componentsMeeting.1 hC).2

/-- The rest of `s` is disjoint from `t`. -/
theorem disjoint_sdiff_touchingPart : Disjoint (s \ Γ.touchingPart s t) t :=
  Finset.disjoint_left.2 fun _ ha hat ↦
    (mem_sdiff.1 ha).2 (mem_touchingPart_of_mem (mem_sdiff.1 ha).1 hat)

/-- The rest of `s` is separated from the part of `s` touching `t`. -/
theorem separated_sdiff_touchingPart :
    Γ.Separated (s \ Γ.touchingPart s t : Finset α) (Γ.touchingPart s t : Finset α) := by
  intro a ha b hb
  obtain ⟨has, hat⟩ := mem_sdiff.1 (mem_coe.1 ha)
  refine ⟨fun h ↦ hat (h ▸ hb), fun hab ↦ hat (mem_touchingPart.2 ⟨has, ?_⟩)⟩
  obtain ⟨hbs, hbt⟩ := mem_touchingPart.1 (mem_coe.1 hb)
  rwa [(Γ.componentsIn s).part_eq_of_mem ((Γ.componentsIn s).part_mem.2 hbs)
    (mem_part_componentsIn.2 ⟨hbs, has, hab.symm.reachableIn (mem_coe.2 hbs) (mem_coe.2 has)⟩)]

/-- **The two parts of a union**: if every component of `v` meets `t` and `w` is separated from `v`
and disjoint from `t`, then `v` is the part of `v ∪ w` touching `t`. -/
theorem touchingPart_union_of_separated (hv : Γ.ComponentsMeet v t)
    (hwv : Γ.Separated (w : Set α) v) (hwt : Disjoint w t) : Γ.touchingPart (v ∪ w) t = v := by
  ext a
  rw [mem_touchingPart]
  constructor
  · rintro ⟨ha, hat⟩
    refine (mem_union.1 ha).resolve_right fun haw ↦ hat ?_
    refine hwt.mono_left fun b hb ↦ ?_
    obtain ⟨-, hbs, hab⟩ := mem_part_componentsIn.1 hb
    exact mem_coe.1 (hab.mem_of_closed (mem_coe.2 haw) fun c hc d hd hcd ↦
      (mem_union.1 (mem_coe.1 hd)).resolve_left fun hdv ↦ (hwv c hc d hdv).2 hcd)
  · refine fun ha ↦ ⟨mem_union_left w ha, fun hd ↦ hv _ ((Γ.componentsIn v).part_mem.2 ha) ?_⟩
    exact hd.mono_left (part_componentsIn_subset_of_subset subset_union_left a)

open scoped Classical in
/-- **A sum over the finite sets by the part touching `t` and the rest** is the double sum over the
sets `v` all of whose components meet `t` and the sets `w` separated from `v` and disjoint from
`t`. -/
theorem sum_touchingPart_sdiff [Fintype α] {M : Type*} [AddCommMonoid M] (t : Finset α)
    (f : Finset α → Finset α → M) :
    ∑ s, f (Γ.touchingPart s t) (s \ Γ.touchingPart s t) =
      ∑ v with Γ.ComponentsMeet v t,
        ∑ w with Disjoint w t ∧ Γ.Separated (w : Set α) v, f v w := by
  rw [sum_sigma']
  refine sum_nbij' (fun s ↦ ⟨Γ.touchingPart s t, s \ Γ.touchingPart s t⟩) (fun p ↦ p.1 ∪ p.2)
    (fun s _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun s _ ↦ union_sdiff_of_subset touchingPart_subset)
    (fun p hp ↦ ?_) fun _ _ ↦ rfl
  · simp only [mem_sigma, mem_filter, mem_univ, true_and]
    exact ⟨componentsMeet_touchingPart, disjoint_sdiff_touchingPart, separated_sdiff_touchingPart⟩
  · obtain ⟨v, w⟩ := p
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
    obtain ⟨hv, hwt, hwv⟩ := hp
    have hd : Disjoint v w := (disjoint_coe.1 hwv.disjoint).symm
    simp only [touchingPart_union_of_separated hv hwv hwt, union_sdiff_cancel_left hd]

end SimpleGraph
