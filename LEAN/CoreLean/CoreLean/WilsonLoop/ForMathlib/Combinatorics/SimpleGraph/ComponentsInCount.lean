module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn

@[expose] public section

/-!
# Counting the connected components of a finite set of vertices

For a graph `Γ` and finite sets of vertices, this file counts the components
`SimpleGraph.componentsIn Γ s` of `ComponentsIn.lean`: a union has at most as many components as
its pieces together, and the number of components is the number of connected components of the
induced graph `Γ.induce s` (Mathlib's `ConnectedComponent`).

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.subset_part_componentsIn_of_connected`: a connected subset of `s` lies in the
  component of each of its vertices.
* `SimpleGraph.card_parts_componentsIn_biUnion_le`, `SimpleGraph.card_parts_componentsIn_union_le`:
  the components of a union are at most as many as those of its pieces together.
* `SimpleGraph.natCard_connectedComponent_induce`: the number of the components of `s` is the
  number of the connected components of `Γ.induce s`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:activity-sum` (the second
  bound of `eq:activity-sum-counts`: every component of `Z₀` contains a domain or an end of a
  bond), `lem:contracted-geometry`(i) (the number `n_D` of the components of `D`).
-/

open Finset

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] {Γ : SimpleGraph α} {s t : Finset α} {a : α}

/-- **A connected subset of `s` lies in the component of each of its vertices.** -/
theorem subset_part_componentsIn_of_connected (ht : (Γ.induce (t : Set α)).Connected)
    (hts : t ⊆ s) (ha : a ∈ t) : t ⊆ (Γ.componentsIn s).part a := fun b hb ↦ by
  rw [mem_part_componentsIn]
  exact ⟨hts ha, hts hb,
    ((connected_induce_iff_reachableIn.1 ht).2 a ha b hb).mono le_rfl (coe_subset.2 hts)⟩

/-- **The components of a union are at most as many as those of its pieces together**: every
component of `⋃_{i ∈ I} s_i` contains a component of some `s_i`, and distinct components of the
union contain distinct ones. -/
theorem card_parts_componentsIn_biUnion_le {ι : Type*} (I : Finset ι) (s : ι → Finset α) :
    #(Γ.componentsIn (I.biUnion s)).parts ≤ ∑ i ∈ I, #(Γ.componentsIn (s i)).parts := by
  rw [← card_sigma]
  have key : ∀ C ∈ (Γ.componentsIn (I.biUnion s)).parts,
      ∃ p ∈ I.sigma fun i ↦ (Γ.componentsIn (s i)).parts, p.2 ⊆ C := by
    intro C hC
    obtain ⟨a, haC⟩ := (Γ.componentsIn _).nonempty_of_mem_parts hC
    obtain ⟨i, hi, has⟩ := mem_biUnion.1 ((Γ.componentsIn _).le hC haC)
    refine ⟨⟨i, (Γ.componentsIn (s i)).part a⟩, mem_sigma.2 ⟨hi, (Γ.componentsIn _).part_mem.2 has⟩,
      ?_⟩
    rw [← (Γ.componentsIn _).part_eq_of_mem hC haC]
    exact subset_part_componentsIn_of_connected
      (connected_induce_of_mem_parts ((Γ.componentsIn _).part_mem.2 has))
      (((Γ.componentsIn _).part_subset a).trans (subset_biUnion_of_mem s hi))
      ((Γ.componentsIn _).mem_part_self.2 has)
  choose f hf hfC using key
  rw [← card_attach]
  refine card_le_card_of_injOn (fun C ↦ f C.1 C.2) (fun C _ ↦ hf C.1 C.2)
    fun C _ C' _ hCC' ↦ Subtype.ext ?_
  obtain ⟨b, hb⟩ := (Γ.componentsIn _).nonempty_of_mem_parts (mem_sigma.1 (hf C.1 C.2)).2
  exact (Γ.componentsIn _).eq_of_mem_parts C.2 C'.2 (hfC C.1 C.2 hb)
    (hfC C'.1 C'.2 ((congrArg Sigma.snd hCC' : _) ▸ hb))

/-- **The components of `s ∪ t` are at most as many as those of `s` and of `t` together.** -/
theorem card_parts_componentsIn_union_le (s t : Finset α) :
    #(Γ.componentsIn (s ∪ t)).parts ≤
      #(Γ.componentsIn s).parts + #(Γ.componentsIn t).parts := by
  have h := card_parts_componentsIn_biUnion_le (Γ := Γ) univ fun b : Bool ↦ bif b then s else t
  have hst : (univ.biUnion fun b : Bool ↦ bif b then s else t) = s ∪ t := by
    ext; simp
  rwa [hst, Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at h

variable (Γ) in
/-- **The components of `s` are the connected components of `Γ.induce s`**: their numbers agree. -/
theorem natCard_connectedComponent_induce (s : Finset α) :
    Nat.card (Γ.induce (s : Set α)).ConnectedComponent = #(Γ.componentsIn s).parts := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (ConnectedComponent.lift
    (fun v : (s : Set α) ↦ (⟨(Γ.componentsIn s).part v.1, (Γ.componentsIn s).part_mem.2 v.2⟩ :
      (Γ.componentsIn s).parts)) fun v w p _ ↦ Subtype.ext ?_) ⟨?_, ?_⟩
  · exact (Γ.componentsIn s).part_eq_of_mem ((Γ.componentsIn s).part_mem.2 v.2)
      ((mem_part_componentsIn_iff_connectedComponentMk_eq v.2 w.2).2
        (ConnectedComponent.sound ⟨p⟩)) |>.symm
  · intro K K' hKK'
    induction K using ConnectedComponent.ind with | h v => ?_
    induction K' using ConnectedComponent.ind with | h w => ?_
    simp only [ConnectedComponent.lift_mk, Subtype.mk.injEq] at hKK'
    have hw : w.1 ∈ (Γ.componentsIn s).part v.1 :=
      hKK' ▸ (Γ.componentsIn s).mem_part_self.2 w.2
    exact (mem_part_componentsIn_iff_connectedComponentMk_eq v.2 w.2).1 hw
  · rintro ⟨C, hC⟩
    obtain ⟨a, ha, rfl⟩ := (Γ.componentsIn s).part_surjOn hC
    exact ⟨(Γ.induce (s : Set α)).connectedComponentMk ⟨a, ha⟩, rfl⟩

end SimpleGraph
