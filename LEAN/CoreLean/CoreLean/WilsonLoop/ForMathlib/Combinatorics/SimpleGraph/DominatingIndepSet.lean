module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Independent sets which dominate

Every finite set `s` of vertices of a graph has a subset `t` which is independent and which
dominates `s`: every vertex of `s` lies in `t` or is adjacent to a vertex of `t`.  A maximal
independent subset has this property; we build one greedily.  For a reflexive and symmetric
relation `r`, read as the adjacency of a graph, this is a subset `t` of `s` no two of whose
members are related and to a member of which every member of `s` is related: a maximal separated
subset, in the language of packings and coverings.

This is the combinatorial step of the packing arguments of [WL] (`lem:coarse-cubes`: the coarse
cubes met by a union are within the distance `2` of a family of coarse cubes at mutual distances
of at least `3`).  Mathlib has the metric form, `Metric.IsCover.of_maximal_isSeparated`; the cubes
of the torus carry no metric instance, and the statement needs none.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Clique.lean`.

## Main statements

* `SimpleGraph.exists_isIndepSet_subset_dominating`: an independent subset of `s` which dominates
  `s`.
* `Finset.exists_subset_pairwise_not_forall_exists`: the same for a reflexive and symmetric
  relation.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), the proof of
  `lem:coarse-cubes`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α : Type*} (G : SimpleGraph α)

/-- **An independent subset which dominates**: every finite set `s` of vertices has an independent
subset `t` such that every vertex of `s` lies in `t` or is adjacent to a vertex of `t`. -/
theorem exists_isIndepSet_subset_dominating (s : Finset α) :
    ∃ t ⊆ s, G.IsIndepSet (t : Set α) ∧ ∀ x ∈ s, x ∈ t ∨ ∃ y ∈ t, G.Adj x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp [IsIndepSet], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t, hts, ht, hdom⟩ := ih
    by_cases hat : ∃ y ∈ t, G.Adj a y
    · refine ⟨t, hts.trans (subset_insert a s), ht, fun x hx ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      exacts [.inr hat, hdom x hx]
    · push Not at hat
      refine ⟨insert a t, insert_subset_insert a hts, ?_, fun x hx ↦ ?_⟩
      · rw [coe_insert]
        exact ht.insert fun y hy _ ↦ ⟨hat y hy, fun h ↦ hat y hy h.symm⟩
      · rcases mem_insert.1 hx with rfl | hx
        · exact .inl (mem_insert_self x t)
        · rcases hdom x hx with h | ⟨y, hy, hxy⟩
          exacts [.inl (mem_insert_of_mem h), .inr ⟨y, mem_insert_of_mem hy, hxy⟩]

end SimpleGraph

namespace Finset

variable {α : Type*} {r : α → α → Prop}

/-- **A maximal separated subset**: for a reflexive and symmetric relation `r`, every finite set `s`
has a subset `t` no two of whose members are related, and such that every member of `s` is related
to a member of `t`. -/
theorem exists_subset_pairwise_not_forall_exists (hrefl : ∀ x, r x x)
    (hsymm : ∀ ⦃x y⦄, r x y → r y x) (s : Finset α) :
    ∃ t ⊆ s, (t : Set α).Pairwise (fun x y ↦ ¬r x y) ∧ ∀ x ∈ s, ∃ y ∈ t, r x y := by
  obtain ⟨t, hts, ht, hdom⟩ :=
    (SimpleGraph.fromRel r).exists_isIndepSet_subset_dominating s
  refine ⟨t, hts, fun x hx y hy hxy h ↦ ht hx hy hxy ⟨hxy, .inl h⟩, fun x hx ↦ ?_⟩
  rcases hdom x hx with h | ⟨y, hy, -, hxy | hyx⟩
  exacts [⟨x, h, hrefl x⟩, ⟨y, hy, hxy⟩, ⟨y, hy, hsymm hyx⟩]

end Finset
