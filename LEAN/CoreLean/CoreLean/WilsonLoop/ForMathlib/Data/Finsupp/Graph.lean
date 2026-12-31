module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Finitely supported functions as their graphs

A finitely supported function `f : α →₀ M` is determined by its graph `f.graph`, the finite set of
the pairs `(a, f a)` with `f a ≠ 0` (`Finsupp.graph_injective`).  This file describes the image:
the finite sets of pairs with nonzero second coordinates and pairwise distinct first coordinates
(`Finsupp.IsGraph`), and gives the equivalence `Finsupp.graphEquiv` between the finitely supported
functions and these sets.

For multiplicities `μ : ι →₀ ℕ` the pairs `(i, μ(i))` of the graph are the *occurrences* of the
indices: a sum over the multiplicities is a sum over the finite sets of occurrences of distinct
indices (`Finsupp.hasSum_graph_iff`), a form in which the occurrences can be grouped with other
constituents of a polymer expansion ([WL] `sec:count`, the occurrence vertices).

## Main definitions

* `Finsupp.IsGraph`: a finite set of pairs with nonzero second coordinates and pairwise distinct
  first coordinates.
* `Finsupp.ofGraph`: the finitely supported function `Σ_{(a, m) ∈ s} single a m` of a finite set of
  pairs.
* `Finsupp.graphEquiv`: `(α →₀ M) ≃ {s // IsGraph s}`, and `Finsupp.graphEquivOfSubset` for the
  functions supported in a set.

## Main statements

* `Finsupp.prod_graph`: `∏_{(a, m) ∈ f.graph} g a m = f.prod g`.
* `Finsupp.graph_ofGraph`, `Finsupp.ofGraph_graph`: the two maps are inverse.
* `Finsupp.hasSum_graph_iff`, `Finsupp.hasSum_subtype_graph_iff`: a sum of `f.prod g` over the
  finitely supported functions (supported in a set) is the sum of `∏_{(a, m) ∈ s} g a m` over the
  graphs `s` (with first coordinates in the set); `Finsupp.summable_graph_iff`,
  `Finsupp.summable_subtype_graph_iff`.

A Mathlib candidate, for `Mathlib/Data/Finsupp/Basic.lean`, next to `Finsupp.graph`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:count`,
  `eq:old-occurrences`.
-/

@[expose] public section

open Finset

namespace Finsupp

variable {α M : Type*}

/-- **A product over the support is a product over the graph**:
`f.prod g = ∏_{(a, m) ∈ f.graph} g a m`.  For multiplicities `μ`, the pairs `(i, μ(i))` of the
graph are the occurrences of the indices. -/
theorem prod_graph [Zero M] {N : Type*} [CommMonoid N] (f : α →₀ M) (g : α → M → N) :
    ∏ p ∈ f.graph, g p.1 p.2 = f.prod g := by
  rw [Finsupp.graph, prod_map]
  rfl

section IsGraph

variable [Zero M]

/-- **A graph**: a finite set of pairs `(a, m)` with `m ≠ 0` and pairwise distinct first
coordinates, the graph of a finitely supported function (`Finsupp.graphEquiv`). -/
def IsGraph (s : Finset (α × M)) : Prop :=
  (∀ p ∈ s, p.2 ≠ 0) ∧ (s : Set (α × M)).Pairwise fun p q ↦ p.1 ≠ q.1

/-- The empty set is a graph, that of the zero function. -/
@[simp] theorem isGraph_empty : IsGraph (∅ : Finset (α × M)) :=
  ⟨by simp, by simp⟩

/-- The graph of a finitely supported function is a graph. -/
theorem isGraph_graph (f : α →₀ M) : IsGraph f.graph := by
  refine ⟨fun p hp ↦ (mem_graph_iff.1 hp).2, fun p hp q hq hpq h ↦ hpq ?_⟩
  have hp' := (mem_graph_iff.1 (Finset.mem_coe.1 hp)).1
  have hq' := (mem_graph_iff.1 (Finset.mem_coe.1 hq)).1
  exact Prod.ext h (by rw [← hp', ← hq', h])

/-- The first coordinate of a pair of the graph lies in the support (the first coordinates are the
support, `Finsupp.image_fst_graph`). -/
theorem fst_mem_support_of_mem_graph {f : α →₀ M} {p : α × M} (hp : p ∈ f.graph) :
    p.1 ∈ f.support :=
  mem_support_iff.2 ((mem_graph_iff.1 hp).1 ▸ (mem_graph_iff.1 hp).2)

/-- **The support in terms of the graph**: `f` is supported in `S` iff the first coordinates of
its graph lie in `S`. -/
theorem support_subset_iff_forall_mem_graph {f : α →₀ M} {S : Set α} :
    ↑f.support ⊆ S ↔ ∀ p ∈ f.graph, p.1 ∈ S := by
  refine ⟨fun h p hp ↦ h (fst_mem_support_of_mem_graph hp), fun h a ha ↦ ?_⟩
  exact h (a, f a) (mem_graph_iff.2 ⟨rfl, mem_support_iff.1 ha⟩)

end IsGraph

section AddCommMonoid

variable [AddCommMonoid M]

/-- **The finitely supported function of a finite set of pairs**: `Σ_{(a, m) ∈ s} single a m`.  On
a graph its value at `a` is the second coordinate of the pair over `a`, `0` if there is none. -/
noncomputable def ofGraph (s : Finset (α × M)) : α →₀ M :=
  ∑ p ∈ s, single p.1 p.2

theorem ofGraph_apply_of_mem {s : Finset (α × M)} (hs : IsGraph s) {a : α} {m : M}
    (h : (a, m) ∈ s) : ofGraph s a = m := by
  classical
  rw [ofGraph, finsetSum_apply, sum_eq_single_of_mem (a, m) h fun q hq hqa ↦ ?_, single_eq_same]
  exact single_eq_of_ne (hs.2 hq h hqa).symm

theorem ofGraph_apply_eq_zero {s : Finset (α × M)} {a : α} (h : ∀ p ∈ s, p.1 ≠ a) :
    ofGraph s a = 0 := by
  rw [ofGraph, finsetSum_apply]
  exact sum_eq_zero fun p hp ↦ single_eq_of_ne (h p hp).symm

/-- **A graph is the graph of its function.** -/
theorem graph_ofGraph {s : Finset (α × M)} (hs : IsGraph s) : (ofGraph s).graph = s := by
  ext ⟨a, m⟩
  rw [mem_graph_iff]
  constructor
  · rintro ⟨hm, hm0⟩
    by_contra hnot
    by_cases ha : ∃ p ∈ s, p.1 = a
    · obtain ⟨⟨a', m'⟩, hp, rfl⟩ := ha
      rw [ofGraph_apply_of_mem hs hp] at hm
      exact hnot (hm ▸ hp)
    · exact hm0 (hm ▸ ofGraph_apply_eq_zero fun p hp hpa ↦ ha ⟨p, hp, hpa⟩)
  · intro h
    exact ⟨ofGraph_apply_of_mem hs h, hs.1 _ h⟩

/-- **A finitely supported function is the function of its graph.** -/
theorem ofGraph_graph (f : α →₀ M) : ofGraph f.graph = f := by
  rw [ofGraph, graph, sum_map]
  exact f.sum_single

/-- **Finitely supported functions are their graphs**: `f ↦ f.graph` is an equivalence onto the
finite sets of pairs with nonzero second coordinates and pairwise distinct first coordinates. -/
@[simps]
noncomputable def graphEquiv : (α →₀ M) ≃ {s : Finset (α × M) // IsGraph s} where
  toFun f := ⟨f.graph, isGraph_graph f⟩
  invFun s := ofGraph s.1
  left_inv := ofGraph_graph
  right_inv s := Subtype.ext (graph_ofGraph s.2)

/-- **A sum over the finitely supported functions is a sum over their graphs**: the sum of
`f.prod g` over `f : α →₀ M` is the sum of `∏_{(a, m) ∈ s} g a m` over the graphs `s`.  For
multiplicities, a sum over the multiplicities is a sum over the finite sets of occurrences
`(i, n)`, `n ≠ 0`, of distinct indices. -/
theorem hasSum_graph_iff {N : Type*} [CommSemiring N] [TopologicalSpace N]
    (g : α → M → N) {a : N} :
    HasSum (fun s : {s : Finset (α × M) // IsGraph s} ↦ ∏ p ∈ s.1, g p.1 p.2) a ↔
      HasSum (fun f : α →₀ M ↦ f.prod g) a := by
  rw [← graphEquiv.symm.hasSum_iff]
  refine Iff.of_eq (congrArg (HasSum · a) (funext fun s ↦ ?_))
  rw [Function.comp_apply, graphEquiv_symm_apply, ← prod_graph, graph_ofGraph s.2]

/-- The products over the graphs are summable iff the products over the finitely supported
functions are (`Finsupp.hasSum_graph_iff`). -/
theorem summable_graph_iff {N : Type*} [CommSemiring N] [TopologicalSpace N] (g : α → M → N) :
    Summable (fun s : {s : Finset (α × M) // IsGraph s} ↦ ∏ p ∈ s.1, g p.1 p.2) ↔
      Summable (fun f : α →₀ M ↦ f.prod g) :=
  exists_congr fun _ ↦ hasSum_graph_iff g

/-- **The graphs of the functions supported in a set**: `f ↦ f.graph` restricts to an equivalence
between the finitely supported functions with support in `S` and the graphs whose first
coordinates lie in `S`.  Composed with `Equiv.finsetSubtypeComm`, these are the finite sets of
pairs of `S × M` with pairwise distinct first coordinates. -/
@[simps]
noncomputable def graphEquivOfSubset (S : Set α) :
    {f : α →₀ M // ↑f.support ⊆ S} ≃ {s : Finset (α × M) // IsGraph s ∧ ∀ p ∈ s, p.1 ∈ S} where
  toFun f := ⟨f.1.graph, isGraph_graph f.1, support_subset_iff_forall_mem_graph.1 f.2⟩
  invFun s := ⟨ofGraph s.1, by
    rw [support_subset_iff_forall_mem_graph, graph_ofGraph s.2.1]
    exact s.2.2⟩
  left_inv f := Subtype.ext (ofGraph_graph f.1)
  right_inv s := Subtype.ext (graph_ofGraph s.2.1)

/-- **A sum over the functions supported in a set is a sum over their graphs**: the sum of
`f.prod g` over the `f : α →₀ M` supported in `S` is the sum of `∏_{(a, m) ∈ s} g a m` over the
graphs `s` whose first coordinates lie in `S`. -/
theorem hasSum_subtype_graph_iff {N : Type*} [CommSemiring N] [TopologicalSpace N] (S : Set α)
    (g : α → M → N) {a : N} :
    HasSum (fun s : {s : Finset (α × M) // IsGraph s ∧ ∀ p ∈ s, p.1 ∈ S} ↦
        ∏ p ∈ s.1, g p.1 p.2) a ↔
      HasSum (fun f : {f : α →₀ M // ↑f.support ⊆ S} ↦ f.1.prod g) a := by
  rw [← (graphEquivOfSubset S).symm.hasSum_iff]
  refine Iff.of_eq (congrArg (HasSum · a) (funext fun s ↦ ?_))
  rw [Function.comp_apply, graphEquivOfSubset_symm_apply_coe, ← prod_graph, graph_ofGraph s.2.1]

/-- The products over the graphs in `S` are summable iff the products over the finitely supported
functions with support in `S` are (`Finsupp.hasSum_subtype_graph_iff`). -/
theorem summable_subtype_graph_iff {N : Type*} [CommSemiring N] [TopologicalSpace N] (S : Set α)
    (g : α → M → N) :
    Summable (fun s : {s : Finset (α × M) // IsGraph s ∧ ∀ p ∈ s, p.1 ∈ S} ↦
        ∏ p ∈ s.1, g p.1 p.2) ↔
      Summable (fun f : {f : α →₀ M // ↑f.support ⊆ S} ↦ f.1.prod g) :=
  exists_congr fun _ ↦ hasSum_subtype_graph_iff S g

end AddCommMonoid

end Finsupp
