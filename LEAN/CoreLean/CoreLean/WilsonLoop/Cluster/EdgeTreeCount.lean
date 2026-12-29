module

public import CoreLean.ClusterTreeGraph
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.EdgeTree

/-!
# The spanning trees of the tree-graph bound are trees of labelled edges — `lem:cluster-bounds`

Upstream's tree-graph bound (`CoreLean/ClusterTreeGraph.lean`; Core `lem:cluster-bounds`) counts
the spanning trees of a multigraph by the number `CoreLean.TreeGraph.tau` of its connected spanning
sets of edges with one edge fewer than vertices.  This file identifies them with the trees
`IsEdgeTree` of `ForMathlib/Combinatorics/EdgeTree.lean`, so that the rooted forests, the images
and the unions of trees given there apply to the trees which `tau` counts.

## Main statements

* `CoreLean.TreeGraph.reflTransGen_adj_iff_reachable`: upstream's connectedness by the edges of a
  set is that of the simple graph `EdgeForest.edgeGraph`.
* `CoreLean.TreeGraph.isEdgeTree_coe_iff`: `IsEdgeTree` for finite sets in upstream's terms.
* `CoreLean.TreeGraph.tau_eq_card_isEdgeTree`: `tau` is the number of the trees on the vertices.

## References

* Core, `lem:cluster-bounds`.
-/

@[expose] public section

open Finset

namespace CoreLean.TreeGraph

variable {α β : Type*} {ends : β → Sym2 α} {Vs : Finset α} {S Es : Finset β}

/-- Two vertices are joined by a chain of edges of `S` if and only if they are joined in the simple
graph of `S`: a loop joins nothing new. -/
theorem reflTransGen_adj_iff_reachable {x y : α} : Relation.ReflTransGen (Adj ends S) x y ↔
    (EdgeForest.edgeGraph ends (S : Set β)).Reachable x y := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases h : b = c
      · exact h ▸ ih
      · exact ih.tail (EdgeForest.edgeGraph_adj.2 ⟨hbc, h⟩)
  · exact Relation.ReflTransGen.mono (fun _ _ h ↦ (EdgeForest.edgeGraph_adj.1 h).1) x y

/-- **The trees of labelled edges on a finite set of vertices** are the connected spanning sets of
edges with one edge fewer than vertices (Core, `lem:cluster-bounds`). -/
theorem isEdgeTree_coe_iff : IsEdgeTree ends (Vs : Set α) (S : Set β) ↔
    WF Vs S ends ∧ Conn Vs ends S ∧ S.card + 1 = Vs.card := by
  constructor
  · refine fun h ↦ ⟨h.ends_mem, fun x hx y hy ↦ reflTransGen_adj_iff_reachable.2
      (h.reachable hx hy), ?_⟩
    simpa only [Set.ncard_coe_finset] using h.ncard_eq
  · rintro ⟨h, hc, hn⟩
    exact ⟨h, fun x y hx hy ↦ reflTransGen_adj_iff_reachable.1 (hc x hx y hy), S.finite_toSet,
      by simpa only [Set.ncard_coe_finset] using hn⟩

open Classical in
/-- **`τ(G)` is the number of the trees of labelled edges on the vertices of `G`** (Core,
`lem:cluster-bounds`), for a multigraph whose edges have their ends among its vertices. -/
theorem tau_eq_card_isEdgeTree (h : WF Vs Es ends) :
    tau Vs Es ends =
      #(Es.powerset.filter fun T : Finset β ↦ IsEdgeTree ends (Vs : Set α) (T : Set β)) := by
  refine congrArg card (filter_congr fun T hT ↦ ?_)
  have hT' : WF Vs T ends := fun e he ↦ h e (mem_powerset.1 hT he)
  rw [isEdgeTree_coe_iff, and_iff_right hT']

end CoreLean.TreeGraph
