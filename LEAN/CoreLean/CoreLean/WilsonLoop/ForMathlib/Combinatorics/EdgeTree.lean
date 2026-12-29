module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.EdgeForest
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Finite trees of labelled edges

## Main definitions

* `IsEdgeTree e S T` says that the labelled edges `T` form a tree on `S`, without choosing a root.

## Main statements

* `EdgeForest.isEdgeTree` and `IsEdgeTree.nonempty_edgeForest` pass between a tree and a forest
  rooted at a single vertex. The root can be chosen anywhere in the tree.
* `isEdgeTree_iff_exists_edgeForest` expresses this equivalence for a finite vertex set.
* `IsEdgeTree.injOn` and `IsEdgeTree.not_isDiag` exclude parallel edges and loops.
* `IsEdgeTree.isTree` gives Mathlib's tree on the induced simple graph.
* `IsEdgeTree.map` transports a tree along a map injective on its vertices.
* `IsEdgeTree.nonempty_edgeForest_iUnion` joins trees by links into a rooted forest.

## Implementation notes

The ends `e : β → Sym2 V` are fixed and the two sets vary, as for `EdgeForest`. Connectivity
uses the underlying simple graph, but we count the labels in `T`. A loop or an extra parallel edge
therefore counts towards the edge budget even though it adds no connectivity. This is the criterion
in `CoreLean.TreeGraph.tau` for finite sets, expressed here for sets in arbitrary ambient types;
`CoreLean.TreeGraph.tau_eq_card_isEdgeTree` (`Cluster/EdgeTreeCount.lean`) says so.
`SimpleGraph.IsTree` alone would forget the labels. A separate `Graph V β` would require converting
between its incidence relation and the end map used by the forest.

## References

The trees of the shells and their images in the fine lattice in the remark after the Core's
`def:box-fluctuation`.
-/

@[expose] public section

variable {V β V' β' : Type*}

/-- The labelled edges `T` form a finite tree on `S` (Core, remark after `def:box-fluctuation`). -/
structure IsEdgeTree (e : β → Sym2 V) (S : Set V) (T : Set β) : Prop where
  /-- All ends belong to the vertex set. -/
  ends_mem : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S
  /-- Every two vertices are joined by the edges of the tree. -/
  reachable : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (EdgeForest.edgeGraph e T).Reachable x y
  /-- There are finitely many edges. -/
  finite_edges : T.Finite
  /-- There is one fewer edge than vertices. -/
  ncard_eq : T.ncard + 1 = S.ncard

variable {e : β → Sym2 V} {S : Set V} {T : Set β} {r : V}

/-- A forest with just one root in a finite vertex set is a tree, as for the shell in
`def:box-fluctuation`(ii). -/
theorem EdgeForest.isEdgeTree (F : EdgeForest e (S \ {r}) T) (hr : r ∈ S) (hS : S.Finite)
    (hT : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S) : IsEdgeTree e S T where
  ends_mem := hT
  reachable _ _ hx hy := (F.reachable_root hT hx).trans (F.reachable_root hT hy).symm
  finite_edges := F.image_parentEdge ▸ (hS.subset Set.sdiff_subset).image _
  ncard_eq := by rw [F.ncard_eq, Set.ncard_sdiff_singleton_add_one hr hS]

/-- The tree consisting of a single vertex has no edges (Core, `def:box-fluctuation`(ii)). -/
theorem isEdgeTree_singleton (e : β → Sym2 V) (x : V) : IsEdgeTree e {x} ∅ :=
  ⟨by simp, by simp, Set.finite_empty, by simp⟩

namespace IsEdgeTree

/-- The cardinality condition excludes infinite vertex sets, whose `ncard` is zero. -/
theorem finite_vertices (H : IsEdgeTree e S T) : S.Finite :=
  Set.finite_of_ncard_pos (H.ncard_eq ▸ Nat.succ_pos _)

/-- A tree has at least one vertex. -/
theorem nonempty (H : IsEdgeTree e S T) : S.Nonempty :=
  Set.nonempty_of_ncard_ne_zero (H.ncard_eq.symm.trans_ne (Nat.succ_ne_zero _))

/-- A tree can be rooted at any vertex (Core, remark after `def:box-fluctuation`). The total
parent edge function needs an edge label even at the root of a singleton tree. -/
theorem nonempty_edgeForest [Nonempty β] (H : IsEdgeTree e S T) (hr : r ∈ S) :
    Nonempty (EdgeForest e (S \ {r}) T) := by
  refine EdgeForest.nonempty_of_reachable H.finite_edges
    (fun x hx ↦ ⟨r, fun h ↦ h.2 rfl, H.reachable hx.1 hr⟩) ?_
  exact (Nat.add_right_cancel
    (H.ncard_eq.trans (Set.ncard_sdiff_singleton_add_one hr H.finite_vertices).symm)).le

/-- Choose a root and parents for a tree (Core, `def:box-fluctuation`(ii)). -/
theorem exists_edgeForest [Nonempty β] (H : IsEdgeTree e S T) :
    ∃ r ∈ S, Nonempty (EdgeForest e (S \ {r}) T) := by
  obtain ⟨r, hr⟩ := H.nonempty
  exact ⟨r, hr, H.nonempty_edgeForest hr⟩

/-- A tree has no parallel edges (Core, remark after `def:box-fluctuation`). -/
theorem injOn (H : IsEdgeTree e S T) : Set.InjOn e T := by
  intro b hb c hc h
  have : Nonempty β := ⟨b⟩
  obtain ⟨_, _, ⟨F⟩⟩ := H.exists_edgeForest
  obtain ⟨x, hx, rfl⟩ := F.exists_parentEdge_eq b hb
  obtain ⟨y, hy, rfl⟩ := F.exists_parentEdge_eq c hc
  exact congrArg F.parentEdge (F.injOn_ends_parentEdge hx hy h)

/-- A tree has no loops (Core, remark after `def:box-fluctuation`). -/
theorem not_isDiag (H : IsEdgeTree e S T) {b : β} (hb : b ∈ T) : ¬(e b).IsDiag := by
  have : Nonempty β := ⟨b⟩
  obtain ⟨_, _, ⟨F⟩⟩ := H.exists_edgeForest
  obtain ⟨x, hx, rfl⟩ := F.exists_parentEdge_eq b hb
  rw [F.ends_parentEdge x hx, Sym2.mk_isDiag_iff]
  exact F.parent_ne hx

open EdgeForest in
/-- Forgetting the labels gives a tree on the induced graph of the vertices of the tree
(Core, remark after `def:box-fluctuation`). Neither loops nor parallel edges are lost. -/
theorem isTree (H : IsEdgeTree e S T) : ((edgeGraph e T).induce S).IsTree := by
  have : Finite S := H.finite_vertices
  have : Nonempty S := H.nonempty.to_subtype
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨?_⟩, ?_⟩
  · intro x y
    obtain ⟨p⟩ := H.reachable x.property y.property
    exact ⟨p.induce S fun _ hz ↦ mem_of_edgeGraph_reachable H.ends_mem x.property
      (SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hz)⟩
  · have hd : Disjoint (e '' T) Sym2.diagSet := by
      rw [Set.disjoint_left]
      rintro _ ⟨b, hb, rfl⟩ h
      exact H.not_isDiag hb h
    have hs : e '' T ⊆ Set.range (Sym2.map (Subtype.val : S → V)) := by
      rintro ⟨x, y⟩ ⟨b, hb, h⟩
      have hm := H.ends_mem b hb
      rw [h] at hm
      exact ⟨s(⟨x, hm _ (Sym2.mem_mk_left _ _)⟩, ⟨y, hm _ (Sym2.mem_mk_right _ _)⟩), rfl⟩
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, SimpleGraph.edgeSet_induce, edgeGraph,
      SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left.mpr hd,
      Set.ncard_preimage_of_injective_subset_range (Sym2.map.injective Subtype.val_injective) hs,
      H.injOn.ncard_image, H.ncard_eq]

/-- An injection on vertices carries a tree to a tree (Core, `def:box-fluctuation`(iii)).
Preservation of ends suffices for the map of edge labels. -/
theorem map (H : IsEdgeTree e S T) {e' : β' → Sym2 V'} {f : V → V'} (hf : Set.InjOn f S)
    {g : β → β'} (hfg : ∀ b ∈ T, e' (g b) = (e b).map f) :
    IsEdgeTree e' (f '' S) (g '' T) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨b, _⟩
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by simpa using H.ncard_eq.symm : S.ncard = 1)
    simp only [Set.image_singleton, Set.image_empty]
    exact isEdgeTree_singleton _ _
  have : Nonempty β := ⟨b⟩
  obtain ⟨r, hr, ⟨F⟩⟩ := H.exists_edgeForest
  have hp : F.parent '' (S \ {r}) ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact H.ends_mem _ (F.parentEdge_mem x hx) _ (by simp [F.ends_parentEdge x hx])
  obtain ⟨F'⟩ := F.nonempty_map_sdiff_singleton
    (hf.mono (Set.union_subset (Set.insert_subset hr Set.Subset.rfl) hp)) hfg
  refine F'.isEdgeTree (Set.mem_image_of_mem _ hr) (H.finite_vertices.image _) ?_
  rintro _ ⟨b, hb, rfl⟩ y hy
  rw [hfg b hb] at hy
  obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hy
  exact Set.mem_image_of_mem f (H.ends_mem b hb x hx)

/-- The trees of disjoint layers joined by one link each to a lower rank or to the outside
form a forest (Core, `def:box-fluctuation`(iii)). No choice of roots is required of the caller. -/
theorem nonempty_edgeForest_iUnion [Nonempty β] {ι : Type*} [Finite ι] {S : ι → Set V}
    {T : ι → Set β} (H : ∀ i, IsEdgeTree e (S i) (T i))
    (hdisj : Pairwise (Function.onFun Disjoint S)) (l : ι → β) (rank : ι → ℕ)
    (hl : ∀ i, ∃ x ∈ S i, ∃ y, e (l i) = s(x, y) ∧ ∀ j, y ∈ S j → rank j < rank i) :
    Nonempty (EdgeForest e (⋃ i, S i) (⋃ i, insert (l i) (T i))) := by
  choose r hr F using fun i ↦ (H i).exists_edgeForest
  exact EdgeForest.nonempty_iUnion (fun i ↦ (F i).some) hr (fun i ↦ (H i).finite_vertices)
    hdisj (fun i ↦ (H i).ends_mem) l rank hl

end IsEdgeTree

/-- For finite vertices and edges with ends in that set, a tree is equivalently a forest
rooted at one of the vertices (Core, remark after `def:box-fluctuation`). The total parent
edge function needs a label even for a singleton. -/
theorem isEdgeTree_iff_exists_edgeForest [Nonempty β] (hS : S.Finite)
    (hT : ∀ b ∈ T, ∀ x ∈ e b, x ∈ S) :
    IsEdgeTree e S T ↔ ∃ r ∈ S, Nonempty (EdgeForest e (S \ {r}) T) := by
  refine ⟨IsEdgeTree.exists_edgeForest, ?_⟩
  rintro ⟨r, hr, ⟨F⟩⟩
  exact F.isEdgeTree hr hS hT
