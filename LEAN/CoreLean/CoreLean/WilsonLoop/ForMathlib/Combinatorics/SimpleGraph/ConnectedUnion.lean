module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn

/-!
# Connected unions indexed by a connected graph

Lift a walk in the index graph to a walk through connected sets of vertices.
For [WL] `lem:group-covering`(i) the contacts can be shared vertices or edges.
-/

public section

open Finset

namespace SimpleGraph

/-- The union of a connected family of connected sets is connected if adjacent
indices give sets that intersect or have an edge between them. -/
theorem connected_induce_biUnion {ι V : Type*} [DecidableEq V] {H : SimpleGraph ι}
    {G : SimpleGraph V} {s : Finset ι} {A : ι → Finset V}
    (hs : (H.induce (s : Set ι)).Connected)
    (hA : ∀ i ∈ s, (G.induce (A i : Set V)).Connected)
    (he : ∀ i ∈ s, ∀ j ∈ s, H.Adj i j → ∃ x ∈ A i, ∃ y ∈ A j, x = y ∨ G.Adj x y) :
    (G.induce (s.biUnion A : Set V)).Connected := by
  obtain ⟨⟨b, hb⟩, walk⟩ := connected_induce_iff_reachableIn.1 hs
  have sub {i} (hi : i ∈ s) : (A i : Set V) ⊆ (s.biUnion A : Set V) :=
    coe_subset.2 (subset_biUnion_of_mem A hi)
  have inside {i} (hi : i ∈ s) {x y} (hx : x ∈ A i) (hy : y ∈ A i) :
      G.ReachableIn (s.biUnion A) x y :=
    ((connected_induce_iff_reachableIn.1 (hA i hi)).2 x hx y hy).mono le_rfl (sub hi)
  obtain ⟨x, hx⟩ := (connected_induce_iff_reachableIn.1 (hA b hb)).1
  have root (y) (hyU : y ∈ s.biUnion A) : G.ReachableIn (s.biUnion A) x y := by
    obtain ⟨i, hi, hy⟩ := mem_biUnion.1 hyU
    clear hyU
    induction walk b hb i hi generalizing y with
    | refl => exact inside hb hx hy
    | tail _ e ih =>
      obtain ⟨u, hu, v, hv, huv⟩ := he _ e.2.1 _ e.2.2 e.1
      refine (ih u e.2.1 hu).trans (ReachableIn.trans ?_ (inside e.2.2 hv hy))
      rcases huv with rfl | h
      · exact .rfl
      exact h.reachableIn (sub e.2.1 hu) (sub e.2.2 hv)
  exact connected_induce_iff_reachableIn.2
    ⟨⟨x, sub hb hx⟩, fun u hu v hv ↦ (root u hu).symm.trans (root v hv)⟩

end SimpleGraph
