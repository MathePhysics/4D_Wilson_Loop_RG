module

public import Mathlib.Topology.Connected.Basic

/-!
# Relative closedness of connected components

`closure_connectedComponentIn_inter` expresses the closedness of a component of a subspace
in the ambient space. Intersecting its closure with the subspace preserves preconnectedness,
so maximality gives the equality.

In [FV] §4 (`sec:flux`), this lets us test a lifted plaquette against a closed set once we
know that it lies over the unmarked region.
-/

@[expose] public section

open Set

/-- A connected component of `s` is closed relative to `s`, including when `x ∉ s`. -/
theorem closure_connectedComponentIn_inter {X : Type*} [TopologicalSpace X] (s : Set X) (x : X) :
    closure (connectedComponentIn s x) ∩ s = connectedComponentIn s x := by
  by_cases hx : x ∈ s
  · have h := subset_inter subset_closure (connectedComponentIn_subset s x)
    have hc := isPreconnected_connectedComponentIn.subset_closure h inter_subset_left
    exact Subset.antisymm
      (hc.subset_connectedComponentIn (h (mem_connectedComponentIn hx)) inter_subset_right) h
  · simp [connectedComponentIn_eq_empty hx]
