module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The iterates of a nonexpansive map

## Main statements

* `LipschitzWith.dist_iterate_le`: a nonexpansive map moves a point by at most `k` steps in `k`
  iterations.
-/

@[expose] public section

/-- **A nonexpansive map moves a point by at most `k` steps in `k` iterations.** -/
theorem LipschitzWith.dist_iterate_le {X : Type*} [PseudoMetricSpace X] {S : X → X}
    (hS : LipschitzWith 1 S) (x : X) (k : ℕ) : dist x (S^[k] x) ≤ k * dist x (S x) := by
  refine (dist_le_range_sum_dist (fun i ↦ S^[i] x) k).trans ?_
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range k) ↦
    hS.dist_iterate_succ_le_geometric x i
