module

public import CoreLean.WilsonLoop.Cluster.RootMatch

/-!
# Convergence of a fixed allocation along consecutive root matches — [WL] `eq:allocation`

In the recovery of the step factor ([WL], the paragraph before `eq:recover-step`) a square is fixed
while the torus grows. The allocated logarithm of `eq:allocation` is then a sum of densities over a
fixed finite set of traversals, and its limit along the covers is the inner limit of the recovery.
Here this limit is obtained from matches of the clusters at the roots on *consecutive* covers,
`ClusterGas.RootMatch`, whose errors and tails are summable. The clusters, and even the positions,
may be of a different type on every cover: no common set of keys for the clusters is needed.

## Main statements

* `ClusterGas.exists_tendsto_sum_density_sub_of_rootMatch`: the sum of the densities over a fixed
  finite set of roots, minus a constant (the line and corner terms of `eq:flat-part`), converges.

## Implementation notes

* All hypotheses on the gases are for large `n` only, so nothing is asked of the finitely many
  covers in which the square does not yet have enough clearance.
* A positive lower bound for `e^{-r n} (C n + C (n + 1))` contradicts summability. Clusters with
  long arcs that persist on all covers must therefore be included in the comparison. For a fixed
  square and its lift, the whole-loop case of `def:dressed-loop`(vi) allows these arcs.
* The limit is not identified with the density of a limit gas. Where the clusters have common keys,
  `TorusGasSequence.Controlled.tendsto_sum_density_sub` does this.
* At a step with an `𝐑`-operation the theorem applies separately to the ordinary clusters
  and to those with a group made by the operation (`prop:r-flat-part`); the two limits add up to the
  inner limit that `LoopFunctional.exists_tendsto_squareValue` takes as a hypothesis.

## References

* [WL] `prop:torus-consistency`, `eq:allocation`, `eq:density-comparison`, `prop:r-flat-part`, and
  the paragraph before `eq:recover-step`.
-/

public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

namespace ClusterGas

/-- **The allocated logarithm of a fixed square converges along consecutive matches** ([WL]
`eq:allocation`, `prop:torus-consistency`(ii)): for a fixed finite set `B` of traversals, read as
the roots `b n i` of the gas `g n`, the sum of the densities minus a constant `z` (the line and
corner terms of `eq:flat-part`, which do not depend on the cover) converges. The cost `r i` and the
error `δ i` of the matches may depend on the traversal. The root bounds, matches and summability
are assumed here (expected from `eq:root-bound` or `eq:operation-root`, `prop:torus-consistency`(i)
and the growth in `eq:torus-margin`). -/
theorem exists_tendsto_sum_density_sub_of_rootMatch
    {K ι : ℕ → Type*} {B : Type*} [Fintype B]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ∀ n, ClusterGas (K n) (ι n) E) (b : ∀ n, B → ι n)
    {D : ∀ n, K n → ℝ} {C : ℕ → ℝ} (r δ : B → ℕ → ℝ)
    (hD : ∀ᶠ n in atTop, 0 ≤ D n)
    (hg : ∀ᶠ n in atTop, (g n).RootBounded (D n) (C n))
    (hm : ∀ i, ∀ᶠ n in atTop, Nonempty ((g n).RootMatch (g (n + 1)) (b n i) (b (n + 1) i)
      (D n) (D (n + 1)) (r i n) (δ i n)))
    (hs : ∀ i, Summable fun n ↦ δ i n + Real.exp (-r i n) * (C n + C (n + 1))) (z : E) :
    ∃ w, Tendsto (fun n ↦ (∑ i, (g n).density (b n i)) - z) atTop (𝓝 w) := by
  choose a ha using fun i ↦
    exists_tendsto_density_of_rootMatch g (fun n ↦ b n i) hD hg (hm i) (hs i)
  exact ⟨_, (tendsto_finsetSum _ fun i _ ↦ ha i).sub_const z⟩

end ClusterGas

end CoreLean.WilsonLoop
