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

* `ClusterGas.exists_tendsto_density_of_rootMatch`: the density at a root converges.
* `ClusterGas.exists_tendsto_sum_density_sub_of_rootMatch`: the sum of the densities over a fixed
  finite set of roots, minus a constant (the line and corner terms of `eq:flat-part`), converges.

## Implementation notes

* All hypotheses on the gases are for large `n` only, so nothing is asked of the finitely many
  covers in which the square does not yet have enough clearance.
* The matches and the summability are assumed here (expected from `lem:locality` and
  `prop:torus-consistency`(i)). A bound of the densities uniform in the cover does not give the
  limit, and a positive lower bound for `e^{-r n} (C n + C (n + 1))` contradicts the summability:
  clusters with a long arc which persist on all covers have to be matched, or compared separately.
* The limit is not identified with the density of a limit gas. Where the clusters have common keys,
  `TorusGasSequence.Controlled.tendsto_sum_density_sub` does this.
* At a step with an `𝐑`-operation the second statement applies separately to the ordinary clusters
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

/-- **The density at a root converges along consecutive matches** ([WL] `eq:allocation` along the
covers of `prop:torus-consistency`(ii)): let the gases `g n` have root bounds `C n` with nonnegative
costs, and let the clusters of `g n` at `b n` match those of `g (n + 1)` at `b (n + 1)` up to
clusters of cost at least `r n`, with an error `δ n` of the weights, all for large `n`. If
`δ n + e^{-r n} (C n + C (n + 1))`, the bound of `eq:density-comparison`, is summable, then the
densities at `b n` converge. The matches and the summability are assumed here (expected from
`lem:locality` and `prop:torus-consistency`(i)). -/
theorem exists_tendsto_density_of_rootMatch
    {K ι : ℕ → Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ∀ n, ClusterGas (K n) (ι n) E) (b : ∀ n, ι n)
    {D : ∀ n, K n → ℝ} {C r δ : ℕ → ℝ}
    (hD : ∀ᶠ n in atTop, 0 ≤ D n)
    (hg : ∀ᶠ n in atTop, (g n).RootBounded (D n) (C n))
    (hm : ∀ᶠ n in atTop, Nonempty ((g n).RootMatch (g (n + 1)) (b n) (b (n + 1))
      (D n) (D (n + 1)) (r n) (δ n)))
    (hs : Summable fun n ↦ δ n + Real.exp (-r n) * (C n + C (n + 1))) :
    ∃ z, Tendsto (fun n ↦ (g n).density (b n)) atTop (𝓝 z) := by
  have hdist : ∀ᶠ n in atTop, ‖dist ((g n).density (b n)) ((g (n + 1)).density (b (n + 1)))‖ ≤
      δ n + Real.exp (-r n) * (C n + C (n + 1)) := by
    have hshift := tendsto_add_atTop_nat 1
    filter_upwards [hD, hshift.eventually hD, hg, hshift.eventually hg, hm]
      with n hDn hDn' hgn hgn' ⟨h⟩
    rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
    exact h.norm_density_sub_le hDn hDn' hgn hgn'
  exact cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist <|
    hs.of_norm_bounded_eventually_nat hdist

/-- **The allocated logarithm of a fixed square converges along consecutive matches** ([WL]
`eq:allocation`, `prop:torus-consistency`(ii)): for a fixed finite set `B` of traversals, read as
the roots `b n i` of the gas `g n`, the sum of the densities minus a constant `z` (the line and
corner terms of `eq:flat-part`, which do not depend on the cover) converges. The cost `r i` and the
error `δ i` of the matches may depend on the traversal. The matches and the summability are assumed
here (expected from `lem:locality` and `prop:torus-consistency`(i)). -/
theorem exists_tendsto_sum_density_sub_of_rootMatch
    {K ι : ℕ → Type*} {B : Type*} [Fintype B]
    (g : ∀ n, ClusterGas (K n) (ι n) ℂ) (b : ∀ n, B → ι n)
    {D : ∀ n, K n → ℝ} {C : ℕ → ℝ} (r δ : B → ℕ → ℝ)
    (hD : ∀ᶠ n in atTop, 0 ≤ D n)
    (hg : ∀ᶠ n in atTop, (g n).RootBounded (D n) (C n))
    (hm : ∀ i, ∀ᶠ n in atTop, Nonempty ((g n).RootMatch (g (n + 1)) (b n i) (b (n + 1) i)
      (D n) (D (n + 1)) (r i n) (δ i n)))
    (hs : ∀ i, Summable fun n ↦ δ i n + Real.exp (-r i n) * (C n + C (n + 1))) (z : ℂ) :
    ∃ w, Tendsto (fun n ↦ (∑ i, (g n).density (b n i)) - z) atTop (𝓝 w) := by
  choose a ha using fun i ↦
    exists_tendsto_density_of_rootMatch g (fun n ↦ b n i) hD hg (hm i) (hs i)
  exact ⟨_, (tendsto_finsetSum _ fun i _ ↦ ha i).sub_const z⟩

end ClusterGas

end CoreLean.WilsonLoop
