module

public import CoreLean.WilsonLoop.Proof.RootComparison
public import CoreLean.WilsonLoop.Proof.TorusGasTail

/-!
# Control of successive covers from pairs of weights — [WL] `prop:torus-consistency`(ii)

On successive covers `T_m`, with periods `L^m T`, the weights of a cluster on `T_m` and `T_{m+1}`
are compared as a pair if the cluster embeds in `T_m`, and bounded by the tail of the root bound
otherwise. Here the three contributions are added at every `m`, which controls the sequence of
reference gases. To compare two such sequences, we may choose any cover indices `u m` and `v m`
that tend to infinity. Neither index sequence needs to be increasing.

## Main statements

* `TorusGasSequence.controlled_of_pair_bounds`: a uniform root bound, the bounds on the pairs and
  the costs of the clusters which are not compared give `TorusGasSequence.Controlled`.
* `TorusGasSequence.TorusConsistent.limitWeight_eq_of_common_covers` compares two clusters with
  nonempty sets of positions in two consistent sequences. If their weights on covers `u m` and
  `v m` approach each other as both indices tend to infinity, their limit weights agree.

## Implementation notes

* With the error `3 C e^{-x L^m}` of the first statement,
  `TorusGasSequence.TorusConsistent.tsum_rootNorm_sub_le_of_cover_bound` with `A = 3 C` bounds the
  rooted distance to the limit from the cover `m` by `6 C e^{-x L^m}`. This concerns the clusters
  of the index type `K` only. A cluster without a partner may be a key with lift `0` on the other
  covers. Then `hcost` applies to it outside `A m b` whenever either weight is nonzero.
* The bounds are uniform in `b`. For positions in `ℤ` the lift must therefore place every short
  cluster, wherever it lies, in the square on `T_m`, for instance after a translation by a
  multiple of `Π_{k+1}` (`lem:locality`(ii)). Only clusters long compared with the square may
  lift to `0`.
  For example, put a cluster of fixed weight `z ≠ 0` at each `n ≥ 0`. If the growing square on
  cover `m` lifts just those with `n ≤ 2^m` and sends the rest to `0`, the weight at `2^m + 1`
  jumps by `z` at the next cover. This is never `TorusConsistent`, since `ε m ≥ ‖z‖` for every `m`.
* The rooted sums do not see a cluster without positions, hence the hypotheses that the positions
  are nonempty in the second statement.

## References

* [WL] `prop:torus-consistency` and its proof, `eq:torus-comparison`, `eq:torus-limit`,
  `lem:locality`.
-/

public section

open Filter
open scoped NNReal Topology

namespace CoreLean.WilsonLoop

/-- **Control of successive covers from pairs and tails** ([WL] `prop:torus-consistency`(i) on the
covers of (ii), `eq:torus-comparison`). Let the weights have the root bound `C` with the cost `D`
on every cover. On the covers `m` and `m + 1`, let the pairs of weights of the clusters of `A m b`
satisfy `Σ N ≤ C`, where `N` is `eq:pair-norm` with the factor `e^{s m}` and `s m ≥ x L^m`, and let
each other cluster at `b` have cost at least `x L^m` if its weight is nonzero on one of the two
covers. Then the sequence is controlled, with the errors `3 C e^{-x L^m}`: one `C` from the pairs
and one from the tail on each cover.

The root bound, the bounds on the pairs, the costs and the growth of the exponents are assumed
here (expected from `eq:root-bound`, `eq:root-bound-pair`, `eq:network-diameter` and
`eq:torus-margin`), as is `1 ≤ x` (expected from `eq:torus-margin-bound` for small coupling). -/
theorem TorusGasSequence.controlled_of_pair_bounds {K ι : Type*}
    (S : TorusGasSequence K ι) (A : ℕ → ι → Set K) (s : ℕ → ℝ)
    {D : K → ℝ} {C x L : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hg : S.RootBounded D C) (hx : 1 ≤ x) (hL : 2 ≤ L)
    (hs : ∀ m, x * L ^ m ≤ s m)
    (hcost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
      S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → x * L ^ m ≤ D Γ)
    (hp : ∀ m b, ∃ z ≤ C, HasSum (fun Γ : {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ} ↦
      pairNorm ℂ (NNReal.mk (Real.exp (s m)) (Real.exp_pos _).le)
        (S.torusWeight m Γ, S.torusWeight (m + 1) Γ)) z) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C := by
  refine S.controlled_of_cover_bound hg hD hx hL fun m b ↦ ?_
  have hsum := ClusterGas.tsum_rootNorm_sub_le_of_pair (𝕜 := ℂ) S.positions (S.torusWeight m)
    (S.torusWeight (m + 1)) b (A m b) hD hD (hg m) (hg (m + 1))
    (fun Γ hA hb h ↦ hcost m b Γ hA hb (.inl h))
    (fun Γ hA hb h ↦ hcost m b Γ hA hb (.inr h)) (hp m b)
  have hpair : Real.exp (-s m) * C ≤ Real.exp (-(x * L ^ m)) * C := by
    gcongr
    exact hs m
  linarith

/-- **The limit weight does not depend on the covers** ([WL] `prop:torus-consistency`(ii)). Let two
sequences of reference gases be consistent, and let `Γ` and `Γ'` be clusters of them with a
position. If the difference of their weights on the covers `u m` and `v m` tends to zero, where `u`
and `v` tend to infinity, then their limit weights agree. This applies if the weights are equal on
common covers `T_{u m} = T'_{v m}` for large `m`. Equal covers are unnecessary. Comparing both
weights with the same weight on a common torus also gives `he` by the triangle inequality if both
comparison errors tend to zero.

The convergence in `he` is assumed here (expected from `prop:torus-consistency`(i) and
`lem:locality`(i)). -/
theorem TorusGasSequence.TorusConsistent.limitWeight_eq_of_common_covers
    {K K' ι ι' : Type*} {S : TorusGasSequence K ι} {T : TorusGasSequence K' ι'}
    {ε δ : ℕ → ℝ} (h : S.TorusConsistent ε) (h' : T.TorusConsistent δ)
    {Γ : K} {Γ' : K'} (hΓ : (S.positions Γ).Nonempty) (hΓ' : (T.positions Γ').Nonempty)
    {u v : ℕ → ℕ} (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (he : Tendsto (fun m ↦ S.torusWeight (u m) Γ - T.torusWeight (v m) Γ') atTop (𝓝 0)) :
    S.limitWeight Γ = T.limitWeight Γ' :=
  sub_eq_zero.1 <| tendsto_nhds_unique
    (((h.tendsto_torusWeight hΓ).comp hu).sub ((h'.tendsto_torusWeight hΓ').comp hv)) he

end CoreLean.WilsonLoop
