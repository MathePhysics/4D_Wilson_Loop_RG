module

public import CoreLean.WilsonLoop.Cluster.LimitGas
public import CoreLean.WilsonLoop.Cluster.RootMatch
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
import CoreLean.WilsonLoop.Cluster.ContactInteraction

/-!
# Rooted comparison of two weights — clusters which embed and clusters which do not

The proof of [WL] `prop:torus-consistency`(i) splits the clusters at a traversal `b`. Those which
embed in the smaller torus have a partner on the larger one, and the two weights are estimated
together in the norm `N` of `eq:pair-norm`, whose factor in front of the difference gives the decay.
The others are long on either torus, and their weights are bounded separately by the tail under a
root bound. This file contains both parts for arbitrary weights `x`, `y` on one set of clusters,
with a set `A` of clusters to be compared.

## Main statements

* `ClusterGas.tsum_rootNorm_sub_le_of_pair`: the two parts added, the generic form of
  `eq:torus-comparison`. It bounds the sum of the norms of the differences, cluster by cluster.
  `ClusterGas.RootMatch.norm_density_sub_le` bounds the difference of two densities instead.
* `ClusterGas.exists_hasSum_pairNorm_mul_exp_of_rootBounded`: the bound for the compared clusters,
  from the root bound of a third gas which dominates the pairs of weights, the generic form of
  `eq:root-bound-pair`. `ClusterGas.exists_hasSum_pairNorm_of_rootBounded` is the same bound
  without the exponential factor.

## Implementation notes

The clusters outside `A` need a large cost only on the side where their weight is nonzero. A cluster
for which both weights vanish may be left out of `A` at no cost. If only one of them vanishes, the
cluster must be in `A` or be costly on the other side.

## References

* [WL] `prop:torus-consistency` and its proof, `eq:torus-comparison`, `eq:root-bound-pair`,
  `eq:root-bound`, `eq:cluster-tail`, `eq:pair-norm`.
-/

public section

open scoped NNReal

namespace CoreLean.WilsonLoop.ClusterGas

variable {𝕜 E K ι : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Two weights at a root, compared through pairs and tails** (the generic form of [WL]
`eq:torus-comparison`). Let `x`, `y` be weights of clusters with positions `J`, with root bounds
`C`, `C'` for nonnegative costs `D`, `D'`. If the clusters of `A` at `b` satisfy
`Σ N(x Γ, y Γ) ≤ B`, with the factor `e^s` in `eq:pair-norm`, and the clusters at `b` outside `A`
have cost at least `r` on each side where their weight is nonzero, then
`Σ_{Γ : b ∈ J_Γ} ‖x Γ - y Γ‖ ≤ e^{-s} B + e^{-r} (C + C')`.

The bound on the pairs and the costs outside `A` are assumed here (expected from
`eq:root-bound-pair` and from the diameters of the clusters which do not embed). -/
theorem tsum_rootNorm_sub_le_of_pair (J : K → Finset ι) (x y : K → E) (b : ι) (A : Set K)
    {D D' : K → ℝ} {C C' B r s : ℝ} (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (hx : (ClusterGas.mk J x).RootBounded D C) (hy : (ClusterGas.mk J y).RootBounded D' C')
    (hl : ∀ Γ ∉ A, b ∈ J Γ → x Γ ≠ 0 → r ≤ D Γ)
    (hr : ∀ Γ ∉ A, b ∈ J Γ → y Γ ≠ 0 → r ≤ D' Γ)
    (hp : ∃ z ≤ B, HasSum (fun Γ : {Γ | Γ ∈ A ∧ b ∈ J Γ} ↦
      pairNorm 𝕜 (.mk (Real.exp s) (Real.exp_pos s).le) (x Γ, y Γ)) z) :
    ∑' Γ, (ClusterGas.mk J (x - y)).rootNorm b Γ ≤
      Real.exp (-s) * B + Real.exp (-r) * (C + C') := by
  obtain ⟨z, hz, hsum⟩ := hp
  have hxs := hx.summable_rootNorm hD b
  have hys := hy.summable_rootNorm hD' b
  have hs := summable_rootNorm_sub hxs hys
  rw [← hs.tsum_subtype_add_tsum_subtype_compl {Γ | Γ ∈ A ∧ b ∈ J Γ}]
  refine add_le_add ?_ ?_
  · -- The compared clusters: the difference is at most `e^{-s}` times the norm of the pair.
    have hle (Γ : {Γ | Γ ∈ A ∧ b ∈ J Γ}) : (ClusterGas.mk J (x - y)).rootNorm b Γ ≤
        Real.exp (-s) * pairNorm 𝕜 (.mk (Real.exp s) (Real.exp_pos s).le) (x Γ, y Γ) := by
      rw [rootNorm_of_mem (ClusterGas.mk J _) Γ.2.2, Real.exp_neg,
        le_inv_mul_iff₀ (Real.exp_pos s)]
      exact mul_norm_sub_le_pairNorm 𝕜 (.mk (Real.exp s) (Real.exp_pos s).le) (x Γ) (y Γ)
    calc _ ≤ Real.exp (-s) * z := (hs.subtype _).tsum_le_of_sum_le fun t ↦
          (Finset.sum_le_sum fun Γ _ ↦ hle Γ).trans <| sum_le_hasSum t (fun Γ _ ↦
            mul_nonneg (Real.exp_pos _).le (apply_nonneg _ _)) (hsum.mul_left _)
      _ ≤ Real.exp (-s) * B := by gcongr
  · -- The other clusters at `b` are outside `A`: the tails of the two weights.
    have hxt := hx.tsum_compl_rootNorm_le (b := b) (A := {Γ | Γ ∈ A ∧ b ∈ J Γ}) (R := r)
      fun Γ hΓ hb ↦ hl Γ (fun hA ↦ hΓ ⟨hA, hb⟩) hb
    have hyt := hy.tsum_compl_rootNorm_le (b := b) (A := {Γ | Γ ∈ A ∧ b ∈ J Γ}) (R := r)
      fun Γ hΓ hb ↦ hr Γ (fun hA ↦ hΓ ⟨hA, hb⟩) hb
    have hc {f : K → ℝ} (hf : Summable f) :
        Summable fun Γ : ↥{Γ | Γ ∈ A ∧ b ∈ J Γ}ᶜ ↦ f Γ := hf.subtype _
    have hle (Γ : K) : (ClusterGas.mk J (x - y)).rootNorm b Γ ≤
        (ClusterGas.mk J x).rootNorm b Γ + (ClusterGas.mk J y).rootNorm b Γ :=
      rootNorm_mk_le_add J (fun Γ ↦ norm_sub_le (x Γ) (y Γ)) b Γ
    refine (Summable.tsum_le_tsum (fun Γ : ↥{Γ | Γ ∈ A ∧ b ∈ J Γ}ᶜ ↦ hle Γ) (hc hs)
      ((hc hxs).add (hc hys))).trans ?_
    rw [(hc hxs).tsum_add (hc hys), mul_add]
    exact add_le_add hxt hyt

section Transfer

variable {K' ι' F : Type*} [NormedAddCommGroup F] (J : K → Finset ι) (x y : K → E) (b : ι)
  (A : Set K) {R : ℝ≥0} {g : ClusterGas K' ι' F} {D : K' → ℝ} {B : ℝ}

/-- **The root bound for pairs of weights** (the generic form of [WL] `eq:root-bound-pair`). Let `g`
be a gas with a root bound `B` for the cost `D`. If `f` is injective on the clusters of `A` at `b`,
takes them to clusters of `g` at `b'`, and the norm `N` of the pair of weights of `Γ` is at most the
norm of the weight of `f Γ`, then `Σ N(x Γ, y Γ) e^{D(f Γ)} ≤ B` over the clusters of `A` at `b`,
the series converging.

The domination by `g` is assumed here (expected from `lem:pair-norm` and the bounds on the
activities). -/
theorem exists_hasSum_pairNorm_mul_exp_of_rootBounded (hg : g.RootBounded D B) (b' : ι')
    (f : K → K') (hi : Set.InjOn f {Γ | Γ ∈ A ∧ b ∈ J Γ})
    (hp : ∀ Γ ∈ A, b ∈ J Γ → b' ∈ g.positions (f Γ))
    (hw : ∀ Γ ∈ A, b ∈ J Γ → pairNorm 𝕜 R (x Γ, y Γ) ≤ ‖g.weight (f Γ)‖) :
    ∃ z ≤ B, HasSum (fun Γ : {Γ | Γ ∈ A ∧ b ∈ J Γ} ↦
      pairNorm 𝕜 R (x Γ, y Γ) * Real.exp (D (f Γ))) z := by
  have hle (Γ : {Γ | Γ ∈ A ∧ b ∈ J Γ}) : pairNorm 𝕜 R (x Γ, y Γ) * Real.exp (D (f Γ)) ≤
      g.rootNorm b' (f Γ) * Real.exp (D (f Γ)) := by
    rw [g.rootNorm_of_mem (hp Γ Γ.2.1 Γ.2.2)]
    exact mul_le_mul_of_nonneg_right (hw Γ Γ.2.1 Γ.2.2) (Real.exp_pos _).le
  obtain ⟨hs, hsB⟩ := summable_and_tsum_le_of_le_comp
    (F := fun Γ' ↦ g.rootNorm b' Γ' * Real.exp (D Γ')) (fun Γ : {Γ | Γ ∈ A ∧ b ∈ J Γ} ↦ f Γ)
    (fun _ ↦ mul_nonneg (apply_nonneg _ _) (Real.exp_pos _).le)
    (fun Γ' ↦ mul_nonneg (g.rootNorm_nonneg b' Γ') (Real.exp_pos _).le) hle
    hi.injective.injOn (hg.summable b')
  exact ⟨_, hsB.trans (hg.tsum_le b'), hs.hasSum⟩

/-- The bound `exists_hasSum_pairNorm_mul_exp_of_rootBounded` without the exponential factor, for a
nonnegative cost: `Σ N(x Γ, y Γ) ≤ B` over the clusters of `A` at `b`. This is the bound which
`tsum_rootNorm_sub_le_of_pair` uses ([WL] `eq:root-bound-pair`, `eq:torus-comparison`). -/
theorem exists_hasSum_pairNorm_of_rootBounded (hg : g.RootBounded D B) (hD : 0 ≤ D) (b' : ι')
    (f : K → K') (hi : Set.InjOn f {Γ | Γ ∈ A ∧ b ∈ J Γ})
    (hp : ∀ Γ ∈ A, b ∈ J Γ → b' ∈ g.positions (f Γ))
    (hw : ∀ Γ ∈ A, b ∈ J Γ → pairNorm 𝕜 R (x Γ, y Γ) ≤ ‖g.weight (f Γ)‖) :
    ∃ z ≤ B, HasSum (fun Γ : {Γ | Γ ∈ A ∧ b ∈ J Γ} ↦ pairNorm 𝕜 R (x Γ, y Γ)) z := by
  simpa only [Pi.zero_apply, Real.exp_zero, mul_one] using
    exists_hasSum_pairNorm_mul_exp_of_rootBounded J x y b A (hg.mono hD le_rfl) b' f hi hp hw

end Transfer

end CoreLean.WilsonLoop.ClusterGas
