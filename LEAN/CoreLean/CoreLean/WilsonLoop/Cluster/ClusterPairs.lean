module

public import CoreLean.WilsonLoop.Cluster.ActivityDifference
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm

/-!
# Pairs of cluster weights under a local relabelling — pair norm, Ursell function

An embedding of one torus in another sends a cluster `Γ` to a multiset of polymers of a second
gas. The pair of weights is then bounded in the norm `N` of [WL] `eq:pair-norm`, which also
controls `R` times the difference of the two values. The activities of corresponding polymers
need not agree.

## Main statements

* `HardCoreGas.pairNorm_clusterWeight_map_le_mul_prod`: the pair of weights is at most
  `|φ^U(Γ)| ∏_{q ∈ Γ} w q` for any bounds `w` on the pairs of activities.
* `HardCoreGas.pairNorm_clusterWeight_map_le`: the right side is the norm of the cluster weight
  with the activities `w`, to which the condition of Kotecký and Preiss can be applied.

## Implementation notes

The map `f` is defined on all polymers, but is used only on those which occur in `Γ`. There it
must be injective and preserve the incompatibility relation in both directions. For the two
tori this is expected from [WL] `lem:locality`(i); it is assumed here.

The Ursell function is the same on both sides, including for multisets with repeated polymers
(`HardCoreGas.ursell_map`), so only the product of the activities is compared
(`Multiset.pairNorm_prod_map_le`).

## References

* [WL] `eq:pair-norm`, `lem:locality`(i), `lem:pair-norm`(ii), `prop:torus-consistency`(iii),
  `eq:root-bound-pair`.
-/

public section

open scoped NNReal

namespace CoreLean.WilsonLoop.HardCoreGas

variable {Q Q' : Type*}

/-- **The pair of weights of a cluster and of its image** ([WL] `prop:torus-consistency`(iii),
before `eq:root-bound-pair`): `N(Φ(Γ), Φ'(f(Γ))) ≤ |φ^U(Γ)| ∏_{q ∈ Γ} w q` if
`N(c_q, c'_{f q}) ≤ w q` on `Γ`. The product counts polymers with multiplicity. The source takes
for `w` the norms of the pairs of activities. That `f` is injective on `Γ` and preserves the
incompatibility there is assumed here (expected from [WL] `lem:locality`(i)). -/
theorem pairNorm_clusterWeight_map_le_mul_prod (G : HardCoreGas Q) (G' : HardCoreGas Q')
    (f : Q → Q') (Γ : Multiset Q) (hf : Set.InjOn f {q | q ∈ Γ})
    (hi : ∀ q ∈ Γ, ∀ r ∈ Γ, G'.Incompatible (f q) (f r) ↔ G.Incompatible q r)
    (R : ℝ≥0) {w : Q → ℝ}
    (hw : ∀ q ∈ Γ, pairNorm ℂ R (G.activity q, G'.activity (f q)) ≤ w q) :
    pairNorm ℂ R (G.clusterWeight Γ, G'.clusterWeight (Γ.map f)) ≤
      ‖(G.ursell Γ : ℂ)‖ * (Γ.map w).prod := by
  rw [clusterWeight, clusterWeight, G.ursell_map G' f hf hi, Multiset.map_map, ← smul_eq_mul,
    ← smul_eq_mul, ← Prod.smul_mk, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Γ.pairNorm_prod_map_le ℂ R hw) (norm_nonneg _)

/-- **The positive gas for pairs of cluster weights** ([WL] `prop:torus-consistency`(iii),
`eq:root-bound-pair`): the pair of weights of `Γ` and `f(Γ)` is at most the norm of the weight of
`Γ` in the gas with the activities `w`, where `w q` bounds the pair of activities of `q` and `f q`.
The hypotheses are needed only on the polymers of `Γ`. -/
theorem pairNorm_clusterWeight_map_le (G : HardCoreGas Q) (G' : HardCoreGas Q') (f : Q → Q')
    (Γ : Multiset Q) (hf : Set.InjOn f {q | q ∈ Γ})
    (hi : ∀ q ∈ Γ, ∀ r ∈ Γ, G'.Incompatible (f q) (f r) ↔ G.Incompatible q r)
    (R : ℝ≥0) {w : Q → ℝ}
    (hw : ∀ q ∈ Γ, pairNorm ℂ R (G.activity q, G'.activity (f q)) ≤ w q) :
    pairNorm ℂ R (G.clusterWeight Γ, G'.clusterWeight (Γ.map f)) ≤
      ‖(G.withActivity fun q ↦ (w q : ℂ)).clusterWeight Γ‖ := by
  rw [G.norm_clusterWeight_withActivity_of_nonneg Γ fun q hq ↦ (apply_nonneg _ _).trans (hw q hq)]
  exact G.pairNorm_clusterWeight_map_le_mul_prod G' f Γ hf hi R hw

end CoreLean.WilsonLoop.HardCoreGas
