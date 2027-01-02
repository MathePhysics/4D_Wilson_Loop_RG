module

public import CoreLean.WilsonLoop.Cluster.ActivityDifference
public import CoreLean.WilsonLoop.Cluster.ClusterGas

/-!
# The root bound for clusters with a marked polymer — keeping one small factor

Let `M` be a set of marked polymers of a hard-core gas. In the proof of [WL] `prop:r-flat-part`
these are the groups made by the `𝐑`-operation, and their activities are small by a factor `h_j`.
The clusters which contain a marked polymer keep this factor even when they are rooted at
an ordinary polymer (`eq:operation-root`). To see this we multiply the activities of the marked
polymers by `t = ε / h_j`, assume the condition of Kotecký and Preiss for a majorant `w` of
the activities so changed, and remove the multiplier once.

## Main statements

* `HardCoreGas.norm_indicator_clusterWeight_le`: the weight of a cluster with a marked polymer is at
  most `t⁻¹` times its weight for the activities `w`, in norm.
* `HardCoreGas.rootBounded_indicator_of_norm_le_mul`: a family of weights which is dominated on a
  set of clusters by a multiple of the weights of a positive gas satisfies the root bound.
* `HardCoreGas.rootBounded_marked_of_KP`: the root bound `t⁻¹ C` for the clusters with a
  marked polymer, where `C` bounds the rooted sums of the majorant.

## Implementation notes

The multiplier is used at a single occurrence of a marked polymer. Further marked occurrences
are bounded by `w` alone, so a cluster gains `t⁻¹` and not a power of it.
`HardCoreGas.clusterWeight_withActivity_mul` scales every occurrence and does not apply here.

## References

* [WL] `prop:r-flat-part`, `eq:operation-root`, `lem:root-bound`, `eq:kp-condition`.
-/

public section

namespace CoreLean.WilsonLoop

namespace HardCoreGas

variable {Q ι : Type*}

/-- **One factor is gained from a marked polymer** ([WL] `eq:operation-root`, "removing the
multiplier once"). Let `w` bound the activities of the polymers of `Γ`, and `t` times the
activities of the marked ones. Then the weight of `Γ`, set to zero if `Γ` has no
marked polymer, is at most `t⁻¹` times the weight for the activities `w`, in norm. -/
theorem norm_indicator_clusterWeight_le (G : HardCoreGas Q) (M : Set Q) {t : ℝ} (ht : 0 < t)
    {w : Q → ℝ} {Γ : Multiset Q} (hc : ∀ q ∈ Γ, ‖G.activity q‖ ≤ w q)
    (hm : ∀ q ∈ Γ, q ∈ M → t * ‖G.activity q‖ ≤ w q) :
    ‖{Γ : Multiset Q | ∃ q ∈ Γ, q ∈ M}.indicator G.clusterWeight Γ‖ ≤
      t⁻¹ * ‖(G.withActivity fun q ↦ (w q : ℂ)).clusterWeight Γ‖ := by
  by_cases hΓ : ∃ q ∈ Γ, q ∈ M
  · obtain ⟨q, hq, hqM⟩ := hΓ
    rw [Set.indicator_of_mem (show Γ ∈ {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ M} from ⟨q, hq, hqM⟩),
      le_inv_mul_iff₀ ht, clusterWeight, norm_mul, mul_left_comm,
      G.norm_clusterWeight_withActivity_of_nonneg Γ fun q hq ↦ (norm_nonneg _).trans (hc q hq)]
    exact mul_le_mul_of_nonneg_left (Multiset.mul_norm_prod_map_le ht.le hc hq (hm q hq hqM))
      (norm_nonneg _)
  · rw [Set.indicator_of_notMem (by exact hΓ), norm_zero]
    positivity

/-- **The root bound from a positive majorant gas** ([WL] `lem:root-bound`, `eq:kp-condition`). Let
`‖Φ(Γ)‖` be at most `δ` times the weight of `Γ` for the activities `w ≥ 0`, in norm, for the
clusters `Γ` of a set `S`. Assume the condition of Kotecký and Preiss for `w e^d` and `a`, and the
bound `C` for the sums of `w e^{a + d}` over the polymers at a position. Then the weights `Φ` on
`S`, set to zero elsewhere, satisfy the root bound `δ C` with the exponential weight `e^{d(Γ)}`. -/
theorem rootBounded_indicator_of_norm_le_mul [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    (G : HardCoreGas Q) (J : Q → Finset ι) (S : Set (Multiset Q)) {Φ : Multiset Q → E}
    {δ C : ℝ} (hδ : 0 ≤ δ) {w a d : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hΦ : ∀ Γ ∈ S, ‖Φ Γ‖ ≤ δ * ‖(G.withActivity fun q ↦ (w q : ℂ)).clusterWeight Γ‖)
    (hKP : G.KP (fun q ↦ w q * Real.exp (d q)) a)
    (hs : ∀ b, Summable fun q : {q | b ∈ J q} ↦ w q * Real.exp (a q + d q))
    (hb : ∀ b, ∑' q : {q | b ∈ J q}, w q * Real.exp (a q + d q) ≤ C) :
    (ClusterGas.mk (G.toClusterGas J).positions (S.indicator Φ)).RootBounded
      (fun Γ ↦ (Γ.map d).sum) (δ * C) := by
  intro b
  let W := G.withActivity fun q ↦ (w q : ℂ)
  have hW : ∀ q, ‖W.activity q‖ ≤ w q := fun q ↦ by
    rw [withActivity_activity, Complex.norm_real, Real.norm_of_nonneg (hw q)]
  have hWKP : W.KP (fun q ↦ w q * Real.exp (d q)) a := (G.kp_withActivity _).2 hKP
  have hle : ∀ Γ, ‖S.indicator Φ Γ‖ ≤ δ * ‖W.clusterWeight Γ‖ := fun Γ ↦ by
    by_cases hΓ : Γ ∈ S
    · rw [Set.indicator_of_mem hΓ]
      exact hΦ Γ hΓ
    · rw [Set.indicator_of_notMem hΓ, norm_zero]
      positivity
  obtain ⟨hsum, htsum⟩ := ClusterGas.summable_and_tsum_rootNorm_mul_le_of_norm_le_mul
    (G.toClusterGas J).positions (fun Γ ↦ Real.exp (Γ.map d).sum) (fun _ ↦ (Real.exp_pos _).le)
    (fun Γ _ ↦ hle Γ) (W.summable_rootNorm_mul_exp_toClusterGas hW hWKP (hs b))
  refine ⟨hsum, htsum.trans (mul_le_mul_of_nonneg_left ?_ hδ)⟩
  exact (W.tsum_rootNorm_mul_exp_toClusterGas_le hW hWKP (hs b)).trans (hb b)

/-- **The root bound for the clusters with a marked polymer** ([WL] `eq:operation-root`, in the
proof of `prop:r-flat-part`). For `t > 0`, let `w` bound the activities and also `t` times the
activities of the polymers in `M`. Assume the condition of Kotecký and Preiss for `w e^d` and `a`
(`eq:kp-condition`) and the bound `C` for the sums `Σ_{𝒢 : b ∈ J_𝒢} w(𝒢) e^{a(𝒢) + d(𝒢)}`. Then at
every position `b`

`Σ_{Γ : b ∈ J_Γ, Γ ∩ M ≠ ∅} |Φ(Γ)| e^{d(Γ)} ≤ t⁻¹ C`.

The position `b` may belong to unmarked polymers of `Γ` only.

In [WL] `M` is the set of groups made by the operation, `t = ε / h_j`, `d = νσ/2` and `a = νσ/32`.
The rooted sum bounds and the Kotecký–Preiss condition are assumed here. The sum bounds are
expected from Supplement `eq:operation-production` for the marked groups and the production bound
`C ρ_j` for the ordinary groups. For `eq:kp-condition`, [WL] also counts at most `81 u_⋆ σ` contact
cubes and chooses `81 u_⋆ C (ρ_j + ε) ≤ ν/32`. -/
theorem rootBounded_marked_of_KP [DecidableEq ι] (G : HardCoreGas Q) (J : Q → Finset ι) (M : Set Q)
    {t C : ℝ} (ht : 0 < t) {w a d : Q → ℝ}
    (hc : ∀ q, ‖G.activity q‖ ≤ w q)
    (hm : ∀ q ∈ M, t * ‖G.activity q‖ ≤ w q)
    (hKP : G.KP (fun q ↦ w q * Real.exp (d q)) a)
    (hs : ∀ b, Summable fun q : {q | b ∈ J q} ↦ w q * Real.exp (a q + d q))
    (hb : ∀ b, ∑' q : {q | b ∈ J q}, w q * Real.exp (a q + d q) ≤ C) :
    (ClusterGas.mk (G.toClusterGas J).positions
      ({Γ : Multiset Q | ∃ q ∈ Γ, q ∈ M}.indicator G.clusterWeight)).RootBounded
        (fun Γ ↦ (Γ.map d).sum) (t⁻¹ * C) := by
  refine G.rootBounded_indicator_of_norm_le_mul J _ (inv_nonneg.2 ht.le)
    (fun q ↦ (norm_nonneg _).trans (hc q)) (fun Γ hΓ ↦ ?_) hKP hs hb
  rw [← Set.indicator_of_mem hΓ G.clusterWeight]
  exact G.norm_indicator_clusterWeight_le M ht (fun q _ ↦ hc q) fun q _ ↦ hm q

end HardCoreGas

end CoreLean.WilsonLoop
