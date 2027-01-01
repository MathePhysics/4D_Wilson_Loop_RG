module

public import CoreLean.WilsonLoop.Cluster.ClusterPairs
public import CoreLean.WilsonLoop.Cluster.MarkedRootBound

/-!
# The root bound for pairs of cluster weights — two tori, marked polymers

The clusters of one gas which embed in a second gas give pairs of weights. We sum the norm `N` of
these pairs ([WL] `eq:pair-norm`) over the clusters at a position, with an exponential weight. A
single positive gas, whose activities `w` bound the pairs of activities, is a majorant for all of
them. The clusters which contain a marked polymer, such as a group made by the `𝐑`-operation, keep
one small factor.

## Main statements

* `HardCoreGas.pairNorm_clusterWeight_map_le_inv_mul`: the pair of weights of a cluster with a
  marked polymer is at most `t⁻¹` times the weight for the activities `w`.
* `HardCoreGas.rootBounded_indicator_of_norm_le_mul`: a family of weights which is dominated on a
  set of clusters by a multiple of the weights of a positive gas satisfies the root bound.
* `HardCoreGas.rootBounded_pair_of_KP`: the two root bounds for the pairs, for all the clusters
  which embed and for those which also contain a marked polymer.

## Implementation notes

The map of the polymers may depend on the cluster, since a cluster is lifted as a whole and no map
of all the polymers is needed. The lift is used only on the set `A` of the clusters which embed.
The sums run over the clusters of the first gas. Nothing is said about the clusters of the second
gas which are not lifts.

## References

* [WL] `eq:pair-norm`, `eq:kp-condition`, `prop:torus-consistency`(iii), `eq:root-bound-pair`,
  `prop:r-flat-part`, `eq:operation-root`.
* Supplement `eq:operation-production`.
-/

public section

open scoped NNReal

namespace CoreLean.WilsonLoop.HardCoreGas

variable {Q Q' ι : Type*}

/-- **One factor is gained from a marked polymer, for pairs** ([WL] `eq:operation-root` in the
norm of `eq:pair-norm`). Let `w` bound the pairs of activities of the polymers of `Γ`, and `t` times
the pairs of the marked ones. If `Γ` has a marked polymer, then the pair of weights of `Γ` and
`f(Γ)` is at most `t⁻¹` times the weight of `Γ` for the activities `w`, in norm. That `f` is
injective on `Γ` and preserves the incompatibility there is assumed here (expected from [WL]
`lem:locality`(i)). -/
theorem pairNorm_clusterWeight_map_le_inv_mul (G : HardCoreGas Q) (G' : HardCoreGas Q')
    (f : Q → Q') (Γ : Multiset Q) (hf : Set.InjOn f {q | q ∈ Γ})
    (hi : ∀ q ∈ Γ, ∀ r ∈ Γ, G'.Incompatible (f q) (f r) ↔ G.Incompatible q r)
    (R : ℝ≥0) (M : Set Q) {t : ℝ} (ht : 0 < t) {w : Q → ℝ}
    (hw : ∀ q ∈ Γ, pairNorm ℂ R (G.activity q, G'.activity (f q)) ≤ w q)
    (hm : ∀ q ∈ Γ, q ∈ M → t * pairNorm ℂ R (G.activity q, G'.activity (f q)) ≤ w q)
    (hΓ : ∃ q ∈ Γ, q ∈ M) :
    pairNorm ℂ R (G.clusterWeight Γ, G'.clusterWeight (Γ.map f)) ≤
      t⁻¹ * ‖(G.withActivity fun q ↦ (w q : ℂ)).clusterWeight Γ‖ := by
  -- the gas whose activities are the norms of the pairs themselves
  let P := G.withActivity fun q ↦ (pairNorm ℂ R (G.activity q, G'.activity (f q)) : ℂ)
  have hP : ∀ q, ‖P.activity q‖ = pairNorm ℂ R (G.activity q, G'.activity (f q)) := fun q ↦ by
    rw [withActivity_activity, Complex.norm_real, Real.norm_of_nonneg (apply_nonneg _ _)]
  have hmark := P.norm_indicator_clusterWeight_le M ht (fun q hq ↦ (hP q).trans_le (hw q hq))
    fun q hq hqM ↦ (congrArg (t * ·) (hP q)).trans_le (hm q hq hqM)
  rw [Set.indicator_of_mem (show Γ ∈ {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ M} from hΓ)] at hmark
  exact (G.pairNorm_clusterWeight_map_le G' f Γ hf hi R fun _ _ ↦ le_rfl).trans hmark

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

/-- **The root bounds for pairs of cluster weights** ([WL] `eq:root-bound-pair`, and
`eq:operation-root` for pairs). Let `A` be a set of clusters of `G`. Each `Γ ∈ A` is lifted to
`G'` by a map `f` of its polymers, which may depend on `Γ`, is injective on `Γ` and preserves the
incompatibility there. Let `w` bound the norms `N(c_𝒢, c_{f 𝒢})` of the pairs of activities, and
also `t` times these norms for `𝒢 ∈ M`. Assume the condition of Kotecký and Preiss for `w e^d` and
`a` (`eq:kp-condition`), and the bound `C` for the sums `Σ_{𝒢 : b ∈ J_𝒢} w(𝒢) e^{a(𝒢) + d(𝒢)}`.
Then at every position `b`

`Σ_{Γ ∈ A : b ∈ J_Γ} N(Φ(Γ), Φ'(Γ̃)) e^{d(Γ)} ≤ C`,

and the same sum over the `Γ` which contain a polymer of `M` is at most `t⁻¹ C`. The position `b`
may belong to unmarked polymers of `Γ` only.

For `eq:root-bound-pair`, `A` is the set of the clusters which embed in the smaller torus, `M` is
empty, `t = 1` and `a = d = νσ/32`. For the groups made by the operation, `t = ε / h_j`, `d = νσ/2`
and `a = νσ/32`. The following are assumed here:
* the lift and the correspondence of the incompatibilities (expected from `lem:locality`(i));
* the bounds of the pairs of activities and of their rooted sums (expected from
  `prop:torus-consistency`(iii), and from Supplement `eq:operation-production` in the pair norm for
  the marked groups);
* the condition `eq:kp-condition` for `w`. -/
theorem rootBounded_pair_of_KP [DecidableEq ι] (G : HardCoreGas Q) (G' : HardCoreGas Q')
    (J : Q → Finset ι) (A : Set (Multiset Q)) (lift : Multiset Q → Multiset Q') (R : ℝ≥0)
    (M : Set Q) {t C : ℝ} (ht : 0 < t) {w a d : Q → ℝ}
    (hw : ∀ q, 0 ≤ w q)
    (hpair : ∀ Γ ∈ A, ∃ f : Q → Q', lift Γ = Γ.map f ∧ Set.InjOn f {q | q ∈ Γ} ∧
      (∀ q ∈ Γ, ∀ r ∈ Γ, G'.Incompatible (f q) (f r) ↔ G.Incompatible q r) ∧
      (∀ q ∈ Γ, pairNorm ℂ R (G.activity q, G'.activity (f q)) ≤ w q) ∧
      (∀ q ∈ Γ, q ∈ M → t * pairNorm ℂ R (G.activity q, G'.activity (f q)) ≤ w q))
    (hKP : G.KP (fun q ↦ w q * Real.exp (d q)) a)
    (hs : ∀ b, Summable fun q : {q | b ∈ J q} ↦ w q * Real.exp (a q + d q))
    (hb : ∀ b, ∑' q : {q | b ∈ J q}, w q * Real.exp (a q + d q) ≤ C) :
    (ClusterGas.mk (G.toClusterGas J).positions
      (A.indicator fun Γ ↦ pairNorm ℂ R (G.clusterWeight Γ, G'.clusterWeight (lift Γ)))).RootBounded
        (fun Γ ↦ (Γ.map d).sum) C ∧
    (ClusterGas.mk (G.toClusterGas J).positions
      ((A ∩ {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ M}).indicator fun Γ ↦
        pairNorm ℂ R (G.clusterWeight Γ, G'.clusterWeight (lift Γ)))).RootBounded
          (fun Γ ↦ (Γ.map d).sum) (t⁻¹ * C) := by
  constructor
  · rw [← one_mul C]
    refine G.rootBounded_indicator_of_norm_le_mul J A zero_le_one hw (fun Γ hΓ ↦ ?_) hKP hs hb
    obtain ⟨f, hlift, hf, hi, hle, -⟩ := hpair Γ hΓ
    rw [Real.norm_of_nonneg (apply_nonneg _ _), one_mul, hlift]
    exact G.pairNorm_clusterWeight_map_le G' f Γ hf hi R hle
  · refine G.rootBounded_indicator_of_norm_le_mul J _ (inv_nonneg.2 ht.le) hw
      (fun Γ hΓ ↦ ?_) hKP hs hb
    obtain ⟨f, hlift, hf, hi, hle, hm⟩ := hpair Γ hΓ.1
    rw [Real.norm_of_nonneg (apply_nonneg _ _), hlift]
    exact G.pairNorm_clusterWeight_map_le_inv_mul G' f Γ hf hi R M ht hle hm hΓ.2

end CoreLean.WilsonLoop.HardCoreGas
