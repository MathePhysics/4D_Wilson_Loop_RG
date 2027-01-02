module

public import CoreLean.WilsonLoop.Cluster.ClusterPairs
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices

/-!
# Rooted sums of the old members and of the old clusters for arbitrary weights

[WL] `prop:rooted-sums`(ii), (iii) bounds the rooted sums of the member and the occurrence vertices
of the step `k + 1`.  The vertices are weighted there by the norms `‖Y_W‖_{(k)}` of the groups of a
dressed loop and by the numbers `φ_k(Γ)` of the clusters of its reference gas.  The comparison of
two tori ([WL] `prop:torus-consistency`(iii)) counts the same vertices with the norms of pairs in
their place.  Here the two bounds are proved for a weight `y W` of each group and a number `z Γ` of
each cluster, under the inequalities which the count uses.

## Main definitions

* `DressedLoopForm.CountWeights`: the inequalities on the weights `y`, on the numbers `z` of the
  clusters and on activities `w` of the groups made at the step which dominate them.
* `DressedLoopForm.withSubtracted`: the form with the same groups, zero insertions and given
  subtracted numbers.  Its reference gas has these numbers as activities.

## Main statements

* `DressedLoopForm.IsDressed.countWeights`: the norms, the cluster numbers and the subtracted
  numbers of a dressed loop satisfy the inequalities.
* `DressedLoopForm.CountWeights.rootedSumLE_member`: `prop:rooted-sums`(ii) for these weights.
* `DressedLoopForm.CountWeights.rootedSumLE_occurrence`: `prop:rooted-sums`(iii) for these weights.

## Implementation notes

The occurrence bound applies `HasRootBoundInputs.rootedSumLE_occurrenceWeight` to the form
`F.withSubtracted w`.  That theorem uses the production clause and the geometry of the groups only,
so the insertions may be replaced by `0`.

## References

[WL] `prop:rooted-sums`, `def:dressed-loop`(vi), (vii), `eq:old-sum`, `eq:production-clause`,
`eq:vertex-weights`, `eq:member-share`, `prop:torus-consistency`(iii).
-/

@[expose] public section

open Finset

open scoped ENNReal NNReal Nat Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DressedLoopForm

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  (F : DressedLoopForm t γ (d := d)) {Λ : ℝ}

/-- **The weights of the old vertices of a count** ([WL] `prop:rooted-sums`(ii), (iii)): a weight
`y W` of each group, a number `z Γ` of each multiset of groups and an activity `w W` of each group,
with a bound `E` of the sums of `y` at the traversals and a bound `Q` of the sums of `w` at the
places of production.  For one dressed loop these are `‖Y_W‖_{(k)}`, `|φ_k(Γ)|` and `|c_W|`
(`IsDressed.countWeights`). -/
structure CountWeights (c : DressedLoopConstants Λ) (y : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (z : Multiset (TermGroup C γ t.label.ord_le) → ℝ) (w : TermGroup C γ t.label.ord_le → ℝ)
    (E Q : ℝ) : Prop where
  /-- The weighted sum of `y` over the groups at a traversal is at most `E`, as in
  [WL] `eq:old-sum`. -/
  old_le : ∀ 𝔫, ∑' W, (F.groupsAt 𝔫).indicator (fun W ↦ ENNReal.ofReal (Real.exp (F.θ W +
    supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent)) * y W) W ≤ ENNReal.ofReal E
  /-- The weighted sum of `w` over the groups made at a traversal or a cube is at most `Q`, as in
  [WL] `eq:production-clause`. -/
  made_le : ∀ p, ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator (fun W ↦ ENNReal.ofReal
    (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * ENNReal.ofReal (w W)) W ≤
      ENNReal.ofReal Q
  /-- The activities are nonnegative. -/
  activity_nonneg : ∀ W, 0 ≤ w W
  /-- The numbers of the clusters are nonnegative. -/
  cluster_nonneg : ∀ Γ, 0 ≤ z Γ
  /-- The number of a cluster is at most the absolute value of its cluster weight for the
  activities `w`. -/
  cluster_le : ∀ Γ : Multiset F.madeGroups, z (Γ.map Subtype.val) ≤
    ‖(F.referenceGas.withActivity fun W ↦ (w W : ℂ)).clusterWeight Γ‖

/-- **The form with zero insertions and the subtracted numbers `w`**, on the same groups with the
same incompatibility, weights `θ` and domains.  The numbers `w` are the activities of its
reference gas ([WL] `sec:reference-gas`). -/
@[simps]
def withSubtracted (w : TermGroup C γ t.label.ord_le → ℂ) : DressedLoopForm t γ (d := d) where
  __ := F
  insertion _ _ _ := 0
  subtracted := w

/-- The reference gas of `F.withSubtracted w` is that of `F` with the activities `w`. -/
theorem referenceGas_withSubtracted (w : TermGroup C γ t.label.ord_le → ℂ) :
    (F.withSubtracted w).referenceGas = F.referenceGas.withActivity fun W ↦ w W :=
  rfl

/-- The insertions of `F.withSubtracted w` have norm zero. -/
@[simp]
theorem stepNorm_withSubtracted (w : TermGroup C γ t.label.ord_le → ℂ)
    (W : TermGroup C γ t.label.ord_le) : (F.withSubtracted w).stepNorm W = 0 := by
  simp [stepNorm, insertionSup]

/-- The weighted production size of `F.withSubtracted w` ([WL] `eq:production-clause`) contains
only the number `w W`. -/
theorem productionWeight_withSubtracted (c : DressedLoopConstants Λ)
    (w : TermGroup C γ t.label.ord_le → ℂ) (W : TermGroup C γ t.label.ord_le) :
    (F.withSubtracted w).productionWeight c W =
      ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) * ‖w W‖ₑ := by
  simp [productionWeight, productionSize]

variable {F} [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hk : k + 1 ≤ C.k} {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m}
  {y : TermGroup C γ t.label.ord_le → ℝ≥0∞} {z : Multiset (TermGroup C γ t.label.ord_le) → ℝ}
  {w : TermGroup C γ t.label.ord_le → ℝ} {E Q : ℝ}

/-- **The weights of one dressed loop** ([WL] `prop:rooted-sums`): on a term without large-field
regions, the norms `‖Y_W‖_{(k)}`, the numbers `|φ_k(Γ)|` and the subtracted numbers `|c_W|` satisfy
`CountWeights`, with a bound `E` of the old sum and the bound `2 C_{S'} ρ_k` of the production. -/
theorem IsDressed.countWeights (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hold : F.oldSum c ≤ ENNReal.ofReal E) :
    F.CountWeights c F.stepNorm (fun Γ ↦ ‖F.clusterNumber Γ‖) (fun W ↦ ‖F.subtracted W‖)
      E b.productionBound where
  old_le 𝔫 := (F.tsum_supWeight_le_oldSum c 𝔫).trans hold
  made_le p := by
    refine (tsum_le_tsum fun W ↦ Set.indicator_le_indicator ?_).trans
      (h.tsum_productionWeight_le hZ p)
    rw [productionWeight, productionSize, ofReal_norm]
    exact mul_le_mul' le_rfl le_add_self
  activity_nonneg _ := norm_nonneg _
  cluster_nonneg _ := norm_nonneg _
  cluster_le Γ := by
    rw [F.clusterNumber_map_val, HardCoreGas.norm_clusterWeight_withActivity_of_nonneg _ _
      fun _ _ ↦ norm_nonneg _, HardCoreGas.clusterWeight, norm_mul, Multiset.norm_prod_map]
    rfl

omit [Fintype κ] in
/-- **Count the pairs on two tori** in [WL] `prop:torus-consistency`(iii).
On the compared groups `D`, take for `y` the insertion pair norm (`lp.pairNorm`) and
for `Y` its production counterpart in `eq:pair-norm`. Both may be arbitrary weights.
The two sums are assumed here (expected from `def:dressed-loop`(vi) at the old step,
`eq:sup-clause` and `eq:production-clause`). Membership in the deviation species on
the flat term and comparison of every member of a compared cluster are assumed here
(expected from `prop:torus-consistency`(iii)). Injectivity and preservation of incompatibility
in both directions on each such cluster are assumed here (expected from `lem:locality`(i)).
All three weights vanish off the comparison. -/
theorem countWeights_pairNorm {ι : Type*} (H : HardCoreGas ι)
    (f : TermGroup C γ t.label.ord_le → ι) (r : ℝ≥0)
    (D : Set (TermGroup C γ t.label.ord_le)) (T : Set (Multiset (TermGroup C γ t.label.ord_le)))
    (Y : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (hD : ∀ W ∈ F.groups, W ∈ D → F.IsDeviationSpecies W)
    (hold : ∀ 𝔫, ∑' W, (F.deviationGroups 𝔫 ∩ D).indicator (fun W ↦ ENNReal.ofReal
      (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent)) * y W) W ≤
        ENNReal.ofReal E)
    (hprod : ∀ p, ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ D}.indicator (fun W ↦
      ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * #W.2.domain) *
        (Y W + ENNReal.ofReal (pairNorm ℂ r (F.subtracted W, H.activity (f W))))) W ≤
          ENNReal.ofReal Q)
    (hT : ∀ Γ ∈ T, ∀ W ∈ Γ, W ∈ D)
    (hf : ∀ Γ ∈ T, Set.InjOn f {W | W ∈ Γ})
    (hi : ∀ Γ ∈ T, ∀ W ∈ Γ, ∀ V ∈ Γ, H.Incompatible (f W) (f V) ↔ F.Incompatible W V) :
    F.CountWeights c (D.indicator y)
      (T.indicator fun Γ ↦ pairNorm ℂ r (F.clusterNumber Γ, H.clusterWeight (Γ.map f)))
      (D.indicator fun W ↦ pairNorm ℂ r (F.subtracted W, H.activity (f W))) E Q where
  old_le 𝔫 := by
    refine (tsum_le_tsum fun W ↦ ?_).trans (hold 𝔫)
    refine Set.indicator_le (fun W hW ↦ ?_) W
    by_cases hw : W ∈ D
    · rw [Set.indicator_of_mem (show W ∈ F.deviationGroups 𝔫 ∩ D from
        ⟨⟨hD W hW.1 hw, hW.2⟩, hw⟩), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem hw, mul_zero]
      exact zero_le
  made_le p := by
    refine (tsum_le_tsum fun W ↦ ?_).trans (hprod p)
    refine Set.indicator_le (fun W hW ↦ ?_) W
    by_cases hw : W ∈ D
    · rw [Set.indicator_of_mem (show W ∈ {W | W ∈ F.groups ∧ W.IsMadeAt p ∧ W ∈ D} from
        ⟨hW.1, hW.2, hw⟩), Set.indicator_of_mem hw]
      exact mul_le_mul' le_rfl le_add_self
    · rw [Set.indicator_of_notMem hw, ENNReal.ofReal_zero, mul_zero]
      exact zero_le
  activity_nonneg := Set.indicator_nonneg fun _ _ ↦ apply_nonneg _ _
  cluster_nonneg := Set.indicator_nonneg fun _ _ ↦ apply_nonneg _ _
  cluster_le Γ := by
    by_cases hΓ : Γ.map Subtype.val ∈ T
    · rw [Set.indicator_of_mem hΓ, F.clusterNumber_map_val, Multiset.map_map]
      have hm (W : F.madeGroups) (hW : W ∈ Γ) : W.val ∈ Γ.map Subtype.val :=
        Multiset.mem_map.mpr ⟨W, hW, rfl⟩
      refine F.referenceGas.pairNorm_clusterWeight_map_le H (f ∘ Subtype.val) Γ
        (fun W hW V hV he ↦ Subtype.ext (hf _ hΓ (hm W hW) (hm V hV) he))
        (fun W hW V hV ↦ hi _ hΓ _ (hm W hW) _ (hm V hV)) r ?_
      intro W hW
      rw [Set.indicator_of_mem (hT _ hΓ W (hm W hW))]
      exact le_rfl
    rw [Set.indicator_of_notMem hΓ]
    exact norm_nonneg _

namespace CountWeights

/-- **The inputs of the root bound for the activities `w`** ([WL] `lem:root-bound`): the form
`F.withSubtracted w` has the geometry of the dressed loop `F`, and its production bound is the
bound `Q` of the sums of `w`. -/
theorem hasRootBoundInputs_withSubtracted (hW : F.CountWeights c y z w E Q)
    (h : F.IsDressed π c b a hG) :
    (F.withSubtracted fun W ↦ (w W : ℂ)).HasRootBoundInputs c { b with productionBound := Q } where
  θ_nonneg := h.θ_nonneg
  geomSize_le := h.geomSize_le
  domains_meet := h.domains_meet
  tsum_productionWeight_le _ p := by
    refine le_of_eq_of_le (tsum_congr fun W ↦ ?_) (hW.made_le p)
    refine congrFun (congrArg _ (funext fun W ↦ ?_)) W
    rw [productionWeight_withSubtracted, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (hW.activity_nonneg W)]

/-- **[WL] `prop:rooted-sums`(ii) for the weights `y`**: under the first two conditions of
`eq:count-conditions`, the rooted sums at the cubes of `π_{k+1}` of the groups `W` of the term,
with the cube sets `K(W)` and the weights `y(W) e^{4 ν s(W) + 2 ν |K(W)|}`, are at most
`e^{1/60} K_box E`.  A group of infinite weight `y W` is counted with the weight `0`; there is none,
by `old_le`. -/
theorem rootedSumLE_member (hW : F.CountWeights c y z w E Q) (h : F.IsDressed π c b a hG)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hE : 0 ≤ E) :
    SimpleGraph.RootedSumLE (fun W : TermGroup C γ t.label.ord_le ↦ W.cubeSet (C.pi (k + 1) hk) Λ)
      (· ∈ F.groups)
      (fun W ↦ Real.exp (4 * c.ν * W.cubeSize (C.pi (k + 1) hk) (C.L ^ (k + 1)) Λ) *
        (y W).toReal * Real.exp (2 * (c.ν * #(W.cubeSet (C.pi (k + 1) hk) Λ))))
      (Real.exp (1 / 60) * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * E)) := by
  have hν0 := c.ν_pos
  have hΛ : 0 < Λ := by
    have := one_div_pos.1 (hν0.trans_le hν)
    linarith
  have hK := boxCount_nonneg c.ν hΛ.le (unitConstant Λ) C.L C.M
  refine SimpleGraph.RootedSumLE.of_tsum_indicator_ofReal_le (fun _ _ ↦ by positivity)
    (by positivity) fun Δ ↦ ?_
  -- without loops there are no groups
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hu := one_le_unitConstant (by linarith [hγ.two_le] : (1 : ℝ) ≤ Λ)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hK]
  refine le_trans ?_ (mul_le_mul_right
    (h.tsum_weight_cubeSet_le hk hγ (y := y) hW.old_le (by nlinarith) Δ) _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun W ↦ ?_
  rw [← Set.indicator_mul_right _ fun _ ↦ ENNReal.ofReal (Real.exp (1 / 60))]
  refine Set.indicator_le (fun W hWΔ ↦ ?_) W
  rw [Set.indicator_of_mem (show W ∈ {W | W ∈ F.groups ∧ Δ ∈ W.cubeSet (C.pi (k + 1) hk) Λ} from
      hWΔ.symm), ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_right_comm, ← Real.exp_add, ← Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (h.member_exponent_le hk hγ hν hL hWΔ.2))) ENNReal.ofReal_toReal_le

/-- **[WL] `prop:rooted-sums`(iii) for the numbers `z`**: on a term without large-field regions,
under the first two conditions of `eq:count-conditions` and the smallness
`5184 u_⋆ e^{1/60} Q ≤ ν`, the rooted sums at the cubes of `π_{k+1}` of the occurrence vertices
`(Γ, n)`, `Γ` a cluster of the reference gas and `n ≥ 1`, with the cube sets `K(Γ)` and the weights
`(z(Γ)ⁿ / n!) e^{4 ν s(Γ) + 2 ν |K(Γ)|}`, are at most `3 K_box Q`. -/
theorem rootedSumLE_occurrence (hW : F.CountWeights c y z w E Q)
    (h : F.IsDressed π c b a hG) (hZ : t.label.NoLargeFields)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ (C.L ^ 2 * C.M))
    (hν : c.ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hL : 6 * 10 ^ 6 * Λ * unitConstant Λ ≤ C.L)
    (hQ : 0 ≤ Q) (hρ : 5184 * unitConstant Λ * Real.exp (1 / 60) * Q ≤ c.ν) :
    SimpleGraph.RootedSumLE
      (fun v : Multiset (TermGroup C γ t.label.ord_le) × ℕ ↦
        TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk) Λ)
      (fun v ↦ F.IsReferenceCluster v.1 ∧ 1 ≤ v.2)
      (fun v ↦ Real.exp (4 * c.ν * TermGroup.clusterCubeSize v.1 (C.pi (k + 1) hk)
          (C.L ^ (k + 1)) Λ) * (z v.1 ^ v.2 / v.2 !) *
        Real.exp (2 * (c.ν * #(TermGroup.clusterCubeSet v.1 (C.pi (k + 1) hk) Λ))))
      (3 * (boxCount c.ν Λ (unitConstant Λ) C.L C.M * Q)) := by
  refine ((hW.hasRootBoundInputs_withSubtracted h).rootedSumLE_occurrenceWeight hZ
    (fun W hW ↦ h.isConnected_domain W hW.1) hk hγ hν hL hρ hQ).mono (fun _ hv ↦ hv) ?_
  rintro ⟨Γ, n⟩ ⟨hΓ, -⟩
  obtain ⟨Γ, rfl⟩ := F.exists_map_val_eq hΓ.2
  -- the number of the cluster is at most its weight for the activities `w`
  have hz : z (Γ.map Subtype.val) ≤
      ‖(F.withSubtracted fun W ↦ (w W : ℂ)).clusterNumber (Γ.map Subtype.val)‖ :=
    (hW.cluster_le Γ).trans_eq
      (congrArg norm ((F.withSubtracted fun W ↦ (w W : ℂ)).clusterNumber_map_val Γ).symm)
  have hz0 := hW.cluster_nonneg (Γ.map Subtype.val)
  rw [occurrenceWeight, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity)]
  gcongr

end CountWeights

end CoreLean.WilsonLoop.DressedLoopForm
