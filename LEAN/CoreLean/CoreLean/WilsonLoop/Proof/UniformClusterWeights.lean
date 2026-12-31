module

public import CoreLean.WilsonLoop.Proof.VacuumClusterSums
public import CoreLean.WilsonLoop.Proof.PolymerVertexSum

/-!
# One majorant for the vacuum cluster weights — [WL] `lem:group-weight`

[WL] bounds, in the proof of `lem:group-weight`, the weights `φ^T(𝒞)`
(`eq:vacuum-cluster-weight`) of the vacuum clusters at every point of the space of the step and at
the reference data by one number `φ̄(𝒞)`, the bound of Core `lem:fluctuation-kp`(iv) formed with
the suprema of the vacuum activities; and it derives from Core `lem:fluctuation-kp`(iv), applied
at a polymer of `𝒞`, the smallness `9 N(𝒞) φ̄(𝒞) ≤ c` which pays for the choices of the links.
This file proves both steps, in the form of the hypothesis `StepGroup.ClusterBounds` of
`StepGroup.tsum_weight_vertexSet_le`.

## Main statements

* `HardCoreGas.norm_clusterWeight_withActivity_le`, `Cubes.norm_clusterWeight_le`: the norm of
  the weight of a cluster is monotone in the norms of the activities.
* `CubeGrid.exists_clusterWeight_majorant`: vacuum-bounded activities at a reference point and on
  an evaluation set have one vacuum-bounded majorant, the suprema of their norms, whose cluster
  weights dominate all of theirs.
* `Cubes.WeightedClusterBound.clusterVolume_mul_le_of_forall`: the weighted cluster bounds at
  every union `M` with the constant `c #(M)` give `N(Γ) B(Γ) ≤ c` for every multiset `Γ`.
* `nine_mul_cKP_le`: `9c ≤ 1/1000` for the constant `c` of Core `lem:fluctuation-kp`, `κ ≥ 2`.
* `StepGroup.clusterBounds_of_weightedClusterBound`: the conversion of these bounds into
  `StepGroup.ClusterBounds`, for `κ ≥ 2⁹(2 + 16 log 2)`.
* `StepGroup.exists_clusterBounds_clusterWeight`: **`ClusterBounds` for the vacuum cluster
  weights**, with `B` the weights of the majorant, which also satisfy the weighted cluster bounds.

## Implementation notes

* The majorant is the supremum of the norms of the activities over the evaluation set and the
  reference point, so it is the activity of [WL]'s `φ̄`; it is vacuum-bounded also for an empty
  evaluation set.
* The smallness is obtained at one cube `z` of a polymer of `Γ` rather than at the polymer
  itself: `Γ ≁ {z}`, and `c #({z}) = c` pays for `N(Γ)` through the factor `e^{N(Γ)}` of the
  weighted bound.

## References

* [WL] `eq:vacuum-cluster-weight`, `eq:vertex-constants`, `lem:group-weight`,
  `prop:rooted-sums`(iv); Core (`Continuum Limit Drafts/BALABAN_CORE.tex`),
  `lem:fluctuation-kp`(iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

namespace HardCoreGas

variable {Q : Type*} (G : HardCoreGas Q)

/-- **The weight of a multiset is monotone in the norms of the activities**: `|Φ_c(Γ)| =
|φ^U(Γ)| Π_{q ∈ Γ} |c(q)|`, and the Ursell function does not depend on the activities. -/
theorem norm_clusterWeight_withActivity_le {c c' : Q → ℂ} {Γ : Multiset Q}
    (h : ∀ q ∈ Γ, ‖c q‖ ≤ ‖c' q‖) :
    ‖(G.withActivity c).clusterWeight Γ‖ ≤ ‖(G.withActivity c').clusterWeight Γ‖ := by
  rw [clusterWeight_withActivity, clusterWeight_withActivity, norm_mul, norm_mul,
    Multiset.norm_prod_map, Multiset.norm_prod_map]
  exact mul_le_mul_of_nonneg_left
    (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) h) (norm_nonneg _)

end HardCoreGas

namespace Cubes

variable {m : ℕ} [NeZero m] {P : Finset (Finset (Fin 4 → ZMod m))}

/-- **The cluster weights are monotone in the norms of the activities** ([WL]
`eq:vacuum-cluster-weight`): `|φ^T_H(Γ)| ≤ |φ^T_{H'}(Γ)|` if `|H(Z)| ≤ |H'(Z)|` on `P`. -/
theorem norm_clusterWeight_le {H H' : P → ℂ} (h : ∀ Z, ‖H Z‖ ≤ ‖H' Z‖)
    (Γ : Multiset (Finset (Fin 4 → ZMod m))) :
    ‖clusterWeight P H Γ‖ ≤ ‖clusterWeight P H' Γ‖ :=
  unionGas.norm_clusterWeight_withActivity_le fun X _ ↦ by
    by_cases hX : X ∈ P
    · simpa only [hX, dite_true] using h ⟨X, hX⟩
    · simp only [hX, dite_false, le_refl]

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {P : Finset (Finset g.Idx)}

/-- **One vacuum-bounded majorant of the cluster weights** ([WL] `lem:group-weight`, the bound
`φ̄` of Core `lem:fluctuation-kp`(iv) formed with the suprema of the vacuum activities): if the
activities `H₀` at the reference point and `H x` at every point `x` of an evaluation set `D`
satisfy the vacuum bound `eq:vacuum-activity-bound`, then so does one activity `Hm`, and the
norms of the cluster weights of `Hm` dominate those of `H₀` and of every `H x`, on every
multiset. -/
theorem exists_clusterWeight_majorant {X : Type*} (D : Set X) (H : X → P → ℂ) (H₀ : P → ℂ)
    (κ : ℝ) (h₀ : g.IsVacuumBounded κ H₀) (hD : ∀ x ∈ D, g.IsVacuumBounded κ (H x)) :
    ∃ Hm : P → ℂ, g.IsVacuumBounded κ Hm ∧
      (∀ Γ, ‖Cubes.clusterWeight P H₀ Γ‖ ≤ ‖Cubes.clusterWeight P Hm Γ‖) ∧
      ∀ x ∈ D, ∀ Γ, ‖Cubes.clusterWeight P (H x) Γ‖ ≤ ‖Cubes.clusterWeight P Hm Γ‖ := by
  set b : P → ℝ := fun Z ↦ Real.exp (-5 * κ) * Real.exp (-κ * g.linSize Z.1)
  set s : P → ℝ := fun Z ↦ max ‖H₀ Z‖ (⨆ x : D, ‖H x Z‖)
  have hs : ∀ Z, ‖(s Z : ℂ)‖ = s Z := fun Z ↦
    Complex.norm_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))
  have hbdd : ∀ Z, BddAbove (Set.range fun x : D ↦ ‖H x Z‖) := fun Z ↦
    ⟨b Z, Set.forall_mem_range.2 fun x ↦ hD x.1 x.2 Z⟩
  refine ⟨fun Z ↦ s Z, fun Z ↦ ?_, Cubes.norm_clusterWeight_le fun Z ↦ ?_,
    fun x hx ↦ Cubes.norm_clusterWeight_le fun Z ↦ ?_⟩
  · rw [hs]
    exact max_le (h₀ Z) (Real.iSup_le (fun x ↦ hD x.1 x.2 Z) (by positivity))
  · exact (le_max_left _ _).trans (hs Z).ge
  · exact ((le_ciSup (hbdd Z) ⟨x, hx⟩).trans (le_max_right _ _)).trans (hs Z).ge

end CubeGrid

namespace Cubes

variable {m : ℕ} {B : Multiset (Finset (Cube m)) → ℝ} {c : ℝ}

/-- **Smallness of a cluster from the uniform weighted bounds** ([WL] the proof of
`lem:group-weight`, from Core `lem:fluctuation-kp`(iv)): if `B` satisfies the weighted cluster
bound at every union `M` of cubes with the constant `c #(M)`, then `N(Γ) B(Γ) ≤ c` for every
multiset `Γ`.  At a cube `z` of a polymer of `Γ` the bound at `{z}` gives
`B(Γ) e^{9 log 2 N(Γ) + N(Γ)} ≤ c`, and `N ≤ e^N`. -/
theorem WeightedClusterBound.clusterVolume_mul_le_of_forall
    (h : ∀ M, WeightedClusterBound M B (c * #M)) (Γ : Multiset (Finset (Cube m))) :
    clusterVolume Γ * B Γ ≤ c := by
  by_cases hN : clusterCubeCount Γ = 0
  · have hc : 0 ≤ c := by simpa using (h {0}).sum_le ∅ (by simp)
    simpa only [clusterVolume, hN, Nat.cast_zero, zero_mul] using hc
  obtain ⟨Z, hZ, hZ0⟩ : ∃ Z ∈ Γ, #Z ≠ 0 := by
    simpa [clusterCubeCount, Multiset.sum_eq_zero_iff] using hN
  obtain ⟨z, hz⟩ := card_ne_zero.1 hZ0
  have hΓ : ClusterNotSim Γ {z} := ⟨Z, hZ, z, hz, z, mem_singleton_self z, .inl rfl⟩
  have hN0 := clusterVolume_nonneg Γ
  have hle : clusterVolume Γ ≤ Real.exp (9 * Real.log 2 * clusterVolume Γ + clusterVolume Γ) :=
    (Real.add_one_le_exp _).trans' (by
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)])
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hle ((h {z}).nonneg Γ)).trans
    (WeightedClusterBound.mul_exp_le_of_forall h hΓ)

end Cubes

/-- The constant `c = (9/64) e^{-4κ}` of Core `lem:fluctuation-kp` satisfies `9c ≤ 1/1000` for
`κ ≥ 2`. -/
theorem nine_mul_cKP_le {κ : ℝ} (hκ : 2 ≤ κ) : 9 * cKP κ ≤ 1 / 1000 := by
  have h : (1266 : ℝ) ≤ Real.exp (4 * κ) :=
    calc (1266 : ℝ) ≤ 2.7 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (4 * κ) := Real.exp_le_exp.2 (by linarith)
  rw [cKP, neg_mul, Real.exp_neg]
  linarith [inv_anti₀ (by norm_num) h]

namespace StepGroup

variable {C : CubeSystem} {k : ℕ} {hk : k + 1 ≤ C.k}

/-- **The cluster estimates of [WL] `lem:group-weight` from the uniform weighted bounds** (the
proof of `lem:group-weight`, from Core `lem:fluctuation-kp`(iv)): if `B` satisfies the weighted
cluster bound at every union `M` of cubes with the constant `c #(M)`, `c = cKP κ`,
`κ ≥ 2⁹(2 + 16 log 2)`, and bounds the cluster weights `φ₀` at the reference point and `φ x` at
every point of the evaluation set `D`, then `ClusterBounds` holds: the smallness
`9 N(Γ) B(Γ) ≤ 1/1000` follows from `N(Γ) B(Γ) ≤ c` and `9 c ≤ 1/1000`. -/
theorem clusterBounds_of_weightedClusterBound (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    {X : Type*} (D : Set X) (φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ) (κ : ℝ)
    (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ)
    (hB : ∀ M, Cubes.WeightedClusterBound M B (cKP κ * #M))
    (h₀ : ∀ Γ, Cubes.IsCluster P Γ → ‖φ₀ Γ‖ ≤ B Γ)
    (hD : ∀ Γ, Cubes.IsCluster P Γ → ∀ x ∈ D, ‖φ x Γ‖ ≤ B Γ) :
    ClusterBounds P D φ φ₀ B := by
  refine ⟨h₀, hD, fun Γ _ ↦ ?_⟩
  have hc := nine_mul_cKP_le (κ := κ)
    (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)])
  linarith [Cubes.WeightedClusterBound.clusterVolume_mul_le_of_forall hB Γ]

/-- **The cluster estimates of [WL] `lem:group-weight` for the vacuum clusters** (the proof of
`lem:group-weight`, from Core `lem:fluctuation-kp`(iv)): for connected polymers of the step with
activities `H₀` at the reference point and `H x` at the points `x` of an evaluation set `D`, all
satisfying the vacuum bound `eq:vacuum-activity-bound`, and `κ ≥ 2⁹(2 + 16 log 2)`, the weights
`B = |φ̄|` of the majorant of the activities satisfy the weighted cluster bounds at every union
`M` of cubes with the constant `c #(M)`, `c = cKP κ`, and the cluster estimates `ClusterBounds`
of the cluster weights of `H₀` and of the `H x`. -/
theorem exists_clusterBounds_clusterWeight (P : Finset (Finset (C.pi (k + 1) hk).Idx))
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) {X : Type*} (D : Set X) (H : X → P → ℂ) (H₀ : P → ℂ)
    (κ : ℝ) (hκ : 2 ^ 9 * (2 + 16 * Real.log 2) ≤ κ)
    (h₀ : (C.pi (k + 1) hk).IsVacuumBounded κ H₀)
    (hD : ∀ x ∈ D, (C.pi (k + 1) hk).IsVacuumBounded κ (H x)) :
    ∃ B, (∀ M, Cubes.WeightedClusterBound M B (cKP κ * #M)) ∧
      ClusterBounds P D (fun x ↦ Cubes.clusterWeight P (H x)) (Cubes.clusterWeight P H₀) B := by
  obtain ⟨Hm, hm, hm₀, hmD⟩ := (C.pi (k + 1) hk).exists_clusterWeight_majorant D H H₀ κ h₀ hD
  have hB := fun M ↦ CubeGrid.IsVacuumBounded.weightedClusterBound hm hP hκ M
  exact ⟨_, hB, clusterBounds_of_weightedClusterBound P D _ _ _ κ hκ hB
    (fun Γ _ ↦ hm₀ Γ) fun Γ _ x hx ↦ hmD x hx Γ⟩

end StepGroup

end CoreLean.WilsonLoop
