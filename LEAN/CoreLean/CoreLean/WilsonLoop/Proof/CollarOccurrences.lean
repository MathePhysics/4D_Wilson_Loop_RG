module

public import CoreLean.WilsonLoop.Proof.LinkExpansion
public import CoreLean.WilsonLoop.Proof.GroupWeight
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ExpMulAddSub
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSeriesTail

/-!
# Collar occurrences and their weighted sums

## Main definitions

`Cubes.weightedCharge` includes the factor from the root reduction.
`Cubes.WeightedClusterBound` bounds the finite subsums of the weighted cluster series.

## Main statements

* `CubeGrid.IsVacuumBounded.hasSum_collarOccurrences` expands the change between two
  vacuum gases on the same grid. Their polymer families can differ.
* `Cubes.WeightedClusterBound.sum_link_le` and `.sum_collar_le` count sets of links
  and collar occurrences with the extra weight from the root reduction.

## Implementation notes

The cluster bound of Core `lem:fluctuation-kp`(iv) enters as bounds on finite subsums.
Both counts use `Real.sum_finsetProd_le_exp` from
`ForMathlib/Analysis/SpecialFunctions/Log/Summable.lean`.

## References

[WL] `eq:collar-occurrences`, `eq:vertex-constants`, `prop:rooted-sums`(iv), `prop:collar-count`.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

/-- [WL] `eq:collar-occurrences` for two absolutely summable restrictions. Only
incompatible clusters with a nonzero change can be selected. As in `hasSum_prod_linkFactor`,
we apply `Complex.hasSum_prod_exp_sub_one`, here on this smaller index set. -/
theorem ClusterIncidence.hasSum_prod_collarOccurrences {ι β : Type*}
    {inc : ι → β → Prop} {M : β} {φ φ₀ : ι → ℂ}
    (h : Summable fun i ↦ ‖{j | inc j M}.indicator φ i‖)
    (h₀ : Summable fun i ↦ ‖{j | inc j M}.indicator φ₀ i‖) :
    HasSum (fun s : Finset {i // inc i M ∧ φ i - φ₀ i ≠ 0} ↦
      Complex.exp (-incSum inc φ₀ {M}) *
        ∏ i ∈ s, (Complex.exp (-(φ i - φ₀ i)) - 1))
      (Complex.exp (-incSum inc φ {M})) := by
  let s := {i | inc i M ∧ φ i - φ₀ i ≠ 0}
  let f : ι → ℂ := fun i ↦ -(φ i - φ₀ i)
  have heq : s.indicator f = fun i ↦ {j | inc j M}.indicator φ₀ i -
      {j | inc j M}.indicator φ i := by
    funext i
    by_cases hi : inc i M
    · by_cases hne : φ i - φ₀ i ≠ 0
      · simp [s, hi, hne, f, neg_sub]
      · have hsame := sub_eq_zero.mp (not_ne_iff.mp hne)
        simp [s, hi, hsame]
    · simp [s, hi]
  have hs : Summable (s.indicator f) := heq.symm ▸ h₀.of_norm.sub h.of_norm
  have hr : Summable fun i : s ↦ f i := by
    simpa only [Function.comp_def, Set.indicator_of_mem (Subtype.coe_prop _)] using
      hs.comp_injective (i := fun i : s ↦ i.val) Subtype.val_injective
  have ht : ∑' i : s, f i = incSum inc φ₀ {M} - incSum inc φ {M} := by
    rw [_root_.tsum_subtype s f, heq, h₀.of_norm.tsum_sub h.of_norm]
    simp only [incSum, mem_singleton, forall_eq]
  have hp := (Complex.hasSum_prod_exp_sub_one hr.norm).mul_left
    (Complex.exp (-incSum inc φ₀ {M}))
  rw [ht, ← Complex.exp_add, sub_eq_add_neg, neg_add_cancel_left] at hp
  exact hp

/-- [WL] `eq:collar-occurrences`. The zero extension in `Cubes.clusterWeight` implements
the convention for clusters absent from one of the two terms. -/
theorem CubeGrid.IsVacuumBounded.hasSum_collarOccurrences {n : ℕ} [NeZero n]
    {g : CubeGrid n} {P P₀ : Finset (Finset g.Idx)} {H : P → ℂ} {H₀ : P₀ → ℂ}
    {κ κ₀ : ℝ} (h : g.IsVacuumBounded κ H) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hκ : kappaVac ≤ κ) (h₀ : g.IsVacuumBounded κ₀ H₀) (hP₀ : ∀ Z ∈ P₀, Cubes.IsConn Z)
    (hκ₀ : kappaVac ≤ κ₀) (M : Finset g.Idx) :
    HasSum (fun s : Finset {Γ // Cubes.ClusterNotSim Γ M ∧
        Cubes.clusterWeight P H Γ - Cubes.clusterWeight P₀ H₀ Γ ≠ 0} ↦
      Complex.exp (-Psi P₀ H₀ M) * ∏ Γ ∈ s,
        (Complex.exp (-(Cubes.clusterWeight P H Γ - Cubes.clusterWeight P₀ H₀ Γ)) - 1))
      (Complex.exp (-Psi P H M)) := by
  rw [h.psi_eq_incSum hP hκ, h₀.psi_eq_incSum hP₀ hκ₀]
  exact ClusterIncidence.hasSum_prod_collarOccurrences
    (inc := Cubes.ClusterNotSim) (M := M)
    (h.summable_norm_indicator_clusterNotSim hP hκ M)
    (h₀.summable_norm_indicator_clusterNotSim hP₀ hκ₀ M)

/-- The two bounds on the factor in [WL] `eq:collar-occurrences`, ending at
the charge `ξ'` of `prop:collar-count`. -/
theorem norm_collarFactor_le {z w : ℂ} {a b : ℝ} (hz : ‖z‖ ≤ a) (hw : ‖w‖ ≤ b) :
    ‖Complex.exp (-(z - w)) - 1‖ ≤ (a + b) * exp (a + b) ∧
      (a + b) * exp (a + b) ≤ 2 * (a + b) * exp (2 * (a + b)) := by
  have h : ‖-(z - w)‖ ≤ a + b := by
    rw [norm_neg]
    exact (norm_sub_le z w).trans (add_le_add hz hw)
  have ha := (norm_nonneg _).trans h
  have h₂ : a + b ≤ 2 * (a + b) := by linarith
  exact ⟨(Complex.norm_exp_sub_one_le_exp_norm_sub_one _).trans
    ((sub_le_sub_right (exp_le_exp.mpr h) 1).trans (exp_sub_one_le_mul_exp _)),
    mul_le_mul h₂ (exp_le_exp.mpr h₂) (exp_pos _).le (ha.trans h₂)⟩

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop.Cubes

open _root_.CoreLean.PolymerGrid

variable {m : ℕ}

/-- The charge `x exp x` with the extra weight of [WL] `eq:root-reduction`. -/
def weightedCharge (x : ℝ) (Γ : Multiset (Finset (Cube m))) : ℝ :=
  x * exp x * exp (clusterVolume Γ / 800)

/-- The charge used in [WL] `prop:rooted-sums`(iv) is nonnegative for `x ≥ 0`. -/
theorem weightedCharge_nonneg {x : ℝ} (hx : 0 ≤ x) (Γ : Multiset (Finset (Cube m))) :
    0 ≤ weightedCharge x Γ :=
  mul_nonneg (mul_nonneg hx (exp_pos _).le) (exp_pos _).le

variable {M : Finset (Cube m)} {B B₀ : Multiset (Finset (Cube m)) → ℝ} {A A₀ c : ℝ}

/-- Weighted estimate on the incompatible clusters from Core `lem:fluctuation-kp`(iv)
as used in [WL] `prop:rooted-sums`(iv), expressed on arbitrary finite subsums. -/
structure WeightedClusterBound (M : Finset (Cube m)) (B : Multiset (Finset (Cube m)) → ℝ)
    (A : ℝ) : Prop where
  nonneg : ∀ Γ, 0 ≤ B Γ
  sum_le : ∀ t : Finset (Multiset (Finset (Cube m))), (∀ Γ ∈ t, ClusterNotSim Γ M) →
    ∑ Γ ∈ t, B Γ * exp (9 * log 2 * clusterVolume Γ + clusterVolume Γ) ≤ A

/-- Combine the present and reference estimates in [WL] `prop:collar-count`. -/
theorem WeightedClusterBound.add (h : WeightedClusterBound M B A)
    (h₀ : WeightedClusterBound M B₀ A₀) : WeightedClusterBound M (B + B₀) (A + A₀) := by
  refine ⟨fun Γ ↦ add_nonneg (h.nonneg Γ) (h₀.nonneg Γ), fun t ht ↦ ?_⟩
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  exact add_le_add (h.sum_le t ht) (h₀.sum_le t ht)

/-- The bound of a weighted cluster sum may be raised, as for the doubled cost of
[WL] `eq:vacuum-factor-pair`. -/
theorem WeightedClusterBound.mono (h : WeightedClusterBound M B A) (hA : A ≤ A₀) :
    WeightedClusterBound M B A₀ :=
  ⟨h.nonneg, fun t ht ↦ (h.sum_le t ht).trans hA⟩

/-- [WL] `prop:rooted-sums`(iv). Both arguments of the charge are at most
`2 exp(d) B` and have exponential at most `e` on the selected clusters. -/
theorem WeightedClusterBound.sum_weightedCharge_le (h : WeightedClusterBound M B A)
    {x : Multiset (Finset (Cube m)) → ℝ} (hx : ∀ Γ, 0 ≤ x Γ)
    (hle : ∀ Γ, ClusterNotSim Γ M → x Γ ≤ linkArgument B Γ)
    (he : ∀ Γ, ClusterNotSim Γ M → exp (x Γ) ≤ exp 1)
    (s : Finset (Finset (Multiset (Finset (Cube m)))))
    (hs : ∀ t ∈ s, ∀ Γ ∈ t, ClusterNotSim Γ M) :
    ∑ t ∈ s, ∏ Γ ∈ t, weightedCharge (x Γ) Γ ≤ exp (2 * exp 1 * A) := by
  refine Real.sum_finsetProd_le_exp (fun Γ ↦ weightedCharge_nonneg (hx Γ) Γ) ?_ s hs
  intro t ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum_le t ht)
    (show 0 ≤ 2 * exp 1 by positivity))
  rw [mul_sum]
  refine sum_le_sum fun Γ hΓ ↦ ?_
  have hN := clusterVolume_nonneg Γ
  have hΓ' := ht Γ hΓ
  calc
    weightedCharge (x Γ) Γ ≤ linkArgument B Γ * exp 1 * exp (clusterVolume Γ) :=
      mul_le_mul (mul_le_mul (hle Γ hΓ') (he Γ hΓ') (exp_pos _).le
        ((hx Γ).trans (hle Γ hΓ'))) (exp_le_exp.mpr (by linarith)) (exp_pos _).le
          (mul_nonneg ((hx Γ).trans (hle Γ hΓ')) (exp_pos _).le)
    _ = _ := by rw [linkArgument, exp_add]; ring

/-- Sets of links in [WL] `prop:rooted-sums`(iv). -/
theorem WeightedClusterBound.sum_link_le (h : WeightedClusterBound M B (c * #M))
    (hx : ∀ Γ, ClusterNotSim Γ M → linkArgument B Γ ≤ 1)
    (s : Finset (Finset (Multiset (Finset (Cube m)))))
    (hs : ∀ t ∈ s, ∀ Γ ∈ t, ClusterNotSim Γ M) :
    ∑ t ∈ s, ∏ Γ ∈ t, weightedCharge (linkArgument B Γ) Γ ≤ exp (2 * exp 1 * c * #M) := by
  rw [mul_assoc (2 * exp 1)]
  exact h.sum_weightedCharge_le (fun Γ ↦ linkArgument_nonneg (h.nonneg Γ))
    (fun _ _ ↦ le_rfl) (fun Γ hΓ ↦ exp_le_exp.mpr (hx Γ hΓ)) s hs

/-- Sets of collar occurrences in [WL] `prop:collar-count`, with both KP contributions. -/
theorem WeightedClusterBound.sum_collar_le (h : WeightedClusterBound M B (c * #M))
    (h₀ : WeightedClusterBound M B₀ (c * #M))
    (he : ∀ Γ, ClusterNotSim Γ M → exp (2 * (B Γ + B₀ Γ)) ≤ exp 1)
    (s : Finset (Finset (Multiset (Finset (Cube m)))))
    (hs : ∀ t ∈ s, ∀ Γ ∈ t, ClusterNotSim Γ M) :
    ∑ t ∈ s, ∏ Γ ∈ t, weightedCharge (2 * (B Γ + B₀ Γ)) Γ ≤ exp (4 * exp 1 * c * #M) := by
  have hb := h.add h₀
  rw [show 4 * exp 1 * c * #M = 2 * exp 1 * (c * #M + c * #M) by ring]
  refine hb.sum_weightedCharge_le (x := fun Γ ↦ 2 * (B Γ + B₀ Γ))
    (fun Γ ↦ mul_nonneg zero_le_two (hb.nonneg Γ)) ?_ he s hs
  intro Γ _
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hN := clusterVolume_nonneg Γ
  refine mul_le_mul_of_nonneg_right ?_ (hb.nonneg Γ)
  exact le_mul_of_one_le_right zero_le_two (one_le_exp_iff.mpr (by positivity))

end CoreLean.WilsonLoop.Cubes
