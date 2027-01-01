module

public import CoreLean.WilsonLoop.Core.StepRelativeRate

/-!
# Bounds for the regular and remainder terms at the trivial pair

## Main statements

* `StepFrame.IsFor.abs_Ec_le` bounds the second regular family at each scale.
* `StepFrame.IsFor.pow_depth_mul_abs_ϱ_le` bounds the cost of counting fine points
  at the collection scale.
* `StepFrame.IsFor.trivialPair_regular_collection` supplies the numerical bounds
  `regular` and `collection` of `StepFrame.HasTrivialPairData`.

## Implementation notes

The depth estimate is an input so that the same upper bound `K` can be used for
different tori. Under the hypotheses of Core `lem:collection-depth`,
`CollectionRadii.pow_depth_le` gives this estimate for any `K` bounding the depth
constant. The rate and membership of the trivial pair are separate conditions.

## References

* [WL] `prop:large-field-weight`, the normalisation in `eq:constant-difference`.
* Core `def:admissible`, `def:collection`, `lem:collection-depth`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.StepFrame.IsFor

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {Φ : StepFrame C G} {s : StepNumbers} {D : ThresholdData}
  {κ κ₀ Ec θ h K : ℝ}

/-- The second regular family costs at most `|Ec|` at a reference coupling in
`[0, 1]` ([WL] `eq:constant-difference`, Core `def:admissible`). -/
theorem abs_Ec_le (hΦ : Φ.IsFor s κ κ₀ Ec θ h) {j : ℕ} (hj : j ≤ C.k)
    (hg : 0 ≤ s.ĝ j) (hg₁ : s.ĝ j ≤ 1) (hκ₀ : 4 ≤ κ₀) :
    |Φ.c.Ec j| ≤ |Ec| := by
  rw [hΦ.Ec_eq j hj, abs_mul, abs_of_nonneg (Real.rpow_nonneg hg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one hg hg₁ (sub_nonneg.mpr hκ₀))

/-- Counting up to `L^{4D_j}` points per point of the collection scale costs
four powers of the reference coupling ([WL] `eq:constant-difference`, Core
`def:collection`, `lem:collection-depth`). -/
theorem pow_depth_mul_abs_ϱ_le (hΦ : Φ.IsFor s κ κ₀ Ec θ h) {j : ℕ} (hj : j ≤ C.k)
    (hg : 0 < s.ĝ j) (hdepth : (C.L : ℝ) ^ Φ.c.collection.depth C j ≤ K / s.ĝ j) :
    (C.L : ℝ) ^ (4 * Φ.c.collection.depth C j) * |Φ.c.ϱ j| ≤
      K ^ 4 * s.ĝ j ^ (κ₀ - 4) := by
  rw [hΦ.ϱ_eq j hj, abs_of_nonneg (Real.rpow_nonneg hg.le _), mul_comm 4, pow_mul]
  calc
    _ ≤ (K / s.ĝ j) ^ 4 * s.ĝ j ^ κ₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdepth 4)
        (Real.rpow_nonneg hg.le _)
    _ = _ := by rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hg, Real.rpow_ofNat]

/-- The numerical inputs to the comparison at the trivial pair ([WL]
`prop:large-field-weight`, `eq:constant-difference`). The regular bounds hold at
each order. The remainder bounds sum uniformly in the order since `κ₀ - 4 > 2`
(Core `def:admissible`). -/
theorem trivialPair_regular_collection {n : ℕ} (hn : n ≤ C.k)
    (hΦ : Φ.IsFor s κ κ₀ Ec θ h) (hs : s.IsAdmissible D C) (hγ : D.γ ≤ 1) (hκ₀ : 6 < κ₀)
    (hdepth : ∀ j, 1 ≤ j → j ≤ n → (C.L : ℝ) ^ Φ.c.collection.depth C j ≤ K / s.ĝ j) :
    (∀ j : Fin n, |Φ.c.E₀| + |Φ.c.Ec (j + 1)| ≤ |Φ.c.E₀| + |Ec|) ∧
    (∑ j : Fin n, (C.L : ℝ) ^ (4 * Φ.c.collection.depth C (j + 1)) *
      |Φ.c.ϱ (j + 1)|) ≤ K ^ 4 * scaleSum D.cg (κ₀ - 4) := by
  constructor
  · intro j
    have hj : j.val + 1 ≤ C.k := j.isLt.trans_le hn
    exact add_le_add le_rfl (hΦ.abs_Ec_le hj (hs.ĝ_pos _ hj).le
      ((hs.ĝ_le _ hj).trans hγ) (by linarith only [hκ₀]))
  calc
    _ ≤ ∑ j : Fin n, K ^ 4 * s.ĝ (j + 1) ^ (κ₀ - 4) := by
      refine sum_le_sum fun j _ ↦ ?_
      have hj : j.val + 1 ≤ C.k := j.isLt.trans_le hn
      exact hΦ.pow_depth_mul_abs_ϱ_le hj (hs.ĝ_pos _ hj) (hdepth _ (Nat.succ_pos _) j.isLt)
    _ = ∑ j ∈ Icc 1 n, K ^ 4 * s.ĝ j ^ (κ₀ - 4) := by
      refine sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
        (fun _ _ _ _ he ↦ Fin.ext (Nat.succ_injective he)) ?_ fun _ _ ↦ rfl
      intro j hj
      obtain ⟨hj₁, hjn⟩ := mem_Icc.mp hj
      exact ⟨⟨j - 1, by omega⟩, mem_univ _, Nat.sub_add_cancel hj₁⟩
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_rpow_le hγ (by linarith only [hκ₀]) hn)
        (by positivity)

end CoreLean.WilsonLoop.StepFrame.IsFor
