module

public import CoreLean.RetainedBlockSize
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Archimedean

/-!
# The block size `M_*(κ₁)` grows linearly — Core `def:block-size`

Core `def:block-size` (`eq:block-size`) defines `M_*(κ₁)` as the least power of `L` with four
lower bounds, of which only `δ_M M_* ≥ max {2¹⁴ κ₁, 16 log L}` involves `κ₁`.  So `M_*(κ₁)` is at
most `L` times an affine function of `κ₁`: the bound which [WL] `app:conditions` (stage 3) uses
when it takes "the first admissible power of `L` above the lower bounds, hence within a factor `L`
of their maximum".  Upstream defines `M_*(κ₁)` (`BlockSizeData.Mstar`) with the threshold of the
four conditions (`BlockSizeData.threshold`); this file bounds it.  The same growth of the number
`M'(κ)` of Core `thm:fluctuation-integral` is `exists_activityConditions_side_affine`
(`Core/FluctuationConstants.lean`).

## Main statements

* `BlockSizeData.threshold_le_threshold_zero_add`: `T(κ₁) ≤ T(0) + 2¹⁴ κ₁ / δ_M` for `κ₁ ≥ 0`.
* `BlockSizeData.Mstar_le_mul_max_one_threshold`: `M_*(κ₁) ≤ L max {1, T(κ₁)}`.
* `BlockSizeData.Mstar_le_affine`: `M_*(κ₁) ≤ L (max {1, T(0)} + 2¹⁴ κ₁ / δ_M)` for `κ₁ ≥ 0`.

## References

* Core `def:block-size`, `eq:block-size`; [WL] `app:conditions`, stage 3.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedSmallField.BlockSizeData

variable (D : BlockSizeData)

/-- **The threshold of `eq:block-size` is affine in `κ₁`**: `T(κ₁) ≤ T(0) + 2¹⁴ κ₁ / δ_M` for
`κ₁ ≥ 0`, since only the last condition involves `κ₁`. -/
theorem threshold_le_threshold_zero_add {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) :
    D.threshold κ₁ ≤ D.threshold 0 + 2 ^ 14 * κ₁ / D.rates.δM := by
  have hδ := D.rates.δM_pos
  have he : 0 ≤ 2 ^ 14 * κ₁ / D.rates.δM := by positivity
  have hlast : max (2 ^ 14 * κ₁) (16 * Real.log D.L) / D.rates.δM ≤
      max (2 ^ 14 * 0) (16 * Real.log D.L) / D.rates.δM + 2 ^ 14 * κ₁ / D.rates.δM := by
    rw [← add_div]
    gcongr
    rw [mul_zero]
    exact max_le (le_add_of_nonneg_left (le_max_left _ _))
      (le_add_of_le_of_nonneg (le_max_right _ _) (by positivity))
  unfold threshold
  refine max_le (le_add_of_le_of_nonneg (le_max_left _ _) he)
    (max_le (le_add_of_le_of_nonneg ((le_max_left _ _).trans (le_max_right _ _)) he)
      (max_le (le_add_of_le_of_nonneg
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) he)
        (hlast.trans (add_le_add
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) le_rfl))))

/-- **`M_*(κ₁) ≤ L max {1, T(κ₁)}`**: the least power of `L` with the conditions `eq:block-size` is
at most one factor `L` above their threshold. -/
theorem Mstar_le_mul_max_one_threshold (κ₁ : ℝ) :
    (D.Mstar κ₁ : ℝ) ≤ D.L * max 1 (D.threshold κ₁) := by
  have hL : (1 : ℝ) < D.L := by exact_mod_cast (show 1 < D.L by have := D.three_le_L; omega)
  obtain ⟨m, hm, hm'⟩ := exists_le_pow_le_mul (le_max_left 1 (D.threshold κ₁)) hL
  have h := D.Mstar_le (D.condition_of_threshold_le ((le_max_right _ _).trans hm))
  calc (D.Mstar κ₁ : ℝ) ≤ ((D.L ^ m : ℕ) : ℝ) := by exact_mod_cast h
    _ = (D.L : ℝ) ^ m := by push_cast; rfl
    _ ≤ _ := hm'

/-- **`M_*(κ₁)` grows at most linearly in `κ₁`**: `M_*(κ₁) ≤ L (max {1, T(0)} + 2¹⁴ κ₁ / δ_M)` for
`κ₁ ≥ 0` (Core `def:block-size`; [WL] `app:conditions`, stage 3). -/
theorem Mstar_le_affine {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) :
    (D.Mstar κ₁ : ℝ) ≤ D.L * (max 1 (D.threshold 0) + 2 ^ 14 * κ₁ / D.rates.δM) := by
  have hδ := D.rates.δM_pos
  refine (D.Mstar_le_mul_max_one_threshold κ₁).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact max_le (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity))
    ((D.threshold_le_threshold_zero_add hκ₁).trans (add_le_add (le_max_right _ _) le_rfl))

end CoreLean.RetainedSmallField.BlockSizeData
