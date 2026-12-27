module

public import CoreLean.RetainedBlockSize
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Archimedean
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpPolynomial

/-!
# The block sizes `M_*(κ₁)` and `M'(κ)` grow linearly — Core `def:block-size`,
`thm:fluctuation-integral`

Core `def:block-size` (`eq:block-size`) defines `M_*(κ₁)` as the least power of `L` with four
lower bounds, of which only `δ_M M_* ≥ max {2¹⁴ κ₁, 16 log L}` involves `κ₁`.  So `M_*(κ₁)` is at
most `L` times an affine function of `κ₁`: the bound which [WL] `app:conditions` (stage 3) uses
when it takes "the first admissible power of `L` above the lower bounds, hence within a factor `L`
of their maximum".  Upstream defines `M_*(κ₁)` (`BlockSizeData.Mstar`) with the threshold of the
four conditions (`BlockSizeData.threshold`); this file bounds it.

The proof of Core `thm:fluctuation-integral` ("The numbers", `BALABAN_CORE.tex` l. 12361) defines
`M'(κ)` as the least power of `L` with `M ≥ 4 / c_A`, `δ_I M ≥ 2¹⁷ (4κ + 1)` and
`C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴`; upstream gives it as an existential number after `κ`
(`WalkFamilies.exists_blockThr`).  The conditions hold for `M ≥ K (1 + κ)`, `K` chosen before `κ`.

## Main statements

* `BlockSizeData.threshold_le_threshold_zero_add`: `T(κ₁) ≤ T(0) + 2¹⁴ κ₁ / δ_M` for `κ₁ ≥ 0`.
* `BlockSizeData.Mstar_le_mul_max_one_threshold`: `M_*(κ₁) ≤ L max {1, T(κ₁)}`.
* `BlockSizeData.Mstar_le_affine`: `M_*(κ₁) ≤ L (max {1, T(0)} + 2¹⁴ κ₁ / δ_M)` for `κ₁ ≥ 0`.
* `WalkFamilies.exists_blockThr_affine`: the conditions of `M'(κ)` hold for `M ≥ K (1 + κ)`.

## References

* Core `def:block-size`, `eq:block-size`; `thm:fluctuation-integral` and its proof ("The
  numbers"); [WL] `app:conditions`, stage 3.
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

namespace CoreLean.WalkFamilies

/-- **The block size `M'(κ)` grows linearly in `κ`** (Core, the proof of
`thm:fluctuation-integral`, "The numbers"): upstream's `exists_blockThr` with a threshold
`K (1 + κ)`, `K` chosen before `κ`.  For `c_A, δ > 0` and every `C_A` there is `K > 0` such that
every `M ≥ K (1 + κ)`, `κ ≥ 0`, satisfies `2¹⁷ (4κ + 1) ≤ δ M` and
`C_A e^{32 (4κ + 1)} e^{-c_A M} ≤ c_A M⁻⁴` (`Real.exists_mul_pow_mul_exp_neg_le_exp_neg`). -/
theorem exists_blockThr_affine {cA δ : ℝ} (hcA : 0 < cA) (hδ : 0 < δ) (CA : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃κ : ℝ⦄, 0 ≤ κ → ∀ ⦃M : ℝ⦄, K * (1 + κ) ≤ M →
      2 ^ 17 * (4 * κ + 1) ≤ δ * M ∧
        CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * M) ≤ cA * (M ^ (4 : ℕ))⁻¹ := by
  obtain ⟨K, hK, h⟩ := Real.exists_mul_pow_mul_exp_neg_le_exp_neg (CA / cA) 4 hcA
  refine ⟨max (2 ^ 7 * K) (2 ^ 19 / δ), by positivity, fun κ hκ M hM ↦ ⟨?_, ?_⟩⟩
  · have h₁ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hM
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h₁
    linarith
  · have h₁ := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hM
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
    have h₂ := h (by positivity : (0 : ℝ) ≤ 32 * (4 * κ + 1)) hM0.le (by nlinarith)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have e : CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * M) * M ^ 4 =
        cA * Real.exp (32 * (4 * κ + 1)) * (CA / cA * M ^ 4 * Real.exp (-(cA * M))) := by
      field_simp
    rw [e]
    calc _ ≤ cA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-(32 * (4 * κ + 1))) := by gcongr
      _ = cA := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end CoreLean.WalkFamilies
