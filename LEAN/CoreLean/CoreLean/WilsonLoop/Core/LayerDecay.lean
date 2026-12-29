module

public import CoreLean.RetainedBlockSize

/-!
# The factor `ω_M` of the decay from layer to layer

Core (`BALABAN_CORE.tex`) `eq:parameter-step-field`: the field with parameters decays from layer to
layer by the factor `ω_M = e^{-(27/2) δ₅ M}`, the weight `e^{-½ δ₅ d}` of `eq:parameter-decay`
at the weighted distance `27 M` of two layers (`lem:distance`(ii), separation `R = 27`).  On a
sequence with a separation `R ≥ 27` the distance of two layers is `R M ≥ 27 M`, and the factor
`e^{-½ δ₅ R M}` is at most `ω_M`.  `def:block-size` makes `ω_M` small against powers of `L`:
`L³ ω_M ≤ 1` (`lem:step-field-pairs`) and `L⁴ ω_M ≤ ½` (`prop:weighted-potentials`, the proof of
`prop:local-terms` at Core l. 11650).

## Main statements

* `exp_neg_half_mul_cast_mul_le`: `e^{-½ δ R M} ≤ e^{-(27/2) δ M}` for `R ≥ 27`.
* `RetainedSmallField.BlockSizeData.pow_eight_mul_exp_neg_le`: `L⁸ ω_M ≤ 1` for a block size of
  `def:block-size` and a rate `δ ≥ δ_M`;
  `pow_three_mul_exp_neg_le`, `pow_four_mul_exp_neg_le`: `L³ ω_M ≤ 1` and `L⁴ ω_M ≤ ½`.

## Implementation notes

The factor is written out, `Real.exp (-(27 / 2 * δ * M))`, as in upstream's statements of
`lem:step-field` (`CoreLean.LAIII26`, `CoreLean.LAIII31`), with the rate `δ` as an argument: in the
Core it is `δ₅` of `prop:parameter-field`, and `δ_M ≤ 2⁻²⁰ δ₅` (`BlockSizeRates.δM`).

## References

* Core `eq:parameter-step-field`, `def:block-size`, `eq:block-size`, `lem:step-field-pairs`,
  `prop:weighted-potentials`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The decay of two layers at a separation `R ≥ 27` is at most `ω_M`** (Core
`eq:parameter-step-field`, `def:step-setting`): `e^{-½ δ R M} ≤ e^{-(27/2) δ M}` for `δ ≥ 0`. -/
theorem exp_neg_half_mul_cast_mul_le {δ : ℝ} (hδ : 0 ≤ δ) {R : ℕ} (hR : 27 ≤ R) (M : ℕ) :
    Real.exp (-(1 / 2 * δ * ((R * M : ℕ) : ℝ))) ≤ Real.exp (-(27 / 2 * δ * (M : ℝ))) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h27 : 27 * (M : ℝ) ≤ ((R * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right M hR
  have h := mul_le_mul_of_nonneg_left h27 (by positivity : 0 ≤ δ / 2)
  linarith only [h]

end CoreLean.WilsonLoop

namespace CoreLean.RetainedSmallField.BlockSizeData

variable (B : BlockSizeData) {κ₁ δ : ℝ} {M : ℕ}

/-- **`L⁸ ω_M ≤ 1`** (Core `def:block-size`): for a block size `M` of `def:block-size` and a rate
`δ ≥ δ_M`, `δ M ≥ δ_M M ≥ 16 log L` (`eq:block-size`), so `(27/2) δ M ≥ 8 log L`. -/
theorem pow_eight_mul_exp_neg_le (hM : B.IsBlockSize κ₁ M) (hδ : B.rates.δM ≤ δ) :
    (B.L : ℝ) ^ 8 * Real.exp (-(27 / 2 * δ * (M : ℝ))) ≤ 1 := by
  have h₄ := (B.blockSize_condition hM).2.2.2
  have hL : (0 : ℝ) < B.L := by exact_mod_cast (show 0 < B.L by have := B.three_le_L; omega)
  have hlog : 0 ≤ Real.log B.L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B.L by
    have := B.three_le_L; omega))
  have hδM : B.rates.δM * M ≤ δ * M := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg M)
  have h8 : 8 * Real.log B.L ≤ 27 / 2 * δ * M := by
    have := (le_max_right _ _).trans h₄
    linarith only [this, hδM, hlog]
  rw [← Real.exp_log (pow_pos hL 8), ← Real.exp_add, Real.log_pow]
  exact Real.exp_le_one_iff.2 (by push_cast; linarith only [h8])

/-- **`L³ ω_M ≤ 1`** (Core `def:block-size`; the hypothesis of `lem:step-field-pairs`): with
`layerOmega_le_of_isBlockSize` it supplies the hypothesis `hLω` of `Label.boundarySetting`. -/
theorem pow_three_mul_exp_neg_le (hM : B.IsBlockSize κ₁ M) (hδ : B.rates.δM ≤ δ) :
    (B.L : ℝ) ^ 3 * Real.exp (-(27 / 2 * δ * (M : ℝ))) ≤ 1 := by
  have h := B.pow_eight_mul_exp_neg_le hM hδ
  have hL : (1 : ℝ) ≤ B.L := by exact_mod_cast (show 1 ≤ B.L by have := B.three_le_L; omega)
  have h5 : (B.L : ℝ) ^ 3 ≤ (B.L : ℝ) ^ 8 := pow_le_pow_right₀ hL (by norm_num)
  exact (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans h

/-- **`L⁴ ω_M ≤ ½`** (Core `def:block-size`; the hypothesis of `prop:weighted-potentials` and the
proof of `prop:local-terms`, Core l. 11650): `L⁴ ω_M ≤ L⁻⁴ ≤ 3⁻⁴`.  With
`layerOmega_le_of_isBlockSize` it gives the bound of the layer factor next to the hypothesis `hLω`
of `Label.boundarySetting`. -/
theorem pow_four_mul_exp_neg_le (hM : B.IsBlockSize κ₁ M) (hδ : B.rates.δM ≤ δ) :
    (B.L : ℝ) ^ 4 * Real.exp (-(27 / 2 * δ * (M : ℝ))) ≤ 1 / 2 := by
  have h := B.pow_eight_mul_exp_neg_le hM hδ
  have hL : (3 : ℝ) ≤ B.L := by exact_mod_cast B.three_le_L
  have h81 : (81 : ℝ) ≤ (B.L : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hL 4
    norm_num at this
    exact this
  have hω := (Real.exp_pos (-(27 / 2 * δ * (M : ℝ)))).le
  have e : (B.L : ℝ) ^ 8 * Real.exp (-(27 / 2 * δ * (M : ℝ))) =
      (B.L : ℝ) ^ 4 * ((B.L : ℝ) ^ 4 * Real.exp (-(27 / 2 * δ * (M : ℝ)))) := by ring
  rw [e] at h
  have h0 : 0 ≤ (B.L : ℝ) ^ 4 * Real.exp (-(27 / 2 * δ * (M : ℝ))) := by positivity
  nlinarith only [h, h81, h0]

end CoreLean.RetainedSmallField.BlockSizeData

end
