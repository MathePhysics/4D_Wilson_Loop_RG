module

public import CoreLean.WilsonLoop.Proof.MarkedPrefixIntegral

/-!
# Sum of the shell integrals over the marked stages

## Main statement

`MinimiserConstants.IsStageNumbers.lintegral_sum_stageLogPeak_old_le` bounds the contribution
of the sharp stage tests to the volume estimate in the proof of Supplement `eq:excess-tests`,
for prescribed measurable weights in the old Haar variables.

## Implementation notes

Apply the change of variables only through the mark in each summand. Enlarge the resulting
numerical product to all stages, keeping the number of possible maximisers at the marked stage
as the coefficient. Summing these coefficients counts each stage once.

## References

* Supplement `eq:excess-tests`, `eq:stage-jac`, `eq:stage-iteration`.
* Core `lem:stage-coordinates`, `eq:stage-jacobian`, `lem:component-cost`.
-/

public section

open Finset MeasureTheory Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants

open GaugeGroup Label Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "j₀" => (P.oldOrder n)
local notation "Vk[" V "," k "]" => (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k)
local notation "B[" k "]" => (8 * (100 ^ 4 * (C.L * (C.M * C.R (k + 1))) ^ 4) : ℕ)

/-- **Sum over the marked stages in the old Haar variables** (Supplement, the volume estimate
in the proof of `eq:excess-tests`). For each mark `j = j₀ + m < n`, assume a measurable weight
`f m ≤ 1` supported where the soft tests through the mark are nonzero, the successive data
agree with the exterior datum `V₀` on the bonds read at those stages, and the largest logarithm
at the mark lies in `[δ j, δ j + η]`. The supporting datum may depend on the point and the mark.
No test after the mark is required.

The support and threshold bounds are assumed here (expected from the displacement and prefix
argument of `eq:excess-tests`). The sum costs `dim 𝔤 * (η / δ₀)` times the total bound on the
number of coordinates and a constant per coordinate. This is before the relative weights,
the gauge averages and the conversion to the scale-dependent exponential. -/
theorem IsStageNumbers.lintegral_sum_stageLogPeak_old_le
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (V₀ : Data G C.toScales)
    (δ : ℕ → ℝ) (δ₀ η : ℝ) (hδ₀ : 0 < δ₀) (hη : 0 ≤ η)
    (hδ : ∀ j ∈ Ico j₀ n, δ₀ ≤ δ j ∧ δ j + η ≤ fluctCoordRadius 𝔫.cubeTest.r C.L)
    (f : ℕ → ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG j₀ → ℝ≥0∞)
    (hf : ∀ m, ∀ hm : j₀ + m < n, Measurable (f m) ∧ (∀ z, f m z ≤ 1) ∧
      ∀ z, f m z ≠ 0 → ∃ V : Data G C.toScales,
        z ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG j₀ V ∧
        (∀ k ≤ m, ∀ hk : j₀ + k < n,
          Set.EqOn V₀.toBond Vk[V,k].toBond (hX.stageDataReadBonds hL k hk) ∧
          hX.stageFactor hL 𝔫 k hk Vk[V,k] ≠ 0 ∧ hX.stageDeviationTest hL 𝔫 k hk Vk[V,k] ≠ 0) ∧
        hX.stageLogPeak hL 𝔫 m hm Vk[V,m] ∈ Set.Icc (δ (j₀ + m)) (δ (j₀ + m) + η)) :
    (∫⁻ z, (∑ m ∈ range (n - j₀), f m z)
      ∂(ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG j₀)) ≤
      ENNReal.ofReal (((∑ k ∈ Ico j₀ n, B[k] : ℕ) : ℝ) *
        (finrank ℝ (LieSpace 𝔫.cubeTest.hG) : ℝ) * (η / δ₀)) *
      ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^
        (∑ k ∈ Ico j₀ n, B[k]) := by
  have hmark : ∀ m ∈ range (n - j₀), j₀ + m < n := by
    intro m hm
    rw [mem_range] at hm
    omega
  rw [lintegral_finsetSum _ fun m hm ↦ (hf m (hmark m hm)).1]
  -- Distribute only the count of possible maximisers, keeping the same volume bound for all marks.
  conv_rhs =>
    lhs
    rw [sum_Ico_eq_sum_range, Nat.cast_sum, sum_mul, sum_mul,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  rw [sum_mul]
  refine sum_le_sum fun m hm ↦ ?_
  have hj := hmark m hm
  have hlo : j₀ ≤ j₀ + m := Nat.le_add_right _ _
  obtain ⟨hmin, hrad⟩ := hδ _ (mem_Ico.2 ⟨hlo, hj⟩)
  have hpos := hδ₀.trans_le hmin
  obtain ⟨hmeas, hle, hsupp⟩ := hf m hj
  refine (hN.lintegral_stageLogPeak_old_le hc hX hL V₀ m hj _ η hpos hη hrad (f m)
    hmeas hle hsupp).trans (mul_le_mul' ?_ ?_)
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ (div_le_div_of_nonneg_left hη hδ₀ hmin)
      (div_nonneg hη hpos.le) (by positivity))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hX.card_stageStarBonds_le hlo hj))
      (Nat.cast_nonneg _)
  · rw [prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr (one_le_stageBondConst _ _ _))
      (sum_le_sum_of_subset (Ico_subset_Ico_right hj))

end CoreLean.WilsonLoop.MinimiserConstants
