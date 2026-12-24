module

public import CoreLean.SquareRootIntegral

@[expose] public section

/-!
# `lem:square-root-walks`: the two integrals of an eigenvalue

The large `x` are substituted by `s = 1/x`: `∫_γ^∞ x^{-1/2}(x + λ)^{-1} dx = ∫_0^{1/γ} s^{-1/2}(1 + sλ)^{-1} ds`. For
`λ > 0`, `γ > 0`:
* `integral_small`: `∫_0^γ x^{-1/2}(x + λ)^{-1} dx = 2λ^{-1/2} arctan √(γ/λ)` (antiderivative `2λ^{-1/2} arctan √(x/λ)`);
* `integral_large`: `∫_0^{1/γ} s^{-1/2}(1 + sλ)^{-1} ds = 2λ^{-1/2} arctan √(λ/γ)` (antiderivative
  `2λ^{-1/2} arctan √(sλ)`);
* `inv_sqrt_split`: `π^{-1}(∫_0^γ + ∫_0^{1/γ}) = λ^{-1/2}`, by `arctan a + arctan a^{-1} = π/2`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

noncomputable section

namespace CoreLean
namespace SRScalar

lemma hasDerivAt_H {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    HasDerivAt (fun s => 2 / Real.sqrt l * Real.arctan (Real.sqrt (s * l)))
      (1 / (Real.sqrt s * (1 + s * l))) s := by
  have hsl : 0 < s * l := mul_pos hs hl
  have h1 : HasDerivAt (fun s => s * l) l s := by simpa using (hasDerivAt_id s).mul_const l
  have h2 : HasDerivAt (fun s => Real.sqrt (s * l)) (l / (2 * Real.sqrt (s * l))) s :=
    (Real.hasDerivAt_sqrt hsl.ne').comp s h1 |>.congr_deriv (by field_simp)
  have h3 := (Real.hasDerivAt_arctan (Real.sqrt (s * l))).comp s h2
  have h4 := h3.const_mul (2 / Real.sqrt l)
  refine h4.congr_deriv ?_
  have hss : Real.sqrt (s * l) = Real.sqrt s * Real.sqrt l := Real.sqrt_mul hs.le l
  have hsq : Real.sqrt (s * l) ^ 2 = s * l := Real.sq_sqrt hsl.le
  have hsx : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hsl' : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hll : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  rw [hsq, hss]
  field_simp
  exact hll.symm

/-- `x ↦ x^{-1/2}(x + λ)^{-1}` is integrable on `[0, a]`. -/
lemma intervalIntegrable_small {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    IntervalIntegrable (fun x => 1 / (Real.sqrt x * (x + l))) volume 0 a := by
  have hrp : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ)) * l⁻¹) volume 0 a :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_const _
  refine hrp.mono_fun' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
    intro x hx
    rw [uIoc_of_le ha] at hx
    have : 0 < x := hx.1
    exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.mul (continuousAt_id.add continuousAt_const))
      (show Real.sqrt x * (x + l) ≠ 0 from (mul_pos (Real.sqrt_pos.2 this) (by linarith)).ne'))
      |>.continuousWithinAt
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le ha] at hx
    have hx0 : 0 < x := hx.1
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
    rw [mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hl (by linarith)) (inv_nonneg.2 hsx.le)

/-- `s ↦ s^{-1/2}(1 + sλ)^{-1}` is integrable on `[0, a]`. -/
lemma intervalIntegrable_large {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    IntervalIntegrable (fun s => 1 / (Real.sqrt s * (1 + s * l))) volume 0 a := by
  have hrp : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine hrp.mono_fun' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
    intro x hx
    rw [uIoc_of_le ha] at hx
    have : 0 < x := hx.1
    exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.mul
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
      (show Real.sqrt x * (1 + x * l) ≠ 0 from (mul_pos (Real.sqrt_pos.2 this) (by nlinarith)).ne'))
      |>.continuousWithinAt
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le ha] at hx
    have hx0 : 0 < x := hx.1
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div, mul_inv]
    calc (Real.sqrt x)⁻¹ * (1 + x * l)⁻¹ ≤ (Real.sqrt x)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith)) (inv_nonneg.2 hsx.le)
      _ = (Real.sqrt x)⁻¹ := mul_one _

/-- **`∫_0^γ x^{-1/2}(x + λ)^{-1} dx = 2λ^{-1/2} arctan √(γ/λ)`.** -/
theorem integral_small {l γ : ℝ} (hl : 0 < l) (hγ : 0 ≤ γ) :
    ∫ x in (0 : ℝ)..γ, 1 / (Real.sqrt x * (x + l)) = 2 / Real.sqrt l * Real.arctan (Real.sqrt (γ / l)) := by
  have hF : ContinuousOn (fun x => 2 / Real.sqrt l * Real.arctan (Real.sqrt (x / l))) (Icc 0 γ) :=
    (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.comp
      (continuous_id.div_const l)))).continuousOn
  rw [integral_eq_sub_of_hasDerivAt_of_le hγ hF (fun x hx => SquareRootIntegral.hasDerivAt_F hl hx.1)
    (intervalIntegrable_small hl hγ)]
  simp

/-- **`∫_0^{a} s^{-1/2}(1 + sλ)^{-1} ds = 2λ^{-1/2} arctan √(aλ)`.** -/
theorem integral_large {l a : ℝ} (hl : 0 < l) (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..a, 1 / (Real.sqrt s * (1 + s * l)) = 2 / Real.sqrt l * Real.arctan (Real.sqrt (a * l)) := by
  have hH : ContinuousOn (fun s => 2 / Real.sqrt l * Real.arctan (Real.sqrt (s * l))) (Icc 0 a) :=
    (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.comp
      (continuous_id.mul continuous_const)))).continuousOn
  rw [integral_eq_sub_of_hasDerivAt_of_le ha hH (fun s hs => hasDerivAt_H hl hs.1)
    (intervalIntegrable_large hl ha)]
  simp

/-- **The split integral of the square root**: `π^{-1}(∫_0^γ x^{-1/2}(x + λ)^{-1} dx +
∫_0^{1/γ} s^{-1/2}(1 + sλ)^{-1} ds) = λ^{-1/2}`. -/
theorem inv_sqrt_split {l γ : ℝ} (hl : 0 < l) (hγ : 0 < γ) :
    Real.pi⁻¹ * ((∫ x in (0 : ℝ)..γ, 1 / (Real.sqrt x * (x + l))) +
      ∫ s in (0 : ℝ)..(1 / γ), 1 / (Real.sqrt s * (1 + s * l))) = 1 / Real.sqrt l := by
  rw [integral_small hl hγ.le, integral_large hl (by positivity)]
  have ha : 0 < Real.sqrt (γ / l) := Real.sqrt_pos.2 (div_pos hγ hl)
  have hinv : Real.sqrt (1 / γ * l) = (Real.sqrt (γ / l))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]; congr 1; field_simp
  rw [hinv, Real.arctan_inv_of_pos ha]
  have hpi := Real.pi_pos
  field_simp
  ring

end SRScalar
end CoreLean

end
