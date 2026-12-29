module

public import CoreLean.WilsonLoop.GaugeGroup.HaarDensity

/-!
# Product Haar integrals in translated exponential coordinates

## Main statements

* `lintegral_pi_haar_eq_setLIntegral_chart` restricts product Haar integration to the
  translated chart containing the support.
* `toReal_lintegral_pi_haar_eq_integral_chart` gives the real integral on the full Lie algebra.
* `integral_mul_prod_haarDensity_smul` rescales the coordinates and normalises the density.
* `integral_mul_prod_haarDensity_eq` also takes a constant out of the exponent.

## Implementation notes

Upstream's `RetainedUnit.lem_haar_density` treats a single bond.
`setLIntegral_pi_image_chartBall` handles the translated product chart. Here we use that
the density vanishes outside the ball and apply Lebesgue scaling in the product space.

## References

* Core, `lem:haar-density`, `prop:box-denominator`, `eq:step-constant`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The product Haar integral of a nonnegative measurable function supported in a product of
right-translated exponential charts is its integral in the coordinates of the charts against the
product of the Haar densities (Core, `lem:haar-density`, `thm:fluctuation-coordinates`(iii),
`prop:box-denominator`). -/
theorem lintegral_pi_haar_eq_setLIntegral_chart (hG : G.LieInput)
    {ι : Type*} [Fintype ι] (a : ι → G.carrier) {f : (ι → G.carrier) → ℝ≥0∞}
    (hf : Measurable f) (hs : Function.support f ⊆ Set.univ.pi
      (fun i ↦ (fun Y ↦ LieSpace.expChart Y * a i) '' chartBall hG)) :
    ∫⁻ v, f v ∂Measure.pi (fun _ ↦ haar G) =
      ∫⁻ B in Set.univ.pi (fun _ ↦ chartBall hG),
        (∏ i, ENNReal.ofReal (haarDensity hG (B i))) * f (LieSpace.expChartAt a B) := by
  rw [← setLIntegral_eq_of_support_subset hs, setLIntegral_pi_image_chartBall hG a hf]

/-- The product Haar integral of a nonnegative Borel function supported in a translated
chart, in real coordinates on the whole Lie algebra (Core, `lem:haar-density`,
`prop:box-denominator`). Both sides read as zero for an infinite integral. -/
theorem toReal_lintegral_pi_haar_eq_integral_chart (hG : G.LieInput)
    {ι : Type*} [Fintype ι] (a : ι → G.carrier) {f : (ι → G.carrier) → ℝ}
    (hf : Measurable f) (hn : ∀ v, 0 ≤ f v)
    (hs : Function.support f ⊆ Set.univ.pi
      (fun i ↦ (fun Y ↦ LieSpace.expChart Y * a i) '' chartBall hG)) :
    (∫⁻ v, ENNReal.ofReal (f v) ∂Measure.pi fun _ ↦ haar G).toReal =
      ∫ B, f (LieSpace.expChartAt a B) * ∏ i, haarDensity hG (B i) := by
  have hσ (B : ι → LieSpace hG) : 0 ≤ ∏ i, haarDensity hG (B i) :=
    prod_nonneg fun _ _ ↦ haarDensity_nonneg hG _
  have hm : Measurable fun B : ι → LieSpace hG ↦ ∏ i, haarDensity hG (B i) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_haarDensity hG).comp (measurable_pi_apply i)
  rw [lintegral_pi_haar_eq_setLIntegral_chart hG a hf.ennreal_ofReal
      ((Function.support_comp_subset ENNReal.ofReal_zero f).trans hs),
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun B ↦ mul_nonneg (hn _) (hσ B))
      ((hf.comp (LieSpace.continuous_expChartAt a).measurable).mul hm).aestronglyMeasurable]
  congr 1
  simp_rw [ENNReal.ofReal_mul (hn _),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ haarDensity_nonneg hG _, mul_comm (ENNReal.ofReal _)]
  refine setLIntegral_eq_of_support_subset fun B hB i _ ↦ ?_
  by_contra hi
  apply hB
  have hz := haarDensity_eq_zero_of_notMem hG hi
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by rw [hz, ENNReal.ofReal_zero])) _

/-- Scaling all the Lie algebra coordinates by `g` contributes `g^{dim 𝔤} σ₀`
per coordinate when the density is normalised at the origin (Core, `lem:haar-density`,
`eq:step-constant`, `prop:box-denominator`). -/
theorem integral_mul_prod_haarDensity_smul (hG : G.LieInput) {ι : Type*} [Fintype ι]
    {g : ℝ} (hg : 0 < g) (f : (ι → LieSpace hG) → ℝ) :
    (∫ B, f B * ∏ b, haarDensity hG (B b)) =
      Real.exp (Fintype.card ι * haarBondConstant hG g) *
        ∫ B, f (g • B) * ∏ b, (haarDensity hG (g • B b) / haarDensityZero hG) := by
  have hscale := Measure.integral_comp_smul_of_nonneg volume
    (fun B : ι → LieSpace hG ↦ f B * ∏ b, haarDensity hG (B b)) g (hR := hg.le)
  rw [Module.finrank_pi_fintype, sum_const, card_univ, eq_inv_smul_iff₀ (pow_pos hg _).ne',
    smul_eq_mul, smul_eq_mul] at hscale
  rw [← hscale, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B ↦ ?_)
  simp only [Pi.smul_apply]
  rw [Real.exp_nat_mul, exp_haarBondConstant hG hg, mul_pow,
    ← pow_mul, Nat.mul_comm, prod_div_distrib, prod_const, card_univ]
  have hσ := (haarDensityZero_pos hG).ne'
  field_simp

/-- Substitute `B = g B̂` in the integral with a product Haar density and extract
`exp(-c)` and the constant `g^{dim 𝔤} σ₀` per coordinate (Core, `prop:box-denominator`,
“The integral”, `eq:step-constant`). This works for any finite set of bonds. -/
theorem integral_mul_prod_haarDensity_eq (hG : G.LieInput) {ι : Type*} [Fintype ι]
    {g : ℝ} (hg : 0 < g) (c : ℝ) (f : (ι → LieSpace hG) → ℝ) :
    (∫ B, f B * ∏ b, haarDensity hG (B b)) =
      Real.exp (-c + Fintype.card ι * haarBondConstant hG g) *
        ∫ B, f (g • B) * Real.exp c *
          ∏ b, (haarDensity hG (g • B b) / haarDensityZero hG) := by
  rw [integral_mul_prod_haarDensity_smul hG hg, Real.exp_add, mul_comm (Real.exp (-c)),
    mul_assoc, ← integral_const_mul (Real.exp (-c))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun B ↦ ?_)
  simp only [Real.exp_neg]
  field_simp

end CoreLean.WilsonLoop
