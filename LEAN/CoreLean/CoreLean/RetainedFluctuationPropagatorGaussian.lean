module

public import CoreLean.RetainedFluctuationPropagatorGauge
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

/-! Normalization and completion of the square for the fluctuation density. -/

namespace CoreLean.WalkLocal

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem quadratic_form_coercive (B : LinearMap.BilinForm ℝ E)
    (hCont : Continuous fun x => B x x) (hPos : ∀ x ≠ 0, 0 < B x x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ B x x := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  let sphere := Metric.sphere (0 : E) 1
  have hUnit {x : E} (hx : x ≠ 0) : (‖x‖⁻¹ : ℝ) • x ∈ sphere := by
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    change dist ((‖x‖⁻¹ : ℝ) • x) 0 = 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  by_cases hs : sphere.Nonempty
  · obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs hCont.continuousOn
    have hu' : ‖u‖ = 1 := by simpa only [sphere, Metric.mem_sphere, dist_zero_right] using hu
    have huz : u ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hu'
      norm_num at hu'
    refine ⟨B u u, hPos u huz, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hl := hm (hUnit hx)
      change B u u ≤ B ((‖x‖⁻¹ : ℝ) • x) ((‖x‖⁻¹ : ℝ) • x) at hl
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hl
      refine (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖)).trans_eq ?_
      field_simp
  · refine ⟨1, by norm_num, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hne
      exact hs ⟨_, hUnit hne⟩
    simp [hx]

variable [MeasurableSpace E] [BorelSpace E]

private theorem quadratic_density_integrable (B : LinearMap.BilinForm ℝ E)
    (hCont : Continuous fun x => B x x) (hPos : ∀ x ≠ 0, 0 < B x x)
    (haar : Measure E) [haar.IsAddHaarMeasure] :
    Integrable (fun x => Real.exp (-(B x x / 2))) haar := by
  obtain ⟨c, hc, hcB⟩ := quadratic_form_coercive B hCont hPos
  let d : ℝ := Module.finrank ℝ E + 1
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hI : Integrable (fun x : E => (1 + ‖x‖) ^ (-d)) haar :=
    integrable_one_add_norm (by dsimp only [d]; linarith)
  refine (hI.const_mul (Real.exp (d^2 / (2 * c)))).mono'
    (Real.continuous_exp.comp ((hCont.div_const 2).neg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hl : Real.log (1 + ‖x‖) ≤ ‖x‖ := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖x‖ by positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_left hl hd
  have hsq : 0 ≤ (c * ‖x‖ - d)^2 / (2 * c) := by positivity
  have he : (c * ‖x‖ - d)^2 / (2 * c) = c * ‖x‖^2 / 2 - d * ‖x‖ + d^2 / (2 * c) := by
    field_simp
    ring
  rw [he] at hsq
  nlinarith [hcB x]

/-- Normalization and the exponential moment of a positive definite
quadratic form for any Lebesgue normalization of the finite-dimensional real space. -/
theorem retainedFluctuation_normalized_gaussian
    (B : LinearMap.BilinForm ℝ E)
    (hSymm : ∀ a b, B a b = B b a)
    (hCont : Continuous fun x => B x x)
    (hPos : ∀ x ≠ 0, 0 < B x x)
    (haar : Measure E) [haar.IsAddHaarMeasure] :
    let density (x : E) := ENNReal.ofReal (Real.exp (-(B x x / 2)))
    let normalizer := ∫⁻ x, density x ∂haar
    let μ := haar.withDensity fun x => density x / normalizer
    IsProbabilityMeasure μ ∧ ∀ w : E,
      (∫ x, Real.exp (B x w) ∂μ) = Real.exp (B w w / 2) := by
  intro density normalizer μ
  let g (x : E) := Real.exp (-(B x x / 2))
  let z := ∫ x, g x ∂haar
  have hg : Continuous g := Real.continuous_exp.comp ((hCont.div_const 2).neg)
  have hInt : Integrable g haar := quadratic_density_integrable B hCont hPos haar
  have hPosZ : 0 < z := integral_exp_pos hInt
  have hZ : normalizer = ENNReal.ofReal z :=
    (ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  have hD (x : E) : density x / normalizer = ENNReal.ofReal (g x / z) := by
    rw [hZ, ENNReal.ofReal_div_of_pos hPosZ]
  have hDmeas : Measurable fun x => density x / normalizer := by
    simp only [hD]
    exact (hg.div_const z).measurable.ennreal_ofReal
  have hTop (x : E) : density x / normalizer < ⊤ := by
    rw [hD]
    exact ENNReal.ofReal_lt_top
  constructor
  · refine ⟨?_⟩
    rw [show μ = haar.withDensity (fun x => density x / normalizer) from rfl,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp only [hD]
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt.div_const z)
      (Filter.Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le hPosZ.le),
      integral_div]
    change ENNReal.ofReal (z / z) = 1
    simp [hPosZ.ne']
  · intro w
    have hShift (x : E) : Real.exp (B x w) * g x = Real.exp (B w w / 2) * g (x - w) := by
      dsimp only [g]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [map_sub, LinearMap.sub_apply, hSymm w x]
      ring
    rw [show μ = haar.withDensity (fun x => density x / normalizer) from rfl,
      integral_withDensity_eq_integral_toReal_smul hDmeas (Filter.Eventually.of_forall hTop)]
    calc
      _ = ∫ x, (Real.exp (B x w) * g x) / z ∂haar := by
        congr 1
        funext x
        have hgz : 0 ≤ g x / z := div_nonneg (Real.exp_pos _).le hPosZ.le
        rw [hD, ENNReal.toReal_ofReal hgz, smul_eq_mul]
        ring
      _ = (∫ x, Real.exp (B w w / 2) * g (x - w) ∂haar) / z := by
        simp_rw [hShift, integral_div]
      _ = _ := by
        rw [integral_const_mul, integral_sub_right_eq_self]
        change Real.exp (B w w / 2) * z / z = _
        field_simp

end

end CoreLean.WalkLocal
