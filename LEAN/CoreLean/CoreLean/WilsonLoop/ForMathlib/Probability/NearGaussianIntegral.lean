module

public import Mathlib.Probability.Moments.SubGaussian
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.NormSq
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexInvFormBound
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormExp

/-!
# Nearly Gaussian integrals with a cut-off

## Main statements

* `MeasureTheory.log_integral_exp_mono_ae` compares log integrals under an almost everywhere
  bound on the exponents.
* `ProbabilityTheory.integrable_cutoff_mul_exp_neg_half_add` and
  `ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_div_mem_Icc` give integrability
  and two-sided bounds for the ratio to the unperturbed integral.
* `ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_pos` and
  `ProbabilityTheory.abs_log_integral_cutoff_mul_exp_neg_half_add_div_le` give positivity
  and the logarithmic error when the cut-off equals one on a set of positive Gaussian mass.
* `ProbabilityTheory.measureReal_exists_lt_abs_inner_gaussianOfForm_le` bounds the
  probability that any coordinate exceeds a threshold in absolute value.
* `ProbabilityTheory.integral_exp_neg_half_mem_Icc` and
  `ProbabilityTheory.abs_log_integral_exp_neg_half_sub_le` estimate the normalising
  integral and its logarithm from two bounds on the form.

## Implementation notes

The comparison works for any Haar measure on a finite-dimensional real normed space.
For the tail, the exponential moments of `gaussianOfForm` give the sub-Gaussian bound
directly on the dual. No independence of the coordinates is needed. For the size bound
we use the canonical volume and compare with two radial Gaussians.

Upstream's `CoreLean.GaussDet.gauss_coords` evaluates a coordinate integral by a
determinant. Here the two radial integrals suffice and the input is a quadratic form.
`GaussianBlockSpin.measure_abs_gt_le` uses a fixed exponential moment on the line.
Optimising the exponential parameter here gives quadratic decay in the threshold.

## References

* Balaban Core, `prop:box-denominator`, “The integral” in the proof of
  `eq:box-denominator`. The passage from coordinates to the bond norm and the
  smallness conditions on the couplings belong to the application.
-/

@[expose] public section

open MeasureTheory Real Module
open scoped NNReal RealInnerProductSpace

/-- A coercive quadratic form is positive definite, as used for the Hessian in
Core `prop:box-denominator`. -/
theorem QuadraticMap.posDef_of_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : QuadraticForm ℝ E} {κ : ℝ} (hκ : 0 < κ)
    (hl : ∀ x, κ * ‖x‖ ^ 2 ≤ Q x) : Q.PosDef :=
  fun x hx ↦ (mul_pos hκ (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (hl x)

/-- An upper bound on a positive definite form has positive coefficient in
positive dimension, as in Core `prop:box-denominator`. -/
theorem QuadraticMap.PosDef.pos_of_le_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {Q : QuadraticForm ℝ E} (hQ : Q.PosDef)
    {C : ℝ} (hu : ∀ x, Q x ≤ C * ‖x‖ ^ 2) : 0 < C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact pos_of_mul_pos_left ((hQ x hx).trans_le (hu x)) (sq_nonneg _)

/-- Monotonicity of the log of an exponential integral, as used in Core
`prop:box-denominator`. Almost everywhere comparison suffices for any measure. -/
theorem MeasureTheory.log_integral_exp_mono_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ)
    (hg : Integrable (fun x ↦ exp (g x)) μ) (h : f ≤ᵐ[μ] g) :
    log (∫ x, exp (f x) ∂μ) ≤ log (∫ x, exp (g x) ∂μ) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  exact log_le_log (integral_exp_pos hf)
    (integral_mono_ae hf hg (h.mono fun _ hx ↦ exp_le_exp.mpr hx))

namespace ProbabilityTheory

/-- In the comparison of `prop:box-denominator`, the cut-off times the exponential of
the perturbation lies between `exp (-η)` on `A` and `exp η` everywhere. This estimate
of its integral holds under any probability law. -/
theorem integral_cutoff_mul_exp_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k e : Ω → ℝ} {η : ℝ} {A : Set Ω}
    (hk : Measurable k) (he : Measurable e) (hA : MeasurableSet A)
    (hk₀ : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) (hkA : ∀ x ∈ A, k x = 1)
    (hη : ∀ x, k x ≠ 0 → |e x| ≤ η) :
    Integrable (fun x ↦ k x * exp (e x)) μ ∧
      (∫ x, k x * exp (e x) ∂μ) ∈ Set.Icc (exp (-η) * μ.real A) (exp η) := by
  have hnonneg (x : Ω) : 0 ≤ k x * exp (e x) :=
    mul_nonneg (hk₀ x).1 (exp_pos _).le
  have hle (x : Ω) : k x * exp (e x) ≤ exp η := by
    by_cases hx : k x = 0
    · rw [hx, zero_mul]
      exact (exp_pos _).le
    exact (mul_le_of_le_one_left (exp_pos _).le (hk₀ x).2).trans
      (exp_le_exp.mpr (abs_le.mp (hη x hx)).2)
  have hi : Integrable (fun x ↦ k x * exp (e x)) μ :=
    (integrable_const (exp η)).mono_nonneg (hk.mul he.exp).aestronglyMeasurable
      (.of_forall hnonneg) (.of_forall hle)
  refine ⟨hi, ?_, ?_⟩
  · calc
      exp (-η) * μ.real A = ∫ x, A.indicator (fun _ ↦ exp (-η)) x ∂μ := by
        rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
      _ ≤ _ := by
        refine integral_mono ((integrable_const _).indicator hA) hi fun x ↦ ?_
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, hkA x hx, one_mul]
          exact exp_le_exp.mpr (abs_le.mp (hη x ((hkA x hx).trans_ne one_ne_zero))).1
        · rw [Set.indicator_of_notMem hx]
          exact hnonneg x
  · simpa using integral_mono hi (integrable_const (exp η)) hle

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {Q : QuadraticForm ℝ E}

section Cutoff

variable {k e : E → ℝ} {η : ℝ} {A : Set E} (hQ : Q.PosDef)
  (hk : Measurable k) (he : Measurable e) (hA : MeasurableSet A)
  (hk₀ : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) (hkA : ∀ x ∈ A, k x = 1)
  (hη : ∀ x, k x ≠ 0 → |e x| ≤ η)

include hQ hk he hk₀ hη

/-- The perturbed integrand in Core `prop:box-denominator` is integrable even if
the cut-off is nowhere equal to one. Only the error on its support matters. -/
theorem integrable_cutoff_mul_exp_neg_half_add :
    Integrable (fun x ↦ k x * exp (-Q x / 2 + e x)) := by
  have := isProbabilityMeasure_gaussianOfForm hQ
  -- The integrability part of the comparison needs no lower bound on the mass.
  have hi := (integral_cutoff_mul_exp_mem_Icc (gaussianOfForm Q) hk he
    MeasurableSet.empty hk₀ (by simp) hη).1
  rw [gaussianOfForm_def, integrable_tilted_iff
    (integrable_exp_neg_half_of_posDef hQ volume)] at hi
  simpa only [smul_eq_mul, exp_add, mul_left_comm (k _)] using hi

include hA hkA

/-- **The integral** in Core `prop:box-denominator`. After division by the unperturbed
integral, the lower estimate uses only the Gaussian mass of the set where the cut-off
equals one. Both estimates hold also when this mass is zero. -/
theorem integral_cutoff_mul_exp_neg_half_add_div_mem_Icc :
    (∫ x, k x * exp (-Q x / 2 + e x)) / (∫ x, exp (-Q x / 2)) ∈
      Set.Icc (exp (-η) * (gaussianOfForm Q).real A) (exp η) := by
  have := isProbabilityMeasure_gaussianOfForm hQ
  have hb := (integral_cutoff_mul_exp_mem_Icc (gaussianOfForm Q) hk he hA hk₀ hkA hη).2
  rw [integral_gaussianOfForm] at hb
  simpa only [smul_eq_mul, div_mul_eq_mul_div, integral_div, exp_add,
    mul_left_comm (k _)] using hb

/-- Positive Gaussian mass of `A` suffices for strict positivity of the perturbed
integral in Core `prop:box-denominator`. -/
theorem integral_cutoff_mul_exp_neg_half_add_pos (hp : 0 < (gaussianOfForm Q).real A) :
    0 < ∫ x, k x * exp (-Q x / 2 + e x) := by
  have hb := integral_cutoff_mul_exp_neg_half_add_div_mem_Icc hQ hk he hA hk₀ hkA hη
  exact (div_pos_iff_of_pos_right (hQ.integral_exp_neg_half_pos volume)).mp
    ((mul_pos (exp_pos _) hp).trans_le hb.1)

/-- The logarithmic error in Core `prop:box-denominator` before choosing the
couplings. The two contributions are the perturbation and the loss of Gaussian mass. -/
theorem abs_log_integral_cutoff_mul_exp_neg_half_add_div_le
    (hp : 0 < (gaussianOfForm Q).real A) :
    |log ((∫ x, k x * exp (-Q x / 2 + e x)) / (∫ x, exp (-Q x / 2)))| ≤
      η - log ((gaussianOfForm Q).real A) := by
  have := isProbabilityMeasure_gaussianOfForm hQ
  have hb := integral_cutoff_mul_exp_neg_half_add_div_mem_Icc hQ hk he hA hk₀ hkA hη
  have hpos := integral_cutoff_mul_exp_neg_half_add_pos hQ hk he hA hk₀ hkA hη hp
  have hr := div_pos hpos (hQ.integral_exp_neg_half_pos volume)
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [le_log_iff_exp_le hr, neg_sub, sub_eq_add_neg, exp_add, exp_log hp, mul_comm]
    exact hb.1
  · exact ((log_le_iff_le_exp hr).mpr hb.2).trans
      (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (log_nonpos hp.le measureReal_le_one)))

end Cutoff

/-- The exponential moments of a linear functional under the Gaussian in
`prop:box-denominator`. The quadratic coefficient is half the inverse form on the dual. -/
theorem mgf_gaussianOfForm (hQ : Q.PosDef) (ℓ : StrongDual ℝ E) (s : ℝ) :
    mgf ℓ (gaussianOfForm Q) s = exp (Q.invBilinDual ℓ ℓ * s ^ 2 / 2) := by
  rw [mgf, gaussianOfForm_def, integral_exp_tilted]
  change (∫ x, exp (-Q x / 2 + (s • ℓ) x)) / (∫ x, exp (-Q x / 2)) = _
  rw [hQ.integral_exp_neg_half_add volume, mul_div_cancel_right₀ _
    (hQ.integral_exp_neg_half_pos volume).ne', map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul]
  congr 1
  ring

/-- Any upper bound on the variance of a linear functional gives a sub-Gaussian
parameter for it under the Gaussian of `prop:box-denominator`. -/
theorem hasSubgaussianMGF_gaussianOfForm (hQ : Q.PosDef) (ℓ : StrongDual ℝ E)
    {c : ℝ≥0} (hc : Q.invBilinDual ℓ ℓ ≤ c) :
    HasSubgaussianMGF ℓ c (gaussianOfForm Q) := by
  constructor
  · intro s
    apply Integrable.of_integral_ne_zero
    exact (mgf_gaussianOfForm hQ ℓ s).trans_ne (exp_pos _).ne'
  · intro s
    rw [mgf_gaussianOfForm hQ]
    gcongr

end NormedSpace

/-- The two-sided tail estimate used in Core `prop:box-denominator`, for any
sub-Gaussian random variable. -/
theorem HasSubgaussianMGF.measure_abs_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ |X x|} ≤ 2 * exp (-t ^ 2 / (2 * c)) := by
  have heq : {x | t ≤ |X x|} = {x | t ≤ X x} ∪ {x | t ≤ (-X) x} := by
    ext x
    simp [le_abs]
  rw [heq, two_mul]
  exact (measureReal_union_le _ _).trans
    (add_le_add (h.measure_ge_le ht) (h.neg.measure_ge_le ht))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E} {κ C : ℝ}

/-- **The Gaussian tail of the coordinates** in Core `prop:box-denominator`.
Each coordinate has variance at most `κ⁻¹` in any orthonormal basis. -/
theorem measureReal_exists_lt_abs_inner_gaussianOfForm_le
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hκ : 0 < κ) (hl : ∀ x, κ * ‖x‖ ^ 2 ≤ Q x) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianOfForm Q).real {x | ∃ i, t < |⟪b i, x⟫|} ≤
      2 * Fintype.card ι * exp (-κ * t ^ 2 / 2) := by
  have hQ := QuadraticMap.posDef_of_mul_norm_sq_le hκ hl
  have := isProbabilityMeasure_gaussianOfForm hQ
  let c : ℝ≥0 := ⟨κ⁻¹, by positivity⟩
  let ℓ (i : ι) := InnerProductSpace.toDual ℝ E (b i)
  have hvar (i : ι) : Q.invBilinDual (ℓ i) (ℓ i) ≤ c := by
    refine (hQ.invBilinDual_apply_self_le hκ hl (ℓ i)).trans_eq ?_
    change ‖ℓ i‖ ^ 2 / κ = κ⁻¹
    simp [ℓ, b.orthonormal.norm_eq_one, one_div]
  calc
    _ ≤ (gaussianOfForm Q).real (⋃ i, {x | t ≤ |ℓ i x|}) := by
      refine measureReal_mono ?_
      rintro x ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
    _ ≤ ∑ i, (gaussianOfForm Q).real {x | t ≤ |ℓ i x|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * exp (-t ^ 2 / (2 * c)) :=
      Finset.sum_le_sum fun i _ ↦
        (hasSubgaussianMGF_gaussianOfForm hQ (ℓ i) (hvar i)).measure_abs_ge_le ht
    _ = _ := by
      have h : -t ^ 2 / (2 * (c : ℝ)) = -κ * t ^ 2 / 2 := by
        change -t ^ 2 / (2 * κ⁻¹) = _
        rw [← div_div, div_inv_eq_mul]
        ring
      rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- **The size of the Gaussian integral** in Core `prop:box-denominator`.
Comparison with radial Gaussians gives an interval for the integral itself.
In dimension zero both endpoints are one for every upper bound `C`. -/
theorem integral_exp_neg_half_mem_Icc [MeasurableSpace E] [BorelSpace E]
    (hκ : 0 < κ) (hl : ∀ x, κ * ‖x‖ ^ 2 ≤ Q x) (hu : ∀ x, Q x ≤ C * ‖x‖ ^ 2) :
    (∫ x, exp (-Q x / 2)) ∈ Set.Icc
      ((2 * π / C) ^ ((finrank ℝ E : ℝ) / 2)) ((2 * π / κ) ^ ((finrank ℝ E : ℝ) / 2)) := by
  have hQ := QuadraticMap.posDef_of_mul_norm_sq_le hκ hl
  have hrad {a : ℝ} (ha : 0 < a) :
      (∫ x : E, exp (-(a / 2) * ‖x‖ ^ 2)) = (2 * π / a) ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
      show π / (a / 2) = 2 * π / a by ring]
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hz (x : E) : -Q x / 2 = -(κ / 2) * ‖x‖ ^ 2 := by
      simp [Subsingleton.elim x 0]
    simp_rw [hz, hrad hκ]
    simp [finrank_zero_of_subsingleton]
  have hC := hQ.pos_of_le_mul_norm_sq hu
  have hpos {a : ℝ} (ha : 0 < a) : 0 < ∫ x : E, exp (-(a / 2) * ‖x‖ ^ 2) := by
    rw [hrad ha]
    positivity
  have hi := integrable_exp_neg_half_of_posDef hQ volume
  have hp := hQ.integral_exp_neg_half_pos volume
  rw [← hrad hC, ← hrad hκ]
  refine ⟨(log_le_log_iff (hpos hC) hp).mp ?_, (log_le_log_iff hp (hpos hκ)).mp ?_⟩
  · exact log_integral_exp_mono_ae
      (GaussianFourier.integrable_rexp_neg_mul_sq_norm (by positivity)) hi
      (.of_forall fun x ↦ by linarith [hu x])
  · exact log_integral_exp_mono_ae hi
      (GaussianFourier.integrable_rexp_neg_mul_sq_norm (by positivity))
      (.of_forall fun x ↦ by linarith [hl x])

/-- **The logarithm of the Gaussian integral** in Core `prop:box-denominator`,
relative to the standard Gaussian integral for the inner product volume. -/
theorem abs_log_integral_exp_neg_half_sub_le [MeasurableSpace E] [BorelSpace E]
    (hκ : 0 < κ) (hl : ∀ x, κ * ‖x‖ ^ 2 ≤ Q x) (hu : ∀ x, Q x ≤ C * ‖x‖ ^ 2) :
    |log (∫ x, exp (-Q x / 2)) - (finrank ℝ E : ℝ) / 2 * log (2 * π)| ≤
      (finrank ℝ E : ℝ) / 2 * max |log κ| |log C| := by
  have hb := integral_exp_neg_half_mem_Icc hκ hl hu
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h1 : (∫ x, exp (-Q x / 2)) = 1 := by
      simpa [finrank_zero_of_subsingleton] using hb
    simp [h1, finrank_zero_of_subsingleton]
  have hC := (QuadraticMap.posDef_of_mul_norm_sq_le hκ hl).pos_of_le_mul_norm_sq hu
  set s := (finrank ℝ E : ℝ) / 2
  have hs : 0 ≤ s := by positivity
  have hpos : 0 < (2 * π / C) ^ s := by positivity
  have hlow := log_le_log hpos hb.1
  have hhigh := log_le_log (hpos.trans_le hb.1) hb.2
  rw [log_rpow (by positivity), log_div (by positivity) hC.ne'] at hlow
  rw [log_rpow (by positivity), log_div (by positivity) hκ.ne'] at hhigh
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hlow, mul_le_mul_of_nonneg_left
      ((le_abs_self (log C)).trans (le_max_right |log κ| _)) hs]
  · linarith only [hhigh, mul_le_mul_of_nonneg_left
      ((neg_le_abs (log κ)).trans (le_max_left _ |log C|)) hs]

end ProbabilityTheory
