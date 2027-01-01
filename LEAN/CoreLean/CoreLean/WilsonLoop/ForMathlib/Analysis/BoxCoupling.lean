module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.KFunctional
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Comparing box actions and changing the coupling

## Main statements

* `mul_norm_sub_sq_le_of_strongConvexOn` compares two minimisers without derivatives.
* `norm_log_scaledIntegral_sub_le` controls the logarithm on a coupling interval.
* `scaledGaussianIntegral_bounds` supplies uniform bounds on the complex integral
  and the integral of its modulus, including strict positivity of the real part.
* `interpDist_pair_le_of_change_right` separates the two errors in a pair.

## Implementation notes

The Gaussian comparison uses the zeroth through third radial moments. Bounding the loss
in real part by the absolute phase times the modulus works also for varying Hessians.
The density includes the cutoff and may vary along with the action.

## References

Supplement `prop:two-run-density-operation`, `eq:centred-action`, `eq:box-comparison`
and `eq:interpolation-distance`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

section Minima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- Growth at a constrained minimum in `eq:centred-action`, with any convexity modulus. -/
theorem UniformConvexOn.le_sub_of_isMinOn {φ : ℝ → ℝ} {f : E → ℝ} {x y : E}
    (hf : UniformConvexOn s φ f) (hx : x ∈ s) (hy : y ∈ s) (hmin : IsMinOn f s x) :
    φ ‖x - y‖ ≤ f y - f x := by
  have ht : Tendsto (fun t : ℝ ↦ (1 - t) * φ ‖x - y‖) (𝓝[>] 0) (𝓝 (φ ‖x - y‖)) := by
    simpa using! ((continuous_const.sub continuous_id').mul continuous_const :
      Continuous fun t : ℝ ↦ (1 - t) * φ ‖x - y‖).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t ht₀ ht₁
  have h₀ : 0 < t := ht₀
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht₁)
  have he := sub_add_cancel (1 : ℝ) t
  have h := (hmin (hf.1 hx hy h₁ h₀.le he)).trans (hf.2 hx hy h₁ h₀.le he)
  simp only [smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ h₀
  linarith only [h]

/-- Add the two growth estimates in `eq:centred-action`. A real normed space suffices. -/
theorem mul_norm_sub_sq_le_of_strongConvexOn {ΦA ΦB : E → ℝ} {c : ℝ} {bA bB : E}
    (hA : StrongConvexOn s c ΦA) (hB : StrongConvexOn s c ΦB) (hbA : bA ∈ s) (hbB : bB ∈ s)
    (hminA : IsMinOn ΦA s bA) (hminB : IsMinOn ΦB s bB) :
    c * ‖bA - bB‖ ^ 2 ≤ (ΦA bB - ΦB bB) - (ΦA bA - ΦB bA) := by
  have ha := UniformConvexOn.le_sub_of_isMinOn hA hbA hbB hminA
  have hb := UniformConvexOn.le_sub_of_isMinOn hB hbB hbA hminB
  rw [norm_sub_rev] at hb
  linarith only [ha, hb]

end Minima

section Coupling

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : X → ℂ} {K : ℝ}

/-- Differentiation at fixed field in `eq:box-comparison`. The bound is needed only
almost everywhere for the cutoff measure. -/
theorem hasDerivAt_integral_cexp_neg_mul (hFm : AEStronglyMeasurable F μ)
    (hF : ∀ᵐ x ∂μ, ‖F x‖ ≤ K) (u : ℝ) :
    Integrable (fun x ↦ Complex.exp (-(u * F x))) μ ∧
    HasDerivAt (fun t : ℝ ↦ ∫ x, Complex.exp (-(t * F x)) ∂μ)
      (∫ x, Complex.exp (-(u * F x)) * -F x ∂μ) u := by
  let f (t : ℝ) (x : X) := Complex.exp (-(t * F x))
  let A := Real.exp ((|u| + 1) * K)
  have hm (t : ℝ) : AEStronglyMeasurable (f t) μ :=
    Complex.continuous_exp.comp_aestronglyMeasurable (hFm.const_mul (t : ℂ)).neg
  have hb (x : X) (hx : ‖F x‖ ≤ K) (t : ℝ) (ht : |t| < |u| + 1) : ‖f t x‖ ≤ A := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ht.le hx (norm_nonneg _) (by positivity)
  have hi : Integrable (f u) μ := (integrable_const A).mono' (hm u)
    (hF.mono fun x hx ↦ hb x hx u (lt_add_one _))
  refine ⟨hi, (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := fun t x ↦ f t x * -F x) (s := {t : ℝ | |t| < |u| + 1})
    (continuousAt_id.abs.eventually (gt_mem_nhds (lt_add_one |u|)))
    (.of_forall hm) hi ((hm u).mul hFm.neg) ?_ (integrable_const (A * K)) ?_).2⟩
  · filter_upwards [hF] with x hx t ht
    rw [norm_mul, norm_neg]
    exact mul_le_mul (hb x hx t ht) hx (norm_nonneg _) (Real.exp_pos _).le
  · refine .of_forall fun x t _ ↦ ?_
    simpa only [Complex.ofReal_one, one_mul] using!
      (((hasDerivAt_id' t).ofReal_comp.mul_const (F x)).neg.cexp)

/-- The logarithmic comparison in `eq:box-comparison` needs only a bound on the
ratio of the integral of the modulus to the modulus of the integral. In particular
the action may be unbounded off the support of the cutoff. -/
theorem norm_log_integral_sub_le_of_ae (hFm : AEStronglyMeasurable F μ)
    {A u₀ u₁ : ℝ} (hu : u₀ ≤ u₁) (hF : ∀ᵐ x ∂μ, ‖F x‖ ≤ K)
    (hre : ∀ u ∈ Icc u₀ u₁, 0 < (∫ x, Complex.exp (-(u * F x)) ∂μ).re)
    (hA : ∀ u ∈ Icc u₀ u₁,
      ∫ x, ‖Complex.exp (-(u * F x))‖ ∂μ ≤ A * ‖∫ x, Complex.exp (-(u * F x)) ∂μ‖) :
    ‖Complex.log (∫ x, Complex.exp (-(u₁ * F x)) ∂μ) -
        Complex.log (∫ x, Complex.exp (-(u₀ * F x)) ∂μ)‖ ≤ A * K * (u₁ - u₀) := by
  let f (u : ℝ) (x : X) := Complex.exp (-(u * F x))
  let Z (u : ℝ) := ∫ x, f u x ∂μ
  have hd := hasDerivAt_integral_cexp_neg_mul hFm hF
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u ↦ Complex.log (Z u))
    (f' := fun u ↦ (∫ x, f u x * -F x ∂μ) / Z u)
    (fun u hu ↦ ((hd u).2.clog_real (.inl (hre u hu))).hasDerivWithinAt)
    ?_ u₁ (right_mem_Icc.mpr hu)
  intro u hu'
  have hu' := Ico_subset_Icc_self hu'
  have hZ : 0 < ‖Z u‖ := (hre u hu').trans_le (Complex.re_le_norm _)
  obtain ⟨x, _, hx⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero
    (f := f u) (μ := μ) (norm_pos_iff.mp hZ)).and_eventually hF).exists
  have hK := (norm_nonneg _).trans hx
  rw [norm_div, div_le_iff₀ hZ]
  calc
    _ ≤ ∫ x, ‖f u x‖ * K ∂μ := by
      refine norm_integral_le_of_norm_le ((hd u).1.norm.mul_const K) (hF.mono fun y hy ↦ ?_)
      rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ ≤ A * ‖Z u‖ * K := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hA u hu') hK
    _ = _ := mul_right_comm _ _ _

/-- Change of coupling in `eq:box-comparison`. The common scale in the two integral
bounds cancels in the logarithmic derivative. It suffices to bound the action
almost everywhere for the cutoff measure. -/
theorem norm_log_scaledIntegral_sub_le {m : ℕ} (hFm : AEStronglyMeasurable F μ)
    {C c u₀ u₁ : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u₁) (hc : 0 < c) (hF : ∀ᵐ x ∂μ, ‖F x‖ ≤ K)
    (hre : ∀ u ∈ Icc u₀ u₁, 0 < (∫ x, Complex.exp (-(u * F x)) ∂μ).re)
    (hlow : ∀ u ∈ Icc u₀ u₁, c * u ^ (-(m : ℝ) / 2) ≤ ‖∫ x, Complex.exp (-(u * F x)) ∂μ‖)
    (hup : ∀ u ∈ Icc u₀ u₁, ∫ x, ‖Complex.exp (-(u * F x))‖ ∂μ ≤ C * u ^ (-(m : ℝ) / 2)) :
    ‖Complex.log (∫ x, Complex.exp (-(u₁ * F x)) ∂μ) -
        Complex.log (∫ x, Complex.exp (-(u₀ * F x)) ∂μ)‖ ≤ C / c * K * (u₁ - u₀) := by
  refine norm_log_integral_sub_le_of_ae hFm hu hF hre ?_
  intro u hu'
  have huPos := hu₀.trans_le hu'.1
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((integral_nonneg fun _ ↦ norm_nonneg _).trans (hup u hu')) (by positivity)
  refine (hup u hu').trans ?_
  calc
    _ = C / c * (c * u ^ (-(m : ℝ) / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow u hu') (by positivity)

/-- Restoring a positive constant and the power of the coupling in `eq:box-comparison`
costs at most the logarithmic derivative of the power at the left endpoint. -/
theorem norm_neg_log_rpow_mul_sub_le {z₀ z₁ : ℂ} {u₀ u₁ α p L : ℝ} (hu₀ : 0 < u₀)
    (hu : u₀ ≤ u₁) (hα : 0 < α) (hp : 0 ≤ p) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (h : ‖Complex.log z₁ - Complex.log z₀‖ ≤ L * (u₁ - u₀)) :
    ‖-Complex.log (↑(α * u₁ ^ p) * z₁) - -Complex.log (↑(α * u₀ ^ p) * z₀)‖ ≤
      (p / u₀ + L) * (u₁ - u₀) := by
  have hu₁ := hu₀.trans_le hu
  rw [neg_sub_neg, norm_sub_rev, Complex.log_ofReal_mul (by positivity) hz₁,
    Complex.log_ofReal_mul (by positivity) hz₀, add_sub_add_comm, ← Complex.ofReal_sub,
    Real.log_mul hα.ne' (by positivity), Real.log_mul hα.ne' (by positivity),
    add_sub_add_left_eq_sub, Real.log_rpow hu₁, Real.log_rpow hu₀, ← mul_sub, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h)
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg hp (sub_nonneg.mpr (Real.log_le_log hu₀ hu))), ← Real.log_div hu₁.ne' hu₀.ne']
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu₁ hu₀)) hp).trans_eq ?_
  field_simp

end Coupling

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The radial moments used for `eq:box-comparison`, also for the sup norm. -/
private theorem integrable_norm_pow_mul_gaussian {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k * Real.exp (-a * ‖x‖ ^ 2)) μ := by
  rcases subsingleton_or_nontrivial E with h | h
  · have : Finite E := Finite.of_subsingleton
    have : CompactSpace E := ⟨(finite_univ : (univ : Set E).Finite).isCompact⟩
    simpa only [Subsingleton.elim (α := E) _ 0] using
      (integrable_const (μ := μ) (‖(0 : E)‖ ^ k * Real.exp (-a * ‖(0 : E)‖ ^ 2)))
  apply (integrable_fun_norm_addHaar μ (f := fun r ↦ r ^ k * Real.exp (-a * r ^ 2))).mpr
  simp only [smul_eq_mul, ← mul_assoc, ← pow_add]
  simpa only [Real.rpow_natCast] using
    integrableOn_rpow_mul_exp_neg_mul_sq ha
      (s := ((Module.finrank ℝ E - 1 + k : ℕ) : ℝ)) (by
        exact (neg_lt_zero.mpr one_pos).trans_le (Nat.cast_nonneg _))

/-- Real and imaginary parts of the scaled exponent in `eq:box-comparison`, with
`r = ‖x‖` and `t = √u * r`. -/
private theorem scaled_action_bounds {a b u δ L B r t : ℝ} {z q : ℂ}
    (hu : 0 < u) (hr : 0 ≤ r) (ht : t = Real.sqrt u * r) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδa : δ ≤ a / 4)
    (hL : Real.sqrt u * L ≤ δ) (hB : B ≤ δ * Real.sqrt u) (hBr : B * r ≤ a / 2)
    (hlo : a * r ^ 2 ≤ q.re) (hhi : q.re ≤ b * r ^ 2) (him : |q.im| ≤ δ * r ^ 2)
    (he : ‖z - q‖ ≤ L * r + B * r ^ 3) :
    (-(u * z)).re ≤ 1 + -(a / 4) * t ^ 2 ∧
      (t ≤ 1 → -(b + 2) ≤ (-(u * z)).re) ∧
      |(-(u * z)).im| ≤ δ * (t + t ^ 2 + t ^ 3) := by
  have ht₀ : 0 ≤ t := ht.symm ▸ mul_nonneg (Real.sqrt_nonneg _) hr
  have ht₂ : u * r ^ 2 = t ^ 2 := by rw [ht, mul_pow, Real.sq_sqrt hu.le]
  have hl : u * (L * r) ≤ δ * t := by
    have e : u * (L * r) = Real.sqrt u * L * t := by
      rw [ht, mul_mul_mul_comm, Real.mul_self_sqrt hu.le]
    rw [e]
    exact mul_le_mul_of_nonneg_right hL ht₀
  have hc : u * (B * r ^ 3) = (B * r) * t ^ 2 := by rw [← ht₂]; ring
  have hc' : B * r ≤ δ * t := by
    rw [ht, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB hr
  have he' : u * ‖z - q‖ ≤ δ * t + δ * t ^ 3 := by
    apply (mul_le_mul_of_nonneg_left he hu.le).trans
    rw [mul_add, hc, pow_succ' t 2, ← mul_assoc δ]
    exact add_le_add hl (mul_le_mul_of_nonneg_right hc' (sq_nonneg _))
  have hr' := abs_le.mp (Complex.abs_re_le_norm (z - q))
  simp only [Complex.sub_re] at hr'
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.neg_im, Complex.mul_im, add_zero, abs_neg, abs_mul, abs_of_pos hu]
  refine ⟨?_, ?_, ?_⟩
  · have hlin : δ * t ≤ 1 + a / 4 * t ^ 2 := by
      nlinarith only [hδ₁, mul_le_mul_of_nonneg_left
        (show t ≤ 1 + t ^ 2 by nlinarith [sq_nonneg (t - 1)]) hδ.le,
        mul_le_mul_of_nonneg_right hδa (sq_nonneg t)]
    have hq := mul_le_mul_of_nonneg_left hlo hu.le
    rw [mul_left_comm, ht₂] at hq
    linarith only [hq, mul_le_mul_of_nonneg_left hr'.1 hu.le,
      mul_le_mul_of_nonneg_left he hu.le, hl, hc, hlin,
      mul_le_mul_of_nonneg_right hBr (sq_nonneg t)]
  · intro ht₁
    have hq := mul_le_mul_of_nonneg_left hhi hu.le
    rw [mul_left_comm, ht₂] at hq
    linarith only [hq, mul_le_mul_of_nonneg_left hr'.2 hu.le, he',
      mul_le_of_le_one_right hb (pow_le_one₀ ht₀ ht₁ (n := 2)), hδ₁,
      mul_le_of_le_one_right hδ.le ht₁,
      mul_le_of_le_one_right hδ.le (pow_le_one₀ ht₀ ht₁ (n := 3))]
  · have hi : |z.im| ≤ ‖z - q‖ + δ * r ^ 2 := by
      simpa only [Complex.sub_im, sub_add_cancel] using
        (abs_add_le (z - q).im q.im).trans (add_le_add (Complex.abs_im_le_norm _) him)
    refine (mul_le_mul_of_nonneg_left hi hu.le).trans ?_
    rw [mul_add, mul_left_comm u δ, ht₂]
    linarith only [he']

/-- The phase error in `eq:box-comparison` costs at most the modulus times the
absolute imaginary part of the exponent. -/
private theorem exp_re_ge {z : ℂ} {w A P U : ℝ} (hw : 0 ≤ w) (hl : A ≤ w * ‖Complex.exp z‖)
    (hu : w * ‖Complex.exp z‖ ≤ U) (hp : |z.im| ≤ P) :
    A - P * U ≤ (w • Complex.exp z).re := by
  have hc : 1 - Real.cos z.im ≤ P := by
    refine (le_abs_self _).trans (le_trans ?_ hp)
    simpa using Real.abs_cos_sub_cos_le 0 z.im
  have h := mul_le_mul hc hu (mul_nonneg hw (norm_nonneg _)) ((abs_nonneg _).trans hp)
  rw [Complex.norm_exp] at h hl
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_re]
  linarith only [hl, h]

/-- Integrate pointwise bounds in the scaled variable of `eq:box-comparison`.
The lower bound on the real part may change sign. -/
private theorem integral_bounds_of_smul_bounds {u : ℝ} {w : E → ℝ} {ν : Measure E}
    {f : E → ℂ} {A U : E → ℝ} (hu : 0 < u) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hν : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) (hf : Measurable f)
    (hA : Integrable A μ) (hU : Integrable U μ)
    (h : ∀ x, A (Real.sqrt u • x) ≤ (w x • f x).re ∧ w x * ‖f x‖ ≤ U (Real.sqrt u • x)) :
    (∫ x, A x ∂μ) * u ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ (∫ x, f x ∂ν).re ∧
    (∫ x, ‖f x‖ ∂ν) ≤ (∫ x, U x ∂μ) * u ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  have hs := (Real.sqrt_pos.mpr hu).ne'
  have hscale (g : E → ℝ) : (∫ x, g x ∂μ) * u ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      ∫ x, g (Real.sqrt u • x) ∂μ := by
    rw [Measure.integral_comp_smul_of_nonneg μ g _ (hR := Real.sqrt_nonneg _),
      smul_eq_mul, mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu.le, neg_div,
      Real.rpow_neg hu.le, one_div, inv_mul_eq_div (2 : ℝ)]
  have hn (x : E) : ‖w x • f x‖ = w x * ‖f x‖ := norm_smul_of_nonneg (hw₀ x) _
  have hi : Integrable (fun x ↦ w x • f x) μ :=
    (hU.comp_smul hs).mono' (hw.smul hf).aestronglyMeasurable
      (.of_forall fun x ↦ (hn x).trans_le (h x).2)
  subst ν
  have hfin : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [hscale A, hscale U, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hfin,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal hfin]
  simp_rw [fun x ↦ ENNReal.toReal_ofReal (hw₀ x), smul_eq_mul]
  constructor
  · exact (integral_mono (hA.comp_smul hs) hi.re (fun x ↦ (h x).1)).trans_eq (integral_re hi)
  · exact integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hw₀ x) (norm_nonneg _))
      (hU.comp_smul hs) (.of_forall fun x ↦ (h x).2)

/-- In `eq:box-comparison`, a sufficiently small multiple of the phase error
leaves positive mass. The choice also respects a prescribed coercivity bound. -/
private theorem exists_pos_integral_sub_mul {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {A W : X → ℝ} {r : ℝ} (hr : 0 < r) (hA : Integrable A ν)
    (hW : Integrable W ν) (hpos : 0 < ∫ x, A x ∂ν) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ r ∧ 0 < ∫ x, A x - δ * W x ∂ν := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ δ ≤ 1 ∧ δ ≤ r ∧ δ * (∫ x, W x ∂ν) < ∫ x, A x ∂ν := by
    have ht := (continuous_id'.mul continuous_const :
      Continuous fun t : ℝ ↦ t * ∫ x, W x ∂ν).tendsto 0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
      mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds (by simpa using hpos)))]
      with δ h₀ h₁ h₂ h₃
    exact ⟨h₀, le_of_lt h₁, le_of_lt h₂, h₃⟩
  obtain ⟨δ, hδ, hδ₁, hδr, hδW⟩ := hsmall.exists
  refine ⟨δ, hδ, hδ₁, hδr, ?_⟩
  rw [integral_sub hA (hW.const_mul δ), integral_const_mul]
  exact sub_pos.mpr hδW

/-- Pointwise comparison in `eq:box-comparison` at the scaled variable `y = √u • x`.
The unit ball gives a lower bound for the modulus. The phase error is controlled
on the entire support by the first three moments of the Gaussian majorant. -/
private theorem scaled_gaussian_pointwise_bounds {E : Type*} [NormedAddCommGroup E]
    {a b d D u δ L B ρ w : ℝ} {z q : ℂ}
    {x y : E} (hy : ‖y‖ = Real.sqrt u * ‖x‖) (ha : 0 < a) (hb : 0 ≤ b)
    (hd : 0 < d) (hD : 0 < D) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδa : δ ≤ a / 4)
    (hu : 0 < u) (hL : Real.sqrt u * L ≤ δ) (hB : B ≤ δ * Real.sqrt u) (hρ : B * ρ ≤ a / 2)
    (hw : w ∈ Icc 0 D) (hwd : Real.sqrt u * ‖x‖ ≤ 1 → d ≤ w) (hcut : w ≠ 0 → ‖x‖ ≤ ρ)
    (hQ : w ≠ 0 → a * ‖x‖ ^ 2 ≤ q.re ∧ q.re ≤ b * ‖x‖ ^ 2 ∧
      |q.im| ≤ δ * ‖x‖ ^ 2 ∧ ‖z - q‖ ≤ L * ‖x‖ + B * ‖x‖ ^ 3) :
    (Metric.ball (0 : E) 1).indicator (fun _ ↦ d * Real.exp (-(b + 2))) y -
      δ * ((‖y‖ + ‖y‖ ^ 2 + ‖y‖ ^ 3) * (D * Real.exp 1 * Real.exp (-(a / 4) * ‖y‖ ^ 2))) ≤
        (w • Complex.exp (-(u * z))).re ∧
    w * ‖Complex.exp (-(u * z))‖ ≤ D * Real.exp 1 * Real.exp (-(a / 4) * ‖y‖ ^ 2) := by
  by_cases hx : w = 0
  · have hy' : y ∉ Metric.ball (0 : E) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hy]
      exact fun h ↦ hd.not_ge ((hwd h.le).trans_eq hx)
    rw [hx, zero_smul, Complex.zero_re, zero_mul]
    rw [indicator_of_notMem hy']
    exact ⟨sub_nonpos.mpr (by positivity), by positivity⟩
  obtain ⟨hlo, hhi, him, he⟩ := hQ hx
  have hBr : B * ‖x‖ ≤ a / 2 := by
    rcases le_total 0 B with h | h
    · exact (mul_le_mul_of_nonneg_left (hcut hx) h).trans hρ
    exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans (by positivity)
  obtain ⟨h₁, h₂, h₃⟩ := scaled_action_bounds hu (norm_nonneg _) hy hb hδ hδ₁ hδa
    hL hB hBr hlo hhi him he
  have hub : w * ‖Complex.exp (-(u * z))‖ ≤
      D * Real.exp 1 * Real.exp (-(a / 4) * ‖y‖ ^ 2) := by
    rw [Complex.norm_exp, mul_assoc, ← Real.exp_add]
    exact mul_le_mul hw.2 (Real.exp_le_exp.mpr h₁) (Real.exp_pos _).le hD.le
  refine ⟨?_, hub⟩
  rw [← mul_assoc]
  refine exp_re_ge hw.1 ?_ hub h₃
  by_cases hy' : y ∈ Metric.ball (0 : E) 1
  · rw [indicator_of_mem hy', Complex.norm_exp]
    have ht : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy').le
    exact mul_le_mul (hwd (hy ▸ ht)) (Real.exp_le_exp.mpr (h₂ ht)) (by positivity) hw.1
  rw [indicator_of_notMem hy']
  exact mul_nonneg hw.1 (norm_nonneg _)

/-- The two-sided Gaussian estimate of `eq:box-comparison` for any finite-dimensional
real normed space with Haar measure. In coordinates take `E = Fin m → ℝ` and `μ = volume`.
The weight `w` includes the cutoff. It is bounded below on the ball of radius `1 / √u`.
For the half Hessian form `Q`, only its diagonal bounds enter. The error allows a linear
term of size `L` and a cubic remainder of size `B`. Their scaled coefficients must be small,
and on the support the cubic is absorbed by half the coercivity. All constants are uniform
in these data, including the cutoff radius. -/
theorem scaledGaussianIntegral_bounds {a b d D : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd : 0 < d) (hD : 0 < D) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ {u L B ρ : ℝ} {w : E → ℝ} {F Q : E → ℂ} {ν : Measure E},
      0 < u → Real.sqrt u * L ≤ δ → B ≤ δ * Real.sqrt u → B * ρ ≤ a / 2 →
      Measurable w → Measurable F → ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) →
      (∀ x, w x ∈ Icc 0 D) → (∀ x, Real.sqrt u * ‖x‖ ≤ 1 → d ≤ w x) →
      (∀ x, w x ≠ 0 → ‖x‖ ≤ ρ) →
      (∀ x, w x ≠ 0 → a * ‖x‖ ^ 2 ≤ (Q x).re ∧ (Q x).re ≤ b * ‖x‖ ^ 2 ∧
        |(Q x).im| ≤ δ * ‖x‖ ^ 2 ∧ ‖F x - Q x‖ ≤ L * ‖x‖ + B * ‖x‖ ^ 3) →
      0 < (∫ x, Complex.exp (-(u * F x)) ∂ν).re ∧
      c * u ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ ‖∫ x, Complex.exp (-(u * F x)) ∂ν‖ ∧
      ‖∫ x, Complex.exp (-(u * F x)) ∂ν‖ ≤ ∫ x, ‖Complex.exp (-(u * F x))‖ ∂ν ∧
      (∫ x, ‖Complex.exp (-(u * F x))‖ ∂ν) ≤ C * u ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  let U (x : E) := D * Real.exp 1 * Real.exp (-(a / 4) * ‖x‖ ^ 2)
  let P (x : E) := ‖x‖ + ‖x‖ ^ 2 + ‖x‖ ^ 3
  let A := (Metric.ball (0 : E) 1).indicator (fun _ ↦ d * Real.exp (-(b + 2)))
  have hA : Integrable A μ :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have hA₀ : 0 < ∫ x, A x ∂μ := by
    unfold A
    rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos μ _ one_pos).ne'
      measure_ball_lt_top.ne) (by positivity)
  have hmoment (k : ℕ) : Integrable (fun x ↦ ‖x‖ ^ k * U x) μ := by
    simpa only [U, mul_left_comm (D * Real.exp 1)] using
      (integrable_norm_pow_mul_gaussian μ (show 0 < a / 4 by positivity) k).const_mul
        (D * Real.exp 1)
  have hU : Integrable U μ := by simpa using hmoment 0
  have hU₀ : 0 < ∫ x, U x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by unfold U; fun_prop) hU
      (fun x ↦ by unfold U; positivity) (by unfold U; positivity)
  have hP : Integrable (fun x ↦ P x * U x) μ := by
    simpa only [P, pow_one, add_mul] using! ((hmoment 1).add (hmoment 2)).add (hmoment 3)
  obtain ⟨δ, hδ, hδ₁, hδa, hg₀⟩ :=
    exists_pos_integral_sub_mul (show 0 < a / 4 by positivity) hA hP hA₀
  let g (x : E) := A x - δ * (P x * U x)
  have hg : Integrable g μ := hA.sub (hP.const_mul δ)
  refine ⟨_, _, δ, hg₀, hU₀, hδ, ?_⟩
  intro u L B ρ w F Q ν hu hL hB hρ hw hF hν hwD hwd hcut hQ
  have hm : Measurable (fun x ↦ Complex.exp (-(u * F x))) := by fun_prop
  obtain ⟨hl, hh⟩ := integral_bounds_of_smul_bounds μ hu hw (fun x ↦ (hwD x).1)
    hν hm hg hU fun x ↦ scaled_gaussian_pointwise_bounds
      (norm_smul_of_nonneg (Real.sqrt_nonneg _) x) ha hb hd hD hδ hδ₁ hδa hu hL hB hρ
      (hwD x) (hwd x) (hcut x) (hQ x)
  exact ⟨lt_of_lt_of_le (by positivity) hl, hl.trans (Complex.re_le_norm _),
    norm_integral_le_integral_norm _, hh⟩

end Gaussian

/-- Split off the change of the second reading in `eq:box-comparison`. Only the
same-coupling error pays the interpolation power of `eq:interpolation-distance`. -/
theorem interpDist_pair_le_of_change_right {V W F G : Type*} [AddCommGroup V] [AddCommGroup W]
    [FunLike F (V × W) ℝ] [AddGroupSeminormClass F (V × W) ℝ]
    [FunLike G (V × W) ℝ] [AddGroupSeminormClass G (V × W) ℝ]
    {M : F} {R : G} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ∀ g, R g ≤ 2 * M g)
    (x : V) (y z : W) :
    interpDist M R θ (x, z) ≤ M (x, y) ^ (1 - θ) * R (x, y) ^ θ +
      (2 : ℝ) ^ θ * M (0, z - y) := by
  have he : (x, z) = (x, y) + (0, z - y) := by ext <;> simp
  rw [he]
  exact (interpDist_add_le hθ _ _).trans (add_le_add (interpDist_le_rpow_mul_rpow hθ _)
    (interpDist_le_rpow_mul_left hθ zero_le_two (h _)))

/-- Exponential form of `eq:box-comparison`, with `t = c K` and `L` the separate
coupling cost. The power of `θ` is applied to the geometric error alone. -/
theorem interpDist_pair_le_of_exp {V W F G : Type*} [AddCommGroup V] [AddCommGroup W]
    [FunLike F (V × W) ℝ] [AddGroupSeminormClass F (V × W) ℝ]
    [FunLike G (V × W) ℝ] [AddGroupSeminormClass G (V × W) ℝ]
    {M : F} {R : G} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : ∀ g, R g ≤ 2 * M g)
    (x : V) (y z : W)
    {C t L : ℝ} (hM : M (x, y) ≤ C) (hR : R (x, y) ≤ C * Real.exp (-t))
    (hL : M (0, z - y) ≤ L) :
    interpDist M R θ (x, z) ≤ (2 : ℝ) ^ θ * L + C * Real.exp (-θ * t) := by
  have hC := (apply_nonneg M _).trans hM
  refine (interpDist_pair_le_of_change_right hθ h x y z).trans ?_
  rw [add_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left hL (by positivity)) ?_
  calc
    _ ≤ C ^ (1 - θ) * (C * Real.exp (-t)) ^ θ :=
      mul_le_mul (Real.rpow_le_rpow (apply_nonneg M _) hM (sub_nonneg.mpr hθ.2))
        (Real.rpow_le_rpow (apply_nonneg R _) hR hθ.1)
        (Real.rpow_nonneg (apply_nonneg R _) _) (Real.rpow_nonneg hC _)
    _ = _ := by
      rw [Real.mul_rpow hC (Real.exp_pos _).le, ← mul_assoc, ← Real.rpow_add' hC (by simp),
        sub_add_cancel, Real.rpow_one, ← Real.exp_mul, neg_mul, neg_mul, mul_comm t]
