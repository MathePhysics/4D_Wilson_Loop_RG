module

public import CoreLean.AnalyticSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Integrals of holomorphic maps in several complex variables

The library proves the holomorphy of an integral with a parameter only for maps of one complex variable. Here: let
`μ` be a measure on a measurable space, `E` a complex normed space of finite dimension, `F` a complex Banach space, and
`f : α → E → F` such that for almost every `x` the map `f(x, ·)` is analytic on a ball `B(v, R)` and bounded there by
`M(x)`, with `M` integrable, and `x ↦ f(x, y)` is measurable for every `y` of the ball. Then `y ↦ ∫f(x, y) dμ(x)` is
analytic at `v` (`analyticAt_integral`).

* `aestronglyMeasurable_iteratedFDeriv_apply`: `x ↦ Dⁿf(x, ·)(w)(m₁, …, mₙ)` is measurable for `w` in the ball, by
  induction on `n`: the derivative of `Dⁿ⁻¹f(x, ·)(m₂, …, mₙ)` at `w` in the direction `m₁` is the limit of the
  difference quotients `k(Dⁿ⁻¹f(x, ·)(w + k⁻¹m₁) - Dⁿ⁻¹f(x, ·)(w))`, which are measurable;
* `aestronglyMeasurable_iteratedFDeriv`: `x ↦ Dⁿf(x, ·)(v)` is measurable as a multilinear map, `E` being of finite
  dimension: a multilinear map is the finite sum over the tuples `r` of indices of a basis of
  `m ↦ (∏_k b*_{r_k}(m_k))A(b_{r_1}, …, b_{r_n})`;
* `analyticAt_integral`: the Taylor coefficients of the integral are the integrals of the Taylor coefficients, of the
  norms at most `(∫M dμ)(e/R)ⁿ` by Cauchy's estimate (`AnalyticSeries.norm_taylor_le`), and on the ball `B(v, R/(2e))`
  the series of the integrals converges to the integral of the Taylor series (`AnalyticSeries.hasSum_taylor`), by
  dominated convergence with the bound `M(x)2⁻ⁿ`. -/

open Metric Set Filter Topology MeasureTheory
open scoped Nat NNReal ENNReal

noncomputable section

namespace CoreLean
namespace AnalyticIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- **The evaluations of the iterated derivatives are measurable** (see the module documentation). -/
theorem aestronglyMeasurable_iteratedFDeriv_apply {f : α → E → F} {v : E} {R : ℝ}
    (hf : ∀ᵐ x ∂μ, AnalyticOnNhd ℂ (f x) (ball v R))
    (hm : ∀ y ∈ ball v R, AEStronglyMeasurable (fun x => f x y) μ) (n : ℕ) :
    ∀ w ∈ ball v R, ∀ m : Fin n → E, AEStronglyMeasurable (fun x => iteratedFDeriv ℂ n (f x) w m) μ := by
  induction n with
  | zero =>
    intro w hw m
    simpa only [iteratedFDeriv_zero_apply] using hm w hw
  | succ n ih =>
    intro w hw m
    -- a direction `h = εm₀` with `w + th` in the ball for `|t| ≤ 1`
    obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, ‖t‖ ≤ 1 → w + t • ((ε : ℂ) • m 0) ∈ ball v R := by
      have hd : 0 < R - dist w v := sub_pos.2 (mem_ball.1 hw)
      refine ⟨(R - dist w v) / (2 * (‖m 0‖ + 1)), by positivity, fun t ht => ?_⟩
      rw [mem_ball]
      have h1 : dist (w + t • ((((R - dist w v) / (2 * (‖m 0‖ + 1)) : ℝ) : ℂ) • m 0)) w ≤
          (R - dist w v) / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hm0 := norm_nonneg (m 0)
        calc ‖t‖ * ((R - dist w v) / (2 * (‖m 0‖ + 1)) * ‖m 0‖) ≤ 1 * ((R - dist w v) / 2) := by
              refine mul_le_mul ht ?_ (by positivity) zero_le_one
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
          _ = (R - dist w v) / 2 := one_mul _
      linarith [dist_triangle (w + t • ((((R - dist w v) / (2 * (‖m 0‖ + 1)) : ℝ) : ℂ) • m 0)) w v]
    set h : E := (ε : ℂ) • m 0 with hh
    set c : ℕ → ℂ := fun k => ((k : ℂ) + 1) with hc
    have hcn : Tendsto (fun k => ‖c k‖) atTop atTop := by
      have : (fun k => ‖c k‖) = fun k : ℕ => (k : ℝ) + 1 := funext fun k => by
        simp only [hc]
        rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        push_cast; ring
      rw [this]
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hcinv : ∀ k, ‖(c k)⁻¹‖ ≤ 1 := fun k => by
      rw [norm_inv]
      have : (1 : ℝ) ≤ ‖c k‖ := by
        simp only [hc]
        rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos k
      exact inv_le_one_of_one_le₀ this
    -- the approximants
    set g : α → E → F := fun x w' => iteratedFDeriv ℂ n (f x) w' (Fin.tail m) with hg
    have happ : ∀ k, AEStronglyMeasurable (fun x => c k • (g x (w + (c k)⁻¹ • h) - g x w)) μ := fun k =>
      ((ih _ (hε _ (hcinv k)) _).sub (ih w hw _)).const_smul _
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => c k • (g x (w + (c k)⁻¹ • h) - g x w)) atTop
        (𝓝 ((ε : ℂ) • iteratedFDeriv ℂ (n + 1) (f x) w m)) := by
      filter_upwards [hf] with x hx
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ n (f x)) w :=
        ((hx.iteratedFDeriv n) w hw).differentiableAt
      have hgd : HasFDerivAt (g x) (fderiv ℂ (g x) w) w :=
        (hdiff.continuousMultilinear_apply_const (Fin.tail m)).hasFDerivAt
      have h1 := hgd.lim h hcn
      have h2 : fderiv ℂ (g x) w h = (ε : ℂ) • iteratedFDeriv ℂ (n + 1) (f x) w m := by
        rw [hg, fderiv_continuousMultilinear_apply_const_apply hdiff, iteratedFDeriv_succ_apply_left, hh, map_smul,
          smul_apply]
      rwa [h2] at h1
    have hmeas := aestronglyMeasurable_of_tendsto_ae atTop happ hlim
    have hε' : ((ε : ℂ))⁻¹ * (ε : ℂ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hε0.ne')
    have := hmeas.const_smul ((ε : ℂ)⁻¹)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, smul_smul, hε', one_smul]

section Fin

variable [FiniteDimensional ℂ E]

/-- The multilinear map `m ↦ ∏_k b*_{r_k}(m_k)` of a basis `b` and a tuple `r` of its indices. -/
def coordProd {n : ℕ} (r : Fin n → Fin (Module.finrank ℂ E)) : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    fun k => LinearMap.toContinuousLinearMap ((Module.finBasis ℂ E).coord (r k))

omit [CompleteSpace F] in
lemma coordProd_apply {n : ℕ} (r : Fin n → Fin (Module.finrank ℂ E)) (m : Fin n → E) :
    coordProd r m = ∏ k, (Module.finBasis ℂ E).repr (m k) (r k) := by
  simp [coordProd, Module.Basis.coord_apply]

/-- `w ↦ (m ↦ (∏_k b*_{r_k}(m_k))w)`, a continuous linear map. -/
def coordL {n : ℕ} (r : Fin n → Fin (Module.finrank ℂ E)) : F →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F :=
  LinearMap.mkContinuous
    { toFun := fun w => (coordProd r).smulRight w
      map_add' := fun w w' => by ext m; simp [smul_add]
      map_smul' := fun c w => by
        ext m
        simp only [ContinuousMultilinearMap.smulRight_apply, smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }
    ‖coordProd (E := E) r‖ fun w => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.norm_smulRight, le_refl]

omit [CompleteSpace F] in
/-- **A multilinear map of a space of finite dimension is the sum of its values at the tuples of basis vectors.** -/
lemma eq_sum_coordL {n : ℕ} (A : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F) :
    A = ∑ r : Fin n → Fin (Module.finrank ℂ E), coordL r (A fun k => Module.finBasis ℂ E (r k)) := by
  ext m
  set b := Module.finBasis ℂ E
  have hm : m = fun k => ∑ j, b.repr (m k) j • b j := funext fun k => (b.sum_repr (m k)).symm
  conv_lhs => rw [hm, A.map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [A.map_smul_univ]
  simp only [coordL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMultilinearMap.smulRight_apply, coordProd_apply]
  rfl

/-- **The iterated derivatives are measurable** as multilinear maps. -/
theorem aestronglyMeasurable_iteratedFDeriv {f : α → E → F} {v : E} {R : ℝ} (hR : 0 < R)
    (hf : ∀ᵐ x ∂μ, AnalyticOnNhd ℂ (f x) (ball v R))
    (hm : ∀ y ∈ ball v R, AEStronglyMeasurable (fun x => f x y) μ) (n : ℕ) :
    AEStronglyMeasurable (fun x => iteratedFDeriv ℂ n (f x) v) μ := by
  have h : (fun x => iteratedFDeriv ℂ n (f x) v) = fun x =>
      ∑ r : Fin n → Fin (Module.finrank ℂ E), coordL r (iteratedFDeriv ℂ n (f x) v fun k =>
        Module.finBasis ℂ E (r k)) := funext fun x => eq_sum_coordL _
  rw [h]
  refine Finset.univ.aestronglyMeasurable_fun_sum fun r _ => ?_
  exact (coordL r).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_iteratedFDeriv_apply hf hm n v (mem_ball_self hR) _)

/-- **The integral of holomorphic maps is holomorphic** (see the module documentation). -/
theorem analyticAt_integral {f : α → E → F} {v : E} {R : ℝ} {M : α → ℝ} (hR : 0 < R)
    (hf : ∀ᵐ x ∂μ, AnalyticOnNhd ℂ (f x) (ball v R)) (hb : ∀ᵐ x ∂μ, ∀ y ∈ ball v R, ‖f x y‖ ≤ M x)
    (hM : Integrable M μ) (hm : ∀ y ∈ ball v R, AEStronglyMeasurable (fun x => f x y) μ) :
    AnalyticAt ℂ (fun y => ∫ x, f x y ∂μ) v := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set c := Real.exp 1 / R with hc
  have hc0 : 0 < c := div_pos he hR
  have hM0 : ∀ᵐ x ∂μ, 0 ≤ M x := by
    filter_upwards [hb] with x hx
    exact (norm_nonneg _).trans (hx v (mem_ball_self hR))
  -- the Taylor coefficients and their integrals
  set a : α → FormalMultilinearSeries ℂ E F := fun x n => ((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n (f x) v with ha_def
  have ha : ∀ n, ∀ᵐ x ∂μ, ‖a x n‖ ≤ M x * c ^ n := fun n => by
    filter_upwards [hf, hb] with x hx hbx
    exact AnalyticSeries.norm_taylor_le hR hx hbx n
  have ham : ∀ n, AEStronglyMeasurable (fun x => a x n) μ := fun n =>
    ((aestronglyMeasurable_iteratedFDeriv hR hf hm n).const_smul ((n ! : ℂ)⁻¹)).congr
      (Eventually.of_forall fun x => rfl)
  have hai : ∀ n, Integrable (fun x => a x n) μ := fun n =>
    (hM.mul_const (c ^ n)).mono' (ham n) (ha n)
  set Q : FormalMultilinearSeries ℂ E F := fun n => ∫ x, a x n ∂μ with hQ_def
  set S := ∫ x, M x ∂μ with hS
  have hS0 : 0 ≤ S := integral_nonneg_of_ae hM0
  have hQ : ∀ n, ‖Q n‖ ≤ S * c ^ n := fun n => by
    calc ‖Q n‖ ≤ ∫ x, M x * c ^ n ∂μ := norm_integral_le_of_norm_le (hM.mul_const _) (ha n)
      _ = S * c ^ n := integral_mul_const _ _
  -- the radius `R/(2e)`
  have hr' : 0 < R / Real.exp 1 / 2 := by positivity
  set r : ℝ≥0 := ⟨R / Real.exp 1 / 2, hr'.le⟩ with hr
  have hr0 : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; exact hr')
  have hcr : c * (r : ℝ) = 1 / 2 := by
    show Real.exp 1 / R * (R / Real.exp 1 / 2) = 1 / 2
    field_simp
  have hrad : (r : ℝ≥0∞) ≤ Q.radius := Q.le_radius_of_bound S fun n => by
    calc ‖Q n‖ * (r : ℝ) ^ n ≤ S * c ^ n * (r : ℝ) ^ n := mul_le_mul_of_nonneg_right (hQ n) (pow_nonneg r.2 n)
      _ = S * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow, hcr]
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hS0
      _ = S := mul_one _
  refine ⟨Q, r, hrad, hr0, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < R / Real.exp 1 / 2 := by
    rw [Metric.eball_coe, mem_ball, dist_zero_right] at hy
    exact hy
  have hyn : 0 ≤ ‖y‖ := norm_nonneg y
  have hcy : c * ‖y‖ ≤ 1 / 2 := by
    rw [← hcr]
    exact mul_le_mul_of_nonneg_left (by rw [hr]; exact hy'.le) hc0.le
  -- the coefficients of the integral at `y`
  have hQy : ∀ n, Q n (fun _ => y) = ∫ x, a x n (fun _ => y) ∂μ := fun n =>
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => y)).integral_comp_comm (hai n)).symm
  simp only [hQy]
  -- dominated convergence
  refine hasSum_integral_of_dominated_convergence (fun n x => M x * (1 / 2) ^ n)
    (fun n => (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => y)).continuous.comp_aestronglyMeasurable
      (ham n)) (fun n => ?_) (Eventually.of_forall fun x => (summable_geometric_two.mul_left (M x))) ?_ ?_
  · filter_upwards [ha n, hM0] with x hx hx0
    have h1 : ‖a x n (fun _ => y)‖ ≤ ‖a x n‖ * ‖y‖ ^ n := by
      have := (a x n).le_opNorm (fun _ => y)
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    calc ‖a x n (fun _ => y)‖ ≤ M x * c ^ n * ‖y‖ ^ n := h1.trans (mul_le_mul_of_nonneg_right hx (pow_nonneg hyn _))
      _ = M x * (c * ‖y‖) ^ n := by rw [mul_assoc, ← mul_pow]
      _ ≤ M x * (1 / 2) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc0.le hyn) hcy _) hx0
  · have : (fun x => ∑' n : ℕ, M x * (1 / 2) ^ n) = fun x => M x * 2 := funext fun x => by
      rw [tsum_mul_left, tsum_geometric_two]
    rw [this]
    exact hM.mul_const 2
  · have hyR : ‖y‖ < R / Real.exp 1 := by linarith
    filter_upwards [hf, hb] with x hx hbx
    exact AnalyticSeries.hasSum_taylor hR hx hbx hyR

end Fin

end AnalyticIntegral
end CoreLean

end
