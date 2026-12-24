/-
Analytic tools for `lem:near-cancellation` and `lem:jet-cancellation` of BALABAN_CORE.tex (`caba3218c234`), for maps
holomorphic (analytic) on balls of complex normed spaces:
* `hasDerivAt_line`: `s ↦ D^kf(x₀ + sx)[v]` has the derivative `D^{k+1}f(x₀ + sx)[x, v]`;
* `iteratedDeriv_line`: `(d/dz)^k f(zx) = D^kf(zx)[x, …, x]`;
* `cauchy_coeff`: Cauchy's estimate `‖D^kf(0)[x, …, x]‖ ≤ k!M(‖x‖/ρ)^k` for `f` bounded by `M` on the ball of radius
  `ρ`;
* `taylor_remainder`: `‖f(x) - Σ_{k<n}(1/k!)D^kf(0)[x, …, x]‖ ≤ 2M(‖x‖/ρ)^n` for `‖x‖ ≤ ρ/2`;
* `taylor_three_real`: the third-order Taylor bound along `[0, 1]` from three derivatives;
* `iteratedFDeriv_finset_sum`: the derivatives of a finite sum of analytic maps.
-/
module

public import CoreLean.TacticBase
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Complex Metric Set Filter
open scoped NNReal Real Topology

noncomputable section

namespace CoreLean
namespace RetainedNear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- The derivative of `s ↦ D^kf(x₀ + sx)[v]`. -/
theorem hasDerivAt_line {f : E → F} {U : Set E} (hf : AnalyticOnNhd ℂ f U) (x₀ x : E) (k : ℕ) (v : Fin k → E)
    {s : ℂ} (hs : x₀ + s • x ∈ U) :
    HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ k f (x₀ + s • x) v)
      (iteratedFDeriv ℂ (k + 1) f (x₀ + s • x) (Fin.cons x v)) s := by
  have hΦ := ((hf.iteratedFDeriv k) _ hs).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x₀ + s • x) x s := by
    simpa using ((hasDerivAt_id s).smul_const x).const_add x₀
  have h2 := hΦ.comp_hasDerivAt s hl
  have h3 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) F v).hasFDerivAt.comp_hasDerivAt s h2
  have e : iteratedFDeriv ℂ (k + 1) f (x₀ + s • x) (Fin.cons x v) =
      (fderiv ℂ (iteratedFDeriv ℂ k f) (x₀ + s • x)) x v := by
    rw [iteratedFDeriv_succ_apply_left]; simp
  rw [e]; exact h3

/-- The real-variable version of `hasDerivAt_line`. -/
theorem hasDerivAt_line_real {f : E → ℂ} {U : Set E} (hf : AnalyticOnNhd ℂ f U) (x₀ x : E) (k : ℕ)
    (v : Fin k → E) {t : ℝ} (ht : x₀ + (t : ℂ) • x ∈ U) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℂ k f (x₀ + (t : ℂ) • x) v)
      (iteratedFDeriv ℂ (k + 1) f (x₀ + (t : ℂ) • x) (Fin.cons x v)) t :=
  (hasDerivAt_line hf x₀ x k v ht).comp_ofReal

/-- `(d/dz)^k f(zx) = D^kf(zx)[x, …, x]` on the set where `zx` lies in the open set of analyticity. -/
theorem iteratedDeriv_line {f : E → F} {U : Set E} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (x : E) :
    ∀ (k : ℕ) {z : ℂ}, z • x ∈ U →
      iteratedDeriv k (fun z : ℂ => f (z • x)) z = iteratedFDeriv ℂ k f (z • x) (fun _ => x) := by
  have hS : IsOpen {z : ℂ | z • x ∈ U} := hU.preimage (continuous_id.smul continuous_const)
  intro k
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun z : ℂ => f (z • x)) =ᶠ[𝓝 z]
        fun z => iteratedFDeriv ℂ k f (z • x) (fun _ => x) := by
      filter_upwards [hS.mem_nhds hz] with w hw using ih hw
    rw [hev.deriv_eq]
    have h := hasDerivAt_line hf 0 x k (fun _ => x) (s := z) (by simpa using hz)
    simp only [zero_add] at h
    rw [h.deriv]
    congr 1
    funext i
    refine Fin.cases rfl (fun _ => rfl) i

omit [CompleteSpace F] in
/-- Cauchy's estimate in one variable, with values in `F`: `‖g_k‖ ≤ GR^{-k}` for the coefficients of the power series
of Cauchy on the circle of the radius `R`. -/
theorem norm_coeff_le {g : ℂ → F} {R : ℝ≥0} {G : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ g (closedBall 0 R))
    (hb : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ G) (k : ℕ) :
    ‖(cauchyPowerSeries g 0 R).coeff k‖ ≤ G * ((R : ℝ)⁻¹) ^ k := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  refine (norm_cauchyPowerSeries_le g 0 R k).trans ?_
  have hR' : (0 : ℝ) < R := hR
  have hcont : Continuous fun θ : ℝ => ‖g (circleMap 0 R θ)‖ :=
    ((hd.continuousOn.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap 0 R)
      fun θ => circleMap_mem_sphere 0 hR'.le θ).norm
  have hint : ∫ θ : ℝ in 0..2 * π, ‖g (circleMap 0 R θ)‖ ≤ ∫ θ : ℝ in 0..2 * π, G := by
    refine intervalIntegral.integral_mono_on (by positivity) (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => hb _ (circleMap_mem_sphere 0 hR'.le θ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  rw [abs_of_pos hR']
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖g (circleMap 0 R θ)‖ ≤ (2 * π)⁻¹ * (2 * π * G) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = G := by field_simp

/-- The coefficients of the power series of Cauchy are the derivatives divided by `k!`. -/
theorem coeff_eq_iteratedDeriv {g : ℂ → F} {R : ℝ≥0} (hR : 0 < R) (hd : DifferentiableOn ℂ g (closedBall 0 R))
    (k : ℕ) : (k.factorial : ℂ) • (cauchyPowerSeries g 0 R).coeff k = iteratedDeriv k g 0 := by
  have hp := hd.hasFPowerSeriesOnBall hR
  have h := hp.factorial_smul 1 k
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h, Nat.cast_smul_eq_nsmul]

/-- The line through `0` and `x` of a map bounded on a closed ball. -/
private lemma line_data {f : E → F} {ρ ρ₂ M : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hf : AnalyticOnNhd ℂ f (ball 0 ρ₂)) (hM : ∀ y : E, ‖y‖ ≤ ρ → ‖f y‖ ≤ M) {x : E} (hx : x ≠ 0) :
    let R : ℝ≥0 := ⟨ρ / ‖x‖, by have := norm_pos_iff.2 hx; positivity⟩
    0 < R ∧ DifferentiableOn ℂ (fun z : ℂ => f (z • x)) (closedBall 0 R) ∧
      (∀ z ∈ sphere (0 : ℂ) R, ‖f (z • x)‖ ≤ M) ∧
      ∀ k, iteratedDeriv k (fun z : ℂ => f (z • x)) 0 = iteratedFDeriv ℂ k f 0 (fun _ => x) := by
  intro R
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hRv : (R : ℝ) = ρ / ‖x‖ := rfl
  have hmem : ∀ z ∈ closedBall (0 : ℂ) R, ‖z • x‖ ≤ ρ := fun z hz => by
    rw [mem_closedBall, dist_zero_right, hRv] at hz
    rw [norm_smul]
    calc ‖z‖ * ‖x‖ ≤ ρ / ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right hz hx0.le
      _ = ρ := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (0 : ℝ) < R; rw [hRv]; positivity
  · intro z hz
    have h1 : z • x ∈ ball (0 : E) ρ₂ := by
      rw [mem_ball, dist_zero_right]; exact lt_of_le_of_lt (hmem z hz) hρ₂
    exact ((hf _ h1).differentiableAt.comp z
      ((differentiableAt_id).smul_const x)).differentiableWithinAt
  · intro z hz
    exact hM _ (hmem z (sphere_subset_closedBall hz))
  · intro k
    have := iteratedDeriv_line isOpen_ball hf x k (z := 0) (by simpa using hρ.trans hρ₂)
    simpa using this

/-- **Cauchy's estimate** for the homogeneous parts: `‖D^kf(0)[x, …, x]‖ ≤ k!M(‖x‖/ρ)^k`. -/
theorem cauchy_coeff {f : E → F} {ρ ρ₂ M : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hf : AnalyticOnNhd ℂ f (ball 0 ρ₂)) (hM : ∀ y : E, ‖y‖ ≤ ρ → ‖f y‖ ≤ M) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℂ k f 0 (fun _ => x)‖ ≤ k.factorial * M * (‖x‖ / ρ) ^ k := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; exact hρ.le))
  rcases eq_or_ne x 0 with rfl | hx
  · rcases k with _ | k
    · simpa using hM 0 (by simp; exact hρ.le)
    · have : (iteratedFDeriv ℂ (k + 1) f 0) (fun _ => (0 : E)) = 0 :=
        (iteratedFDeriv ℂ (k + 1) f 0).map_zero
      rw [this, norm_zero]; positivity
  obtain ⟨hR, hd, hb, hid⟩ := line_data hρ hρ₂ hf hM hx
  set R : ℝ≥0 := ⟨ρ / ‖x‖, by have := norm_pos_iff.2 hx; positivity⟩
  have hc := norm_coeff_le hR hd hb k
  have he := coeff_eq_iteratedDeriv hR hd k
  rw [hid k] at he
  rw [← he, norm_smul]
  have hRv : ((R : ℝ))⁻¹ = ‖x‖ / ρ := by show (ρ / ‖x‖)⁻¹ = _; rw [inv_div]
  rw [hRv] at hc
  simp only [Complex.norm_natCast]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- **Taylor's formula with Cauchy's remainder**: `‖f(x) - Σ_{k<n}(1/k!)D^kf(0)[x, …, x]‖ ≤ 2M(‖x‖/ρ)^n` for
`‖x‖ ≤ ρ/2`. -/
theorem taylor_remainder {f : E → F} {ρ ρ₂ M : ℝ} (hρ : 0 < ρ) (hρ₂ : ρ < ρ₂)
    (hf : AnalyticOnNhd ℂ f (ball 0 ρ₂)) (hM : ∀ y : E, ‖y‖ ≤ ρ → ‖f y‖ ≤ M) (n : ℕ) {x : E}
    (hx : ‖x‖ ≤ ρ / 2) :
    ‖f x - ∑ k ∈ Finset.range n, ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ => x)‖ ≤
      2 * M * (‖x‖ / ρ) ^ n := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp; exact hρ.le))
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases n with _ | n
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
      have := hM 0 (by simp; exact hρ.le); linarith
    · rw [Finset.sum_range_succ']
      have hz : ∀ k ∈ Finset.range n, ((((k + 1).factorial : ℂ))⁻¹ •
          (iteratedFDeriv ℂ (k + 1) f 0) (fun _ => (0 : E))) = 0 := fun k _ => by
        have h0 : (iteratedFDeriv ℂ (k + 1) f 0) (fun _ => (0 : E)) = 0 :=
          (iteratedFDeriv ℂ (k + 1) f 0).map_zero
        rw [h0, smul_zero]
      rw [Finset.sum_eq_zero hz]
      simp
  obtain ⟨hR, hd, hb, hid⟩ := line_data hρ hρ₂ hf hM hx0
  set R : ℝ≥0 := ⟨ρ / ‖x‖, by have := norm_pos_iff.2 hx0; positivity⟩
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set qq := ‖x‖ / ρ with hqq
  have hRv : ((R : ℝ))⁻¹ = qq := by show (ρ / ‖x‖)⁻¹ = _; rw [inv_div]
  have hq0 : 0 ≤ qq := by positivity
  have hq1 : qq ≤ 1 / 2 := by rw [hqq, div_le_iff₀ hρ]; linarith
  have hR1 : (1 : ℝ) < R := by
    have : (R : ℝ) = ρ / ‖x‖ := rfl
    rw [this, lt_div_iff₀ hx0']; linarith
  set g : ℂ → F := fun z => f (z • x)
  have hp := hd.hasFPowerSeriesOnBall hR
  have hmem : (1 : ℂ) ∈ Metric.eball (0 : ℂ) R := by
    have h1 : ((1 : ENNReal)) < R := by exact_mod_cast hR1
    simpa [Metric.mem_eball] using h1
  have hs := hp.hasSum hmem
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul] at hs
  -- the coefficients
  have hcoef : ∀ k, (cauchyPowerSeries g 0 R).coeff k =
      ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ => x) := fun k => by
    have he := coeff_eq_iteratedDeriv hR hd k
    rw [hid k] at he
    rw [← he, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos k).ne'), one_smul]
  have hg1 : g 1 = f x := by simp [g]
  rw [hg1] at hs
  have hs4 := (hasSum_nat_add_iff' n).2 hs
  have hfirst : ∑ i ∈ Finset.range n, (cauchyPowerSeries g 0 R).coeff i =
      ∑ k ∈ Finset.range n, ((k.factorial : ℂ))⁻¹ • iteratedFDeriv ℂ k f 0 (fun _ => x) :=
    Finset.sum_congr rfl fun k _ => hcoef k
  rw [hfirst] at hs4
  have hterm : ∀ k, ‖(cauchyPowerSeries g 0 R).coeff (k + n)‖ ≤ M * qq ^ n * qq ^ k := fun k => by
    have := norm_coeff_le hR hd hb (k + n)
    rw [hRv] at this
    calc _ ≤ M * qq ^ (k + n) := this
      _ = M * qq ^ n * qq ^ k := by ring
  have hgeo : HasSum (fun k : ℕ => M * qq ^ n * qq ^ k) (M * qq ^ n * (1 - qq)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hle := hs4.norm_le_of_bounded hgeo hterm
  have hinv : (1 - qq)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc _ ≤ M * qq ^ n * (1 - qq)⁻¹ := hle
    _ ≤ M * qq ^ n * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * M * qq ^ n := by ring

/-- The third-order Taylor bound along `[0, 1]`: if `u₀' = u₁`, `u₁' = u₂`, `u₂' = u₃` on `[0, 1]` and `‖u₃‖ ≤ K`
there, then `‖u₀(1) - u₀(0) - u₁(0) - u₂(0)/2‖ ≤ K`. -/
theorem taylor_three_real {u0 u1 u2 u3 : ℝ → ℂ} {K : ℝ}
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u0 (u1 t) t) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u1 (u2 t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u2 (u3 t) t) (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖u3 t‖ ≤ K) :
    ‖u0 1 - u0 0 - u1 0 - u2 0 / 2‖ ≤ K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  -- `‖u₂(t) - u₂(0)‖ ≤ K`
  have hv2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖u2 t - u2 0‖ ≤ K := fun t ht => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := u2) (f' := u3) (C := K)
      (fun x hx => (h2 x hx).hasDerivWithinAt) (fun x hx => hK x (Ico_subset_Icc_self hx)) t ht
    calc _ ≤ K * (t - 0) := this
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK0
      _ = K := mul_one K
  -- `‖u₁(t) - u₁(0) - tu₂(0)‖ ≤ K`
  set v1 : ℝ → ℂ := fun t => u1 t - (t : ℂ) * u2 0
  have hv1d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v1 (u2 t - u2 0) t := fun t ht => by
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * u2 0) (1 * u2 0) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (u2 0)
    have h := (h1 t ht).sub hl
    rw [one_mul] at h
    exact h
  have hv1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖v1 t - v1 0‖ ≤ K := fun t ht => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := v1) (f' := fun t => u2 t - u2 0) (C := K)
      (fun x hx => (hv1d x hx).hasDerivWithinAt) (fun x hx => hv2 x (Ico_subset_Icc_self hx)) t ht
    calc _ ≤ K * (t - 0) := this
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK0
      _ = K := mul_one K
  -- the function of the third order
  have hc : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => by
    have h := (hasDerivAt_id t).ofReal_comp
    simp only [id, Complex.ofReal_one] at h
    exact h
  set v0 : ℝ → ℂ := fun t => u0 t - (t : ℂ) * u1 0 - (t : ℂ) * (t : ℂ) / 2 * u2 0
  have hv0d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v0 (v1 t - v1 0) t := fun t ht => by
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * u1 0) (1 * u1 0) t := (hc t).mul_const (u1 0)
    have hq : HasDerivAt (fun t : ℝ => (t : ℂ) * (t : ℂ) / 2 * u2 0)
        ((1 * (t : ℂ) + (t : ℂ) * 1) / 2 * u2 0) t := (((hc t).mul (hc t)).div_const 2).mul_const (u2 0)
    convert ((h0 t ht).sub hl).sub hq using 1
    simp only [v1, Complex.ofReal_zero, zero_mul, sub_zero]
    ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := v0) (f' := fun t => v1 t - v1 0) (C := K)
    (fun x hx => (hv0d x hx).hasDerivWithinAt) (fun x hx => hv1 x (Ico_subset_Icc_self hx)) 1
    ⟨zero_le_one, le_rfl⟩
  have e : v0 1 - v0 0 = u0 1 - u0 0 - u1 0 - u2 0 / 2 := by
    simp only [v0, Complex.ofReal_one, Complex.ofReal_zero]; ring
  rw [e] at this
  simpa using this

/-- The derivatives of a finite sum of maps analytic at a point. -/
theorem iteratedFDeriv_finset_sum {ι : Type*} (s : Finset ι) {g : ι → E → F} {x : E}
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) x) (m : ℕ) :
    iteratedFDeriv ℂ m (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, iteratedFDeriv ℂ m (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have : (fun _ : E => (0 : F)) = (0 : E → F) := rfl
    rw [this, iteratedFDeriv_zero]
    rfl
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, AnalyticAt ℂ (g i) x := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have e : (fun y => ∑ i ∈ insert a s, g i y) = g a + fun y => ∑ i ∈ s, g i y := by
      funext y; simp [Finset.sum_insert ha]
    have hsum : AnalyticAt ℂ (fun y => ∑ i ∈ s, g i y) x := by
      have h := Finset.analyticAt_sum s hs
      rwa [Finset.sum_fn] at h
    rw [e, iteratedFDeriv_add_apply (hg a (Finset.mem_insert_self a s)).contDiffAt hsum.contDiffAt, ih hs,
      Finset.sum_insert ha]

end RetainedNear
end CoreLean

end
