module

public import CoreLean.CauchyBanach
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! # Series of holomorphic maps in several complex variables

The library proves that a complex-differentiable map is analytic only for maps of one complex variable. The walk
expansions sum infinitely many terms, each holomorphic in the pair, and the core asserts the holomorphy of such sums
(`lem:block-walks`(ii), `lem:block-inverse-walks`(ii)): the sum of a series of maps analytic on a ball `B(v, R)` of a
complex normed space, with `Σ_ι sup_{B(v, R)}‖f_ι‖ < ∞`, is analytic at `v` (`analyticAt_tsum`).

* `norm_fderiv_le_center`: Cauchy's estimate at the centre, `‖Dg(x)‖ ≤ K/ρ` for `g` holomorphic on `B(x, ρ)` and
  bounded there by `K` (the one-variable estimate on the complex lines `t ↦ g(x + th)`);
* `norm_iteratedFDeriv_le`: `‖Dᵏf(x)‖ ≤ M/ρᵏ` if `f` is analytic on a set containing `B(x, kρ)` and bounded there by `M`
  (by induction, the estimate applied to `Dᵏ⁻¹f` on `B(x, ρ)`);
* `norm_taylor_le`: the Taylor coefficients `Dⁿf(v)/n!` of a map analytic on `B(v, R)` and bounded by `M` there have the
  norms at most `M(e/R)ⁿ` (`ρ = R/n`, `nⁿ/n! ≤ eⁿ`);
* `hasSum_taylor`: the Taylor series converges to `f(v + y)` for `‖y‖ < R/e` (it converges there by the bound, its sum
  is analytic and agrees with `f` near `v`, and the identity theorem on the ball);
* `analyticAt_tsum`: the coefficients of the sum are the sums of the coefficients, and Fubini for the absolutely
  summable double series on `B(v, R/(2e))`. -/

open Metric Set Filter Topology
open scoped Nat NNReal ENNReal

noncomputable section

namespace CoreLean
namespace AnalyticSeries

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **Cauchy's estimate at the centre**: `‖Dg(x)‖ ≤ K/ρ` for `g` holomorphic on `B(x, ρ)` and bounded there by `K`. -/
theorem norm_fderiv_le_center {g : E → G} {x : E} {ρ K : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ g (ball x ρ))
    (hb : ∀ y ∈ ball x ρ, ‖g y‖ ≤ K) : ‖fderiv ℂ g x‖ ≤ K / ρ := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb x (mem_ball_self hρ))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK hρ.le) fun h => ?_
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
  -- the complex line `t ↦ x + th` on the disc of the radius `ρ/‖h‖`
  have hmaps : MapsTo (fun t : ℂ => x + t • h) (ball (0 : ℂ) (ρ / ‖h‖)) (ball x ρ) := by
    intro t ht
    rw [mem_ball, dist_zero_right, lt_div_iff₀ hn] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    exact ht
  have hline : Differentiable ℂ (fun t : ℂ => x + t • h) :=
    (differentiable_const x).add (differentiable_id.smul_const h)
  have hφ : DifferentiableOn ℂ (fun t : ℂ => g (x + t • h)) (ball 0 (ρ / ‖h‖)) :=
    hd.comp hline.differentiableOn hmaps
  have hc := CauchyBanach.norm_deriv_le_of_ball (div_pos hρ hn) hφ fun t ht => hb _ (hmaps ht)
  -- the derivative of the line is `Dg(x)h`
  have hgx : HasFDerivAt g (fderiv ℂ g x) x :=
    ((hd x (mem_ball_self hρ)).differentiableAt (ball_mem_nhds x hρ)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℂ => x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const h).const_add x
  have hgx' : HasFDerivAt g (fderiv ℂ g x) (x + (0 : ℂ) • h) := by simpa using hgx
  have hcomp : HasDerivAt (fun t : ℂ => g (x + t • h)) (fderiv ℂ g x h) 0 := hgx'.comp_hasDerivAt (0 : ℂ) hl
  rw [hcomp.deriv] at hc
  calc ‖fderiv ℂ g x h‖ ≤ K / (ρ / ‖h‖) := hc
    _ = K / ρ * ‖h‖ := by rw [div_div_eq_mul_div, mul_div_right_comm]

/-- **The iterated estimate**: `‖Dᵏf(x)‖ ≤ M/ρᵏ` if `f` is analytic on `B ∋ x`, bounded on `B` by `M`, and the points
at the distance less than `kρ` from `x` lie in `B`. -/
theorem norm_iteratedFDeriv_le [CompleteSpace F] {f : E → F} {B : Set E} (hf : AnalyticOnNhd ℂ f B) {M : ℝ}
    (hb : ∀ x ∈ B, ‖f x‖ ≤ M) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ {x : E}, x ∈ B → (∀ z, dist z x < k * ρ → z ∈ B) → ‖iteratedFDeriv ℂ k f x‖ ≤ M / ρ ^ k := by
  induction k with
  | zero =>
    intro x hx _
    rw [norm_iteratedFDeriv_zero, pow_zero, div_one]
    exact hb x hx
  | succ k ih =>
    intro x hx hball
    have hk : 0 ≤ (k : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg k) hρ.le
    have hsub : ball x ρ ⊆ B := fun z hz => hball z (by
      rw [mem_ball] at hz
      push_cast
      linarith)
    have hd : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) (ball x ρ) :=
      ((hf.iteratedFDeriv k).mono hsub).differentiableOn
    have hbd : ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℂ k f y‖ ≤ M / ρ ^ k := fun y hy =>
      ih (hsub hy) fun z hz => hball z (by
        have := dist_triangle z y x
        rw [mem_ball] at hy
        push_cast
        linarith)
    have := norm_fderiv_le_center hρ hd hbd
    rw [norm_fderiv_iteratedFDeriv, div_div, ← pow_succ] at this
    exact this

/-- **The Taylor coefficients**: `‖Dⁿf(v)/n!‖ ≤ M(e/R)ⁿ` for `f` analytic on `B(v, R)` and bounded there by `M`. -/
theorem norm_taylor_le [CompleteSpace F] {f : E → F} {v : E} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball v R)) (hb : ∀ x ∈ ball v R, ‖f x‖ ≤ M) (n : ℕ) :
    ‖((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n f v‖ ≤ M * (Real.exp 1 / R) ^ n := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb v (mem_ball_self hR))
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, norm_iteratedFDeriv_zero, pow_zero, mul_one]
    exact hb v (mem_ball_self hR)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 < R / n := div_pos hR hn'
  have h := norm_iteratedFDeriv_le hf hb n hρ (mem_ball_self hR) fun z hz => by
    rw [mem_ball]
    rwa [mul_div_cancel₀ R hn'.ne'] at hz
  have hfac : (n : ℝ) ^ n / n ! ≤ Real.exp n := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hf0 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hRn : (0 : ℝ) < R ^ n := pow_pos hR n
  calc (n ! : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f v‖ ≤ (n ! : ℝ)⁻¹ * (M / (R / n) ^ n) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hf0.le)
    _ = M / R ^ n * ((n : ℝ) ^ n / n !) := by
        rw [div_pow]
        field_simp
    _ ≤ M / R ^ n * Real.exp n := mul_le_mul_of_nonneg_left hfac (div_nonneg hM hRn.le)
    _ = M * (Real.exp 1 / R) ^ n := by
        rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul, div_pow]
        ring

/-- **The Taylor series on `B(v, R/e)`**: for `f` analytic on `B(v, R)` and bounded there, and `‖y‖ < R/e`,
`Σ_n Dⁿf(v)(y, …, y)/n! = f(v + y)`. -/
theorem hasSum_taylor [CompleteSpace F] {f : E → F} {v : E} {R M : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball v R)) (hb : ∀ x ∈ ball v R, ‖f x‖ ≤ M) {y : E} (hy : ‖y‖ < R / Real.exp 1) :
    HasSum (fun n => (((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n f v) (fun _ => y)) (f (v + y)) := by
  set q : FormalMultilinearSeries ℂ E F := fun n => ((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n f v with hq
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hRe : 0 < R / Real.exp 1 := div_pos hR he
  set r : ℝ≥0 := ⟨R / Real.exp 1, hRe.le⟩ with hr
  have hr0 : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; exact hRe)
  have hrad : (r : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound M fun n => by
    calc ‖q n‖ * (r : ℝ) ^ n ≤ M * (Real.exp 1 / R) ^ n * (R / Real.exp 1) ^ n :=
          mul_le_mul_of_nonneg_right (norm_taylor_le hR hf hb n) (pow_nonneg hRe.le n)
      _ = M := by
          rw [mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm (Real.exp 1) R, div_self (mul_pos hR he).ne',
            one_pow, mul_one]
  have hg : HasFPowerSeriesOnBall (fun z => q.sum (z - v)) q v r := by
    have h := ((q.hasFPowerSeriesOnBall (hr0.trans_le hrad)).comp_sub v).mono hr0 hrad
    rwa [zero_add] at h
  -- `f` agrees with the sum of the series near `v`
  obtain ⟨p, r₀, hp⟩ := hf v (mem_ball_self hR)
  have hnear : ∀ z ∈ eball v (min r₀ r), f z = q.sum (z - v) := by
    intro z hz
    have hz0 : z - v ∈ eball (0 : E) r₀ := by
      rw [mem_eball, edist_zero_right, ← eDist_eq_eNorm_sub]
      exact lt_of_lt_of_le hz (min_le_left _ _)
    have hzq : z - v ∈ eball (0 : E) q.radius := by
      rw [mem_eball, edist_zero_right, ← eDist_eq_eNorm_sub]
      exact lt_of_lt_of_le hz ((min_le_right _ _).trans hrad)
    have h1 := hp.hasSum_iteratedFDeriv hz0
    rw [add_sub_cancel] at h1
    exact h1.unique (q.hasSum hzq)
  have hsub : eball v (r : ℝ≥0∞) ⊆ ball v R := by
    rw [Metric.eball_coe]
    exact ball_subset_ball (div_le_self hR.le (by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith))
  have hfg : EqOn f (fun z => q.sum (z - v)) (eball v (r : ℝ≥0∞)) := by
    have hU : IsPreconnected (eball v (r : ℝ≥0∞)) := by
      rw [Metric.eball_coe]
      exact (convex_ball v _).isPreconnected
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf.mono hsub)
      (fun z hz => hg.analyticAt_of_mem hz) hU (mem_eball_self hr0) ?_
    exact Filter.eventually_of_mem (eball_mem_nhds v (lt_min hp.r_pos hr0)) hnear
  have hyr : y ∈ eball (0 : E) (r : ℝ≥0∞) := by
    rw [Metric.eball_coe, mem_ball, dist_zero_right]
    exact hy
  have hmem : v + y ∈ eball v (r : ℝ≥0∞) := by
    rw [Metric.eball_coe, mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hy
  convert hg.hasSum hyr using 1
  exact hfg hmem

/-- **A series of holomorphic maps is holomorphic**: if every `f_ι` is analytic on `B(v, R)` and bounded there by
`M_ι`, with `Σ_ι M_ι < ∞`, then `x ↦ Σ_ι f_ι(x)` is analytic at `v`. -/
theorem analyticAt_tsum [CompleteSpace F] {ι : Type*} {f : ι → E → F} {v : E} {R : ℝ} {M : ι → ℝ} (hR : 0 < R)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball v R)) (hb : ∀ i, ∀ x ∈ ball v R, ‖f i x‖ ≤ M i) (hM : Summable M) :
    AnalyticAt ℂ (fun x => ∑' i, f i x) v := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  set c := Real.exp 1 / R with hc
  have hc0 : 0 < c := div_pos he hR
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hb i v (mem_ball_self hR))
  -- the coefficients and their sums
  set a : ι → FormalMultilinearSeries ℂ E F := fun i n => ((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n (f i) v with ha_def
  have ha : ∀ i n, ‖a i n‖ ≤ M i * c ^ n := fun i n => norm_taylor_le hR (hf i) (hb i) n
  have hsumn : ∀ n, Summable fun i => ‖a i n‖ := fun n =>
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ha i n) (hM.mul_right (c ^ n))
  set Q : FormalMultilinearSeries ℂ E F := fun n => ∑' i, a i n with hQ_def
  have hQ : ∀ n, ‖Q n‖ ≤ (∑' i, M i) * c ^ n := fun n => by
    calc ‖Q n‖ ≤ ∑' i, ‖a i n‖ := norm_tsum_le_tsum_norm (hsumn n)
      _ ≤ ∑' i, M i * c ^ n := (hsumn n).tsum_le_tsum (fun i => ha i n) (hM.mul_right (c ^ n))
      _ = (∑' i, M i) * c ^ n := tsum_mul_right
  have hS0 : 0 ≤ ∑' i, M i := tsum_nonneg hM0
  -- the radius `R/(2e)`
  have hr' : 0 < R / Real.exp 1 / 2 := by positivity
  set r : ℝ≥0 := ⟨R / Real.exp 1 / 2, hr'.le⟩ with hr
  have hr0 : (0 : ℝ≥0∞) < r := ENNReal.coe_pos.mpr (by rw [← NNReal.coe_pos]; exact hr')
  have hcr : c * (r : ℝ) = 1 / 2 := by
    show Real.exp 1 / R * (R / Real.exp 1 / 2) = 1 / 2
    field_simp
  have hrad : (r : ℝ≥0∞) ≤ Q.radius := Q.le_radius_of_bound (∑' i, M i) fun n => by
    calc ‖Q n‖ * (r : ℝ) ^ n ≤ (∑' i, M i) * c ^ n * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hQ n) (pow_nonneg r.2 n)
      _ = (∑' i, M i) * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow, hcr]
      _ ≤ (∑' i, M i) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) hS0
      _ = ∑' i, M i := mul_one _
  refine ⟨Q, r, hrad, hr0, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < R / Real.exp 1 / 2 := by
    rw [Metric.eball_coe, mem_ball, dist_zero_right] at hy
    exact hy
  have hyn : 0 ≤ ‖y‖ := norm_nonneg y
  -- the double series `d(n, i) = Dⁿf_i(v)(y, …, y)/n!`
  set d : ℕ × ι → F := fun x => a x.2 x.1 (fun _ => y) with hd_def
  have hdb : ∀ x : ℕ × ι, ‖d x‖ ≤ (1 / 2 : ℝ) ^ x.1 * M x.2 := fun x => by
    have h1 : ‖d x‖ ≤ ‖a x.2 x.1‖ * ‖y‖ ^ x.1 := by
      have := (a x.2 x.1).le_opNorm (fun _ => y)
      rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    have hcy : c * ‖y‖ ≤ 1 / 2 := by
      rw [← hcr]
      exact mul_le_mul_of_nonneg_left (by rw [hr]; exact hy'.le) hc0.le
    calc ‖d x‖ ≤ M x.2 * c ^ x.1 * ‖y‖ ^ x.1 := h1.trans (mul_le_mul_of_nonneg_right (ha _ _) (pow_nonneg hyn _))
      _ = M x.2 * (c * ‖y‖) ^ x.1 := by rw [mul_assoc, ← mul_pow]
      _ ≤ M x.2 * (1 / 2) ^ x.1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hc0.le hyn) hcy _) (hM0 _)
      _ = (1 / 2 : ℝ) ^ x.1 * M x.2 := mul_comm _ _
  have hgeo : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hdsum : Summable d :=
    Summable.of_norm_bounded (hgeo.mul_of_nonneg hM (fun n => by positivity) hM0) hdb
  -- the fibres over `n`: the coefficients of the sum
  have hfib_n : ∀ n, HasSum (fun i => d (n, i)) (Q n (fun _ => y)) := fun n =>
    (Summable.of_norm (hsumn n)).hasSum.mapL (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) F (fun _ => y))
  have h1 := hdsum.hasSum.prod_fiberwise hfib_n
  -- the fibres over `i`: the Taylor series of `f_i`
  have hyR : ‖y‖ < R / Real.exp 1 := by linarith
  have hfib_i : ∀ i, HasSum (fun n => d (n, i)) (f i (v + y)) := fun i => hasSum_taylor hR (hf i) (hb i) hyR
  have hswap : HasSum (fun x : ι × ℕ => d x.swap) (∑' x, d x) :=
    (Equiv.prodComm ι ℕ).hasSum_iff.mpr hdsum.hasSum
  have h2 := hswap.prod_fiberwise hfib_i
  convert h1 using 1
  exact h2.tsum_eq

end AnalyticSeries
end CoreLean

end
