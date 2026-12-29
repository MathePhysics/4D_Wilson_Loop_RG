module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.TaylorSeries
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.MeanValue
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Holomorphic maps of several complex variables are analytic

Let `E` be a finite-dimensional complex normed space and `F` a complex Banach space.  A map
`f : E → F` complex differentiable on an open set `U` is analytic on `U`
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`): the two conventions for "holomorphic in
several variables", `DifferentiableOn ℂ f U` and `AnalyticOnNhd ℂ f U`, agree
(`Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional`).  Mathlib proves this for
`f : ℂ → F` only (`DifferentiableOn.analyticOnNhd`, by the Cauchy integral formula).

## Main results

* `DifferentiableOn.locallyLipschitzOn_fderiv`, `DifferentiableOn.continuousOn_fderiv_of_isOpen`:
  the derivative of a holomorphic map is locally Lipschitz, hence continuous; `E` may be of
  infinite dimension.
* `DifferentiableOn.fderiv_apply`: the directional derivatives `y ↦ D f(y) v` of a holomorphic map
  are holomorphic; `E` may be of infinite dimension.
* `DifferentiableOn.norm_iteratedFDeriv_le_of_forall_mem_ball_norm_le`,
  `DifferentiableOn.le_radius_of_forall_mem_ball_norm_le`: for `f` holomorphic on `ball x R` with
  `‖f‖ ≤ M` there, `‖D^n f(x)‖ ≤ M n^n / R^n`, and the Taylor series has radius at least `R / e`.
* `DifferentiableOn.hasFPowerSeriesOnBall_of_finiteDimensional`: a holomorphic map on `ball x R`
  is the sum of its Taylor series `Σ (n!)⁻¹ D^n f(x)(y, …, y)` on the ball of radius `R / e`.
* `DifferentiableOn.analyticAt_of_finiteDimensional`,
  `DifferentiableOn.analyticOnNhd_of_finiteDimensional`,
  `DifferentiableOn.analyticOn_of_finiteDimensional`, and the equivalences
  `Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional`,
  `Complex.analyticOn_iff_differentiableOn_of_finiteDimensional`,
  `Complex.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional` and their forms on
  `univ`: analyticity.
* `DifferentiableOn.contDiffOn_of_finiteDimensional`,
  `DifferentiableOn.fderiv_of_finiteDimensional`,
  `DifferentiableOn.iteratedFDeriv_of_finiteDimensional`: a holomorphic map is of class `C^n` for
  every `n`, `ω` included, and its iterated derivatives are holomorphic.

The statements which need the finite dimension and generalise a Mathlib statement for `f : ℂ → F`
carry the suffix `_of_finiteDimensional`, to avoid the clash with that statement; in a Mathlib PR
they would replace it.

## Implementation notes

The route avoids Cauchy integrals in several variables (polydiscs, Osgood's lemma).
1. The derivative `D f` is locally Lipschitz, by the Cauchy estimate of order one applied to the
   differences `w ↦ f (w + δ) - f w` (`lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le`).
2. Hence the difference quotients `t⁻¹ (f (y + t v) - f y)`, which are holomorphic in `y`, converge
   uniformly near each point to `D f(y) v` as `t → 0`
   (`Convex.norm_image_sub_sub_le_of_lipschitzOnWith`), and Weierstrass's theorem
   (`TendstoUniformlyOn.differentiableOn`) makes `y ↦ D f(y) v` holomorphic.  Up to this point
   `E` may be of infinite dimension.
3. In finite dimension, a map into `E →L[ℂ] F` is of class `C^n` as soon as its applications are
   (`contDiffOn_clm_apply`), so by induction `f` is of class `C^n` for every `n : ℕ`.
4. On a line, `t ↦ f (x + t y)` is the sum of its Taylor series
   (`Complex.hasSum_taylorSeries_on_ball`) and its derivatives at `0` are `D^n f(x)(y, …, y)`
   (`ContDiffOn.iteratedDeriv_comp_line`).  The Cauchy estimate of the operator norms
   `‖D^n f(x)‖ ≤ M n^n / R^n` (`ContDiffOn.norm_iteratedFDeriv_le_of_ball`, on the balls of radius
   `R / n`) bounds the radius of the series from below by `R / e`, as `n^n / n! ≤ e^n`; in finite
   dimension `f` is bounded on the closed balls of radius `R' < R`, so no bound is assumed.

The radius `R / e` is smaller than the radius `R` on which the series converges to `f`: the radius
of a formal multilinear series is defined by the operator norms of the multilinear maps
`D^n f(x) / n!`, whereas the Cauchy estimate of one variable bounds their values on the diagonal;
the norm of a symmetric `n`-linear map exceeds the supremum of its diagonal values on the unit
ball by the polarisation constant, which is `n^n / n!` in a general normed space.

The theorem holds for any complex Banach space `E` (Graves–Taylor–Hille–Zorn); step 3 uses the
finite dimension.

A Mathlib candidate, for `Mathlib/Analysis/Complex/CauchyIntegral.lean` (or a new file next to it),
where the statements for `f : ℂ → F` would become special cases.

## References

The Core (`BALABAN_CORE.tex`) calls "holomorphic" maps of several complex variables on polydiscs of
`ℂ^σ` (lem:parameter-expansion) and on complexified fields (lem:complex-gaussian(iii),
lem:remainder-local, def:fluctuation-activities); this file joins the two conventions of the Lean.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Nat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {s : Set E}

/-! ### Regularity in any dimension -/

/-- **The derivative of a holomorphic map is locally Lipschitz**: for `f` complex differentiable on
an open set `s`, `D f` is locally Lipschitz on `s`
(`lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le` on a ball around each point on which `f` is
bounded, by continuity).  The space `E` may be of
infinite dimension. -/
theorem DifferentiableOn.locallyLipschitzOn_fderiv (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : LocallyLipschitzOn s (fderiv ℂ f) := by
  intro x hx
  have hc : ∀ᶠ y in 𝓝 x, ‖f y‖ < ‖f x‖ + 1 ∧ y ∈ s :=
    ((hf.continuousOn.continuousAt (hs.mem_nhds hx)).norm.eventually
      (gt_mem_nhds (lt_add_one _))).and (hs.mem_nhds hx)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hc
  have h3 : 3 * (ρ / 3) = ρ := by ring
  refine ⟨_, ball x (ρ / 3), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)),
    lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le (M := ‖f x‖ + 1) (by positivity) ?_
      fun y hy ↦ ?_⟩
  · rw [h3]
    exact hf.mono fun y hy ↦ (hball y hy).2
  · rw [h3] at hy
    exact (hball y hy).1.le

/-- **The derivative of a holomorphic map is continuous**: for `f` complex differentiable on an
open set `s`, `D f` is continuous on `s`; the space `E` may be of infinite dimension. -/
theorem DifferentiableOn.continuousOn_fderiv_of_isOpen (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : ContinuousOn (fderiv ℂ f) s :=
  (hf.locallyLipschitzOn_fderiv hs).continuousOn

variable [CompleteSpace F]

/-- **The directional derivatives of a holomorphic map are holomorphic**: for `f` complex
differentiable on an open set `s` and `v : E`, the map `y ↦ D f(y) v` is complex differentiable
on `s`.  `E` may be of infinite dimension.  Near each point, `D f` is `K`-Lipschitz
(`DifferentiableOn.locallyLipschitzOn_fderiv`), so the difference quotients
`t⁻¹ (f (y + t v) - f y)`, holomorphic in `y`, are within `K ‖t‖ ‖v‖² / 2` of `D f(y) v`
(`Convex.norm_image_sub_sub_le_of_lipschitzOnWith`); they converge uniformly as `t → 0`, and the
limit is holomorphic (`TendstoUniformlyOn.differentiableOn`).  Upstream's audited
`CoreLean.ParamDeriv.fderiv_apply_differentiableOn` (on `ball 0 (R / 4)` for `φ` bounded on
`ball 0 R`) is a special case. -/
theorem DifferentiableOn.fderiv_apply (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) (v : E) :
    DifferentiableOn ℂ (fun y ↦ fderiv ℂ f y v) s := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := hf.locallyLipschitzOn_fderiv hs hx
  rw [hs.nhdsWithin_eq hx] at ht
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hs.mem_nhds hx))
  have hlip : LipschitzOnWith K (fderiv ℂ f) (ball x ρ) := hK.mono fun z hz ↦ (hρt hz).1
  have hder : ∀ z ∈ ball x ρ, HasFDerivWithinAt f (fderiv ℂ f z) (ball x ρ) z := fun z hz ↦
    (hf.differentiableAt (hs.mem_nhds (hρt hz).2)).hasFDerivAt.hasFDerivWithinAt
  -- for `y ∈ ball x (ρ / 2)` and `‖t‖ ‖v‖ < ρ / 2`, the segment `[y, y + t v]` lies in `ball x ρ`
  have hmem : ∀ y ∈ ball x (ρ / 2), ∀ t : ℂ, ‖t‖ * ‖v‖ < ρ / 2 → y + t • v ∈ ball x ρ := by
    intro y hy t htv
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [add_sub_right_comm]
    linarith [norm_add_le (y - x) (t • v), norm_smul t v]
  have hsmall : ∀ t : ℂ, ‖t‖ < ρ / 2 / (‖v‖ + 1) → ‖t‖ * ‖v‖ < ρ / 2 := fun t htv ↦ by
    rw [lt_div_iff₀ (by positivity)] at htv
    nlinarith [norm_nonneg t]
  set q : ℂ → E → F := fun t y ↦ t⁻¹ • (f (y + t • v) - f y)
  -- the difference quotients are within `K ‖t‖ ‖v‖²` of the directional derivative
  have hest : ∀ y ∈ ball x (ρ / 2), ∀ t : ℂ, t ≠ 0 → ‖t‖ * ‖v‖ < ρ / 2 →
      ‖q t y - fderiv ℂ f y v‖ ≤ K / 2 * ‖t‖ * ‖v‖ ^ 2 := by
    intro y hy t ht htv
    have h := (convex_ball x ρ).norm_image_sub_sub_le_of_lipschitzOnWith hder hlip
      (ball_subset_ball (half_le_self hρ.le) hy) (hmem y hy t htv)
    rw [add_sub_cancel_left, norm_smul] at h
    have he : q t y - fderiv ℂ f y v = t⁻¹ • (f (y + t • v) - f y - fderiv ℂ f y (t • v)) := by
      simp only [q, map_smul, smul_sub, inv_smul_smul₀ ht]
    rw [he, norm_smul, norm_inv]
    calc ‖t‖⁻¹ * ‖f (y + t • v) - f y - fderiv ℂ f y (t • v)‖
        ≤ ‖t‖⁻¹ * (K / 2 * (‖t‖ * ‖v‖) ^ 2) := by gcongr
      _ = K / 2 * ‖t‖ * ‖v‖ ^ 2 := by field_simp
  have hunif : TendstoUniformlyOn q (fun y ↦ fderiv ℂ f y v) (𝓝[≠] 0) (ball x (ρ / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hη : 0 < min (ρ / 2 / (‖v‖ + 1)) (ε / (K * ‖v‖ ^ 2 + 1)) := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hη)]
      with t ht htη y hy
    rw [mem_ball_zero_iff, lt_min_iff] at htη
    rw [dist_comm, dist_eq_norm]
    refine (hest y hy t ht (hsmall t htη.1)).trans_lt ?_
    have h1 := (lt_div_iff₀ (by positivity)).1 htη.2
    nlinarith [norm_nonneg t, sq_nonneg ‖v‖, K.2]
  have hdiff : ∀ᶠ t in 𝓝[≠] (0 : ℂ), DifferentiableOn ℂ (q t) (ball x (ρ / 2)) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ)
      (show 0 < ρ / 2 / (‖v‖ + 1) by positivity))] with t ht y hy
    rw [mem_ball_zero_iff] at ht
    have h1 : DifferentiableAt ℂ f (y + t • v) :=
      hf.differentiableAt (hs.mem_nhds (hρt (hmem y hy t (hsmall t ht))).2)
    have h2 : DifferentiableAt ℂ f y := hf.differentiableAt (hs.mem_nhds
      (hρt (ball_subset_ball (half_le_self hρ.le) hy)).2)
    exact (((h1.comp y (differentiableAt_id.add_const (t • v))).sub h2).const_smul
      t⁻¹).differentiableWithinAt
  exact ((hunif.differentiableOn hdiff isOpen_ball).differentiableAt
    (ball_mem_nhds x (half_pos hρ))).differentiableWithinAt

variable [FiniteDimensional ℂ E]

/-- A holomorphic map of finitely many variables on an open set is of class `C^n` for every
`n : ℕ`: by induction on `n`, since the directional derivatives are holomorphic
(`DifferentiableOn.fderiv_apply`) and a map into `E →L[ℂ] F` is of class `C^n` as soon as its
applications are (`contDiffOn_clm_apply`).  The step to analyticity; afterwards,
`DifferentiableOn.contDiffOn_of_finiteDimensional` is the general statement. -/
private theorem contDiffOn_nat_of_differentiableOn (n : ℕ) {f : E → F}
    (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) : ContDiffOn ℂ n f s := by
  induction n generalizing f with
  | zero => exact contDiffOn_zero.2 hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨hf, by simp, contDiffOn_clm_apply.2 fun v ↦ ih (hf.fderiv_apply hs v)⟩

/-- **Cauchy estimate of the iterated derivatives of a holomorphic map of several variables**: for
`E` finite-dimensional and `f` complex differentiable on `ball x R` with `‖f‖ ≤ M` there,
`‖D^n f(x)‖ ≤ M n^n / R^n`: the estimate of the operator norm
(`ContDiffOn.norm_iteratedFDeriv_le_of_ball`) on the balls of radius `R / n`. -/
theorem DifferentiableOn.norm_iteratedFDeriv_le_of_forall_mem_ball_norm_le {x : E} {R M : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hR : 0 < R) (hM : ∀ y ∈ ball x R, ‖f y‖ ≤ M)
    (n : ℕ) : ‖iteratedFDeriv ℂ n f x‖ ≤ M * n ^ n / R ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hM x (mem_ball_self hR)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ((contDiffOn_nat_of_differentiableOn n hf isOpen_ball).norm_iteratedFDeriv_le_of_ball
    isOpen_ball hM (R := R / n) (by positivity) (mem_ball_self hR)
    (by rw [mul_div_cancel₀ _ hn'.ne'])).trans_eq ?_
  rw [div_pow]
  field_simp

/-- **The radius of the Taylor series of a holomorphic map of several variables**: for `E`
finite-dimensional and `f` complex differentiable on `ball x R` with `‖f‖ ≤ M` there, the radius
of the Taylor series `Σ (n!)⁻¹ D^n f(x)` is at least `R / e`, by
`DifferentiableOn.norm_iteratedFDeriv_le_of_forall_mem_ball_norm_le` and `n^n / n! ≤ e^n`.  The
bound `M` only enters through the existence of a bound. -/
theorem DifferentiableOn.le_radius_of_forall_mem_ball_norm_le {x : E} {R M : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hR : 0 < R) (hM : ∀ y ∈ ball x R, ‖f y‖ ≤ M) :
    ENNReal.ofReal (R / Real.exp 1) ≤
      FormalMultilinearSeries.radius (fun n ↦ (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hR))
  refine FormalMultilinearSeries.le_radius_of_bound _ M fun n ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), norm_smul, norm_inv, Complex.norm_natCast]
  have hfac : (n : ℝ) ^ n / n ! ≤ Real.exp 1 ^ n := by
    simpa [← Real.exp_nat_mul] using Real.pow_div_factorial_le_exp (n : ℝ) n.cast_nonneg n
  calc (n ! : ℝ)⁻¹ * ‖iteratedFDeriv ℂ n f x‖ * (R / Real.exp 1) ^ n
      ≤ (n ! : ℝ)⁻¹ * (M * n ^ n / R ^ n) * (R / Real.exp 1) ^ n := by
        gcongr
        exact hf.norm_iteratedFDeriv_le_of_forall_mem_ball_norm_le hR hM n
    _ = M * ((n : ℝ) ^ n / n !) / Real.exp 1 ^ n := by rw [div_pow]; field_simp
    _ ≤ M * Real.exp 1 ^ n / Real.exp 1 ^ n := by gcongr
    _ = M := by field_simp

/-- **The Taylor series of a holomorphic map of several variables**: let `E` be finite-dimensional
and `f` complex differentiable on `ball x R`.  Then `f` is the sum of its Taylor series
`Σ (n!)⁻¹ D^n f(x)(y, …, y)` on the ball of radius `R / e` around `x`.  The series converges to
`f` on all of `ball x R` (`Complex.hasSum_taylorSeries_on_ball` along each line); the radius
`R / e` comes from `DifferentiableOn.le_radius_of_forall_mem_ball_norm_le` on the balls of radius
`R' < R`, on whose closures `f` is bounded (see the module docstring for why it is smaller than
`R`). -/
theorem DifferentiableOn.hasFPowerSeriesOnBall_of_finiteDimensional {x : E} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hR : 0 < R) :
    HasFPowerSeriesOnBall f (fun n ↦ (n ! : ℂ)⁻¹ • iteratedFDeriv ℂ n f x) x
      (ENNReal.ofReal (R / Real.exp 1)) := by
  have hcd : ∀ n : ℕ, ContDiffOn ℂ n f (ball x R) := fun n ↦
    contDiffOn_nat_of_differentiableOn n hf isOpen_ball
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨?_, ENNReal.ofReal_pos.2 (by positivity), fun {y} hy ↦ ?_⟩
  · -- the radius, from the bounds of `f` on the closed balls of radius `R' = r e < R`
    have : ProperSpace E := FiniteDimensional.proper ℂ E
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr' : (r : ℝ) < R / Real.exp 1 := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hr
    have hR' : (r : ℝ) * Real.exp 1 < R := (lt_div_iff₀ he).1 hr'
    have hr0' : (0 : ℝ) < r := lt_of_le_of_ne r.2 (NNReal.coe_ne_zero.2 hr0).symm
    obtain ⟨M, hM⟩ := (isCompact_closedBall x ((r : ℝ) * Real.exp 1)).exists_bound_of_continuousOn
      (hf.continuousOn.mono (closedBall_subset_ball hR'))
    have h := (hf.mono (ball_subset_ball hR'.le)).le_radius_of_forall_mem_ball_norm_le
      (by positivity) fun y hy ↦ hM y (ball_subset_closedBall hy)
    rwa [mul_div_cancel_right₀ _ he.ne', ENNReal.ofReal_coe_nnreal] at h
  · -- the sum along the line through `x` in the direction `y`
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    have hyR : ‖y‖ < R := hy.trans_le (div_le_self hR.le (Real.one_le_exp zero_le_one))
    set ρ := 2 * R / (R + ‖y‖)
    have hρ1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by positivity)]
      linarith
    have hline : ∀ t ∈ ball (0 : ℂ) ρ, x + t • y ∈ ball x R := by
      intro t ht
      rw [mem_ball_zero_iff] at ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have h1 : ρ * ‖y‖ < R := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith [norm_nonneg y, norm_nonneg t]
    have hφ : DifferentiableOn ℂ (fun t : ℂ ↦ f (x + t • y)) (ball 0 ρ) := fun t ht ↦
      ((hf.differentiableAt (isOpen_ball.mem_nhds (hline t ht))).comp t
        ((differentiableAt_id.smul_const y).const_add x)).differentiableWithinAt
    have H := Complex.hasSum_taylorSeries_on_ball hφ hρ1
    simp only [sub_zero, one_pow, one_smul] at H
    convert H using 2 with n
    rw [smul_apply,
      (hcd n).iteratedDeriv_comp_line isOpen_ball (mem_ball_self hR) y le_rfl]

/-- **A holomorphic map of several variables is analytic**: for `E` finite-dimensional and `f`
complex differentiable on a neighbourhood `s` of `x`, `f` is analytic at `x`.  The version of
Mathlib's `DifferentiableOn.analyticAt` for maps of several complex variables. -/
theorem DifferentiableOn.analyticAt_of_finiteDimensional {x : E} (hf : DifferentiableOn ℂ f s)
    (hx : s ∈ 𝓝 x) : AnalyticAt ℂ f x := by
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 hx
  exact ((hf.mono hRs).hasFPowerSeriesOnBall_of_finiteDimensional hR).analyticAt

/-- **A holomorphic map of several variables is analytic**: for `E` finite-dimensional, a map
complex differentiable on an open set is analytic there.  The version of Mathlib's
`DifferentiableOn.analyticOnNhd` for maps of several complex variables. -/
theorem DifferentiableOn.analyticOnNhd_of_finiteDimensional (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : AnalyticOnNhd ℂ f s := fun _ hx ↦
  hf.analyticAt_of_finiteDimensional (hs.mem_nhds hx)

/-- **Holomorphic is analytic in several variables**: for `E` finite-dimensional and `s` open,
`f` is analytic on `s` iff it is complex differentiable on `s`.  The version of Mathlib's
`Complex.analyticOnNhd_iff_differentiableOn` for maps of several complex variables. -/
theorem Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s ↔ DifferentiableOn ℂ f s :=
  ⟨AnalyticOnNhd.differentiableOn, fun hf ↦ hf.analyticOnNhd_of_finiteDimensional hs⟩

/-- For `E` finite-dimensional, `f` is analytic at `x` iff it is complex differentiable near `x`.
The version of Mathlib's `Complex.analyticAt_iff_eventually_differentiableAt` for maps of several
complex variables. -/
theorem Complex.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional {x : E} :
    AnalyticAt ℂ f x ↔ ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
  ⟨fun h ↦ h.eventually_analyticAt.mono fun _ hy ↦ hy.differentiableAt, fun h ↦
    DifferentiableOn.analyticAt_of_finiteDimensional (s := {y | DifferentiableAt ℂ f y})
      (fun _ hy ↦ hy.differentiableWithinAt) h⟩

/-- **A holomorphic map of several variables is smooth**: for `E` finite-dimensional, a map
complex differentiable on an open set is of class `C^n` there for every `n`, `ω` included. -/
theorem DifferentiableOn.contDiffOn_of_finiteDimensional {n : WithTop ℕ∞}
    (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) : ContDiffOn ℂ n f s :=
  (hf.analyticOnNhd_of_finiteDimensional hs).contDiffOn_of_completeSpace

/-- **The derivative of a holomorphic map of several variables is holomorphic**: for `E`
finite-dimensional and `f` complex differentiable on an open set `s`, so is `D f`.  The version of
Mathlib's `DifferentiableOn.deriv` for maps of several complex variables. -/
theorem DifferentiableOn.fderiv_of_finiteDimensional (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : DifferentiableOn ℂ (fderiv ℂ f) s :=
  (hf.analyticOnNhd_of_finiteDimensional hs).fderiv.differentiableOn

/-- For `E` finite-dimensional, a complex differentiable map `f : E → F` is analytic at every
point. -/
theorem Differentiable.analyticAt_of_finiteDimensional (hf : Differentiable ℂ f) (x : E) :
    AnalyticAt ℂ f x :=
  hf.differentiableOn.analyticAt_of_finiteDimensional univ_mem

/-- For `E` finite-dimensional, a complex differentiable map `f : E → F` is of class `C^n` for
every `n`, `ω` included. -/
theorem Differentiable.contDiff_of_finiteDimensional {n : WithTop ℕ∞} (hf : Differentiable ℂ f) :
    ContDiff ℂ n f :=
  contDiff_iff_contDiffAt.2 fun x ↦ (hf.analyticAt_of_finiteDimensional x).contDiffAt

/-- For `E` finite-dimensional, a map complex differentiable on an open set is analytic within it.
The version of Mathlib's `DifferentiableOn.analyticOn` for maps of several complex variables. -/
theorem DifferentiableOn.analyticOn_of_finiteDimensional (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) : AnalyticOn ℂ f s :=
  (hf.analyticOnNhd_of_finiteDimensional hs).analyticOn

/-- For `E` finite-dimensional and `s` open, `f` is analytic within `s` iff it is complex
differentiable on `s`.  The version of Mathlib's `Complex.analyticOn_iff_differentiableOn` for maps
of several complex variables. -/
theorem Complex.analyticOn_iff_differentiableOn_of_finiteDimensional (hs : IsOpen s) :
    AnalyticOn ℂ f s ↔ DifferentiableOn ℂ f s := by
  rw [hs.analyticOn_iff_analyticOnNhd]
  exact Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional hs

/-- For `E` finite-dimensional, `f : E → F` is analytic everywhere iff it is complex
differentiable.  The version of Mathlib's `Complex.analyticOnNhd_univ_iff_differentiable` for maps
of several complex variables. -/
theorem Complex.analyticOnNhd_univ_iff_differentiable_of_finiteDimensional :
    AnalyticOnNhd ℂ f univ ↔ Differentiable ℂ f := by
  rw [← differentiableOn_univ]
  exact Complex.analyticOnNhd_iff_differentiableOn_of_finiteDimensional isOpen_univ

/-- For `E` finite-dimensional, `f : E → F` is analytic on `univ` iff it is complex
differentiable.  The version of Mathlib's `Complex.analyticOn_univ_iff_differentiable` for maps
of several complex variables. -/
theorem Complex.analyticOn_univ_iff_differentiable_of_finiteDimensional :
    AnalyticOn ℂ f univ ↔ Differentiable ℂ f := by
  rw [analyticOn_univ]
  exact Complex.analyticOnNhd_univ_iff_differentiable_of_finiteDimensional

/-- **The iterated derivatives of a holomorphic map of several variables are holomorphic**: for
`E` finite-dimensional and `f` complex differentiable on an open set `s`, so is every `D^k f`.  The
Cauchy estimates of the operator norms (`norm_iteratedFDeriv_le_of_ball_of_differentiableOn`) then
apply to `f` directly. -/
theorem DifferentiableOn.iteratedFDeriv_of_finiteDimensional (hf : DifferentiableOn ℂ f s)
    (hs : IsOpen s) (k : ℕ) : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) s :=
  ((hf.analyticOnNhd_of_finiteDimensional hs).iteratedFDeriv k).differentiableOn

/-- For `E` finite-dimensional, the derivative of a complex differentiable map `f : E → F` is
complex differentiable.  The version of Mathlib's `Differentiable.deriv` for maps of several
complex variables. -/
theorem Differentiable.fderiv_of_finiteDimensional (hf : Differentiable ℂ f) :
    Differentiable ℂ (fderiv ℂ f) :=
  differentiableOn_univ.1 (hf.differentiableOn.fderiv_of_finiteDimensional isOpen_univ)
