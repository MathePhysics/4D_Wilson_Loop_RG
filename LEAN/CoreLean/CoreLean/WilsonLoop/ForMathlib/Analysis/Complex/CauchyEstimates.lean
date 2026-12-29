module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Cauchy estimates for the iterated derivatives of holomorphic maps of several variables

For a map `g : E → F` of class `C^k` at `x`, the `k`-th iterated derivative at `x`, evaluated on
the diagonal `(v, …, v)`, is the `k`-th derivative at `0` of the slice `t ↦ g (x + t • v)`
(`ContDiffAt.iteratedDeriv_comp_line`).  For `g` analytic between complex normed spaces, the
Cauchy estimate of one variable on the slice then bounds it by the values of `g` along the line
(`AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line`): if `x + t • v ∈ s` and
`‖g (x + t • v)‖ ≤ M` whenever `‖t‖ σ < R`, then `‖D^k g(x)(v, …, v)‖ ≤ k! M σ^k / R^k`.  The scale
`σ ≥ 0` is typically a seminorm of `v` (`σ = ‖v‖` gives the estimate on a ball,
`AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball`); `σ = 0` is allowed, and then the
derivatives of positive order vanish on the diagonal.

## Main results

* `ContDiffAt.iteratedDeriv_comp_line`: `(d/dt)^k g (x + t • v) |_{t=0} = D^k g(x)(v, …, v)` for
  `g` of class `C^k` at `x`, over any nontrivially normed field;
  `ContDiffOn.iteratedDeriv_comp_line` is the form on an open set.
* `AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line`: the Cauchy estimate along a line.
* `AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball`: the Cauchy estimate on a ball,
  `‖D^k g(x)(v, …, v)‖ ≤ k! M ‖v‖^k / R^k` if `‖g‖ ≤ M` on `ball x R`.
* `norm_fderiv_le_of_forall_mem_ball_norm_le`: the estimate of order one of the operator norm,
  `‖D g(x)‖ ≤ M / R` for `g` complex differentiable on `ball x R` with `‖g‖ ≤ M` there.
* `norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le`: the same for a difference,
  `‖D g(x) - D h(x)‖ ≤ M / R` if `‖g - h‖ ≤ M` on `ball x R`.
* `lipschitzOnWith_of_forall_mem_ball_norm_le`: a holomorphic map bounded by `M` on
  `ball x (R + r)` is `M / r`-Lipschitz on `ball x R`.
* `lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le`: its derivative is `M / R²`-Lipschitz on
  `ball x R` if `‖g‖ ≤ M` on `ball x (3 R)`, in any dimension.  The consequences for the regularity
  of holomorphic maps (`DifferentiableOn.locallyLipschitzOn_fderiv`, …) are in
  `HolomorphicAnalytic.lean`.
* `norm_iteratedFDeriv_le_of_ball_of_differentiableOn`: the estimate of order `k` of the operator
  norm, `‖D^k g(x)‖ ≤ M / R^k` for `g` bounded by `M` on a set containing `ball x (k R)` on which
  `D^j g` is complex differentiable for `j < k`; `ContDiffOn.norm_iteratedFDeriv_le_of_ball` and
  `AnalyticOnNhd.norm_iteratedFDeriv_le_of_ball` are its forms for maps of class `C^k` on an open
  set and for analytic maps, and `AnalyticOnNhd.norm_fderiv_fderiv_le_of_ball` is its case `k = 2`
  written with `D (D g)`.
* `AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line`: if `‖g (x + t • v)‖ ≤ K ‖t‖^(k+1)` for
  small `t`, then `D^k g(x)(v, …, v) = 0`; the Taylor coefficients of a map which vanishes to the
  order `k + 1` along a line vanish up to the order `k`.

## Implementation notes

* The estimates of order `k ≥ 2` assume analyticity or differentiability of the iterated
  derivatives, not only complex differentiability: Mathlib does not know that a complex
  differentiable map of several variables is analytic, and without it the iterated derivative
  carries no information.  `HolomorphicAnalytic.lean` proves it for a finite-dimensional `E`
  (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`), using the estimates of this file.  The
  estimates of order `1` assume complex differentiability only.  Upstream has the same estimates
  of the operator norms: `CoreLean.AnalyticSeries.norm_fderiv_le_center` and
  `CoreLean.AnalyticSeries.norm_iteratedFDeriv_le`
  (and the order-one variants `CoreLean.SchwarzCauchy.cauchy_fderiv`,
  `CoreLean.CauchyBanach.norm_fderiv_le`); this file imports Mathlib only.
* Upstream proves special cases of the slice identity along rays from `0` for maps analytic on a
  ball or at `0`: `CoreLean.Ward.iteratedDeriv_ray`, `CoreLean.hasDerivAt_fderiv_ray`
  (`CubicCauchy`), `CoreLean.Linearising.hasDerivAt_ray`.
* A Mathlib candidate, for `Mathlib/Analysis/Complex/Liouville.lean`, next to
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`.
-/

@[expose] public section

open Metric Set Filter Topology

section Line

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {g : E → F} {x : E}

/-- **The iterated derivative on the diagonal is the derivative of a slice**: for `g` of class
`C^n` at `x` and `k ≤ n`, the `k`-th derivative at `0` of `t ↦ g (x + t • v)` is
`D^k g(x)(v, …, v)`. -/
theorem ContDiffAt.iteratedDeriv_comp_line {n : WithTop ℕ∞} (hg : ContDiffAt 𝕜 n g x) (v : E)
    {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun t : 𝕜 ↦ g (x + t • v)) 0 = iteratedFDeriv 𝕜 k g x fun _ ↦ v := by
  -- an open neighbourhood `s` of `x` on which `g` is of class `C^k`
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn hk (by simp)
  obtain ⟨s, hsu, hs, hx⟩ := _root_.mem_nhds_iff.1 hu
  set ℓ : 𝕜 →L[𝕜] E := ContinuousLinearMap.toSpanSingleton 𝕜 v
  set s' : Set E := (x + ·) ⁻¹' s
  have hs' : IsOpen s' := hs.preimage (continuous_const.add continuous_id)
  have hs'' : IsOpen (ℓ ⁻¹' s') := hs'.preimage ℓ.continuous
  have h0 : ℓ 0 ∈ s' := by simpa [s'] using hx
  have hh : ContDiffOn 𝕜 k (fun z ↦ g (x + z)) s' :=
    (hgu.mono hsu).comp (contDiffOn_const.add contDiffOn_id) fun _ hz ↦ hz
  have e : (fun t : 𝕜 ↦ g (x + t • v)) = (fun z ↦ g (x + z)) ∘ ℓ := by
    funext t; simp [ℓ]
  rw [iteratedDeriv_eq_iteratedFDeriv, e,
    ← iteratedFDerivWithin_of_isOpen k hs'' (show (0 : 𝕜) ∈ ℓ ⁻¹' s' from h0),
    ℓ.iteratedFDerivWithin_comp_right hh hs'.uniqueDiffOn hs''.uniqueDiffOn h0 le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen k hs' h0, iteratedFDeriv_comp_add_left]
  simp [ℓ]

/-- **The iterated derivative on the diagonal is the derivative of a slice**, on an open set: for
`g` of class `C^n` on an open set `s ∋ x` and `k ≤ n`, the `k`-th derivative at `0` of
`t ↦ g (x + t • v)` is `D^k g(x)(v, …, v)`. -/
theorem ContDiffOn.iteratedDeriv_comp_line {s : Set E} {n : WithTop ℕ∞}
    (hg : ContDiffOn 𝕜 n g s) (hs : IsOpen s) (hx : x ∈ s) (v : E) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (fun t : 𝕜 ↦ g (x + t • v)) 0 = iteratedFDeriv 𝕜 k g x fun _ ↦ v :=
  (hg.contDiffAt (hs.mem_nhds hx)).iteratedDeriv_comp_line v hk

end Line

section FirstOrder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {g : E → F}

/-- **Cauchy estimate of order one**: a map `g` complex differentiable on `ball x R` with
`‖g‖ ≤ M` there has `‖D g(x)‖ ≤ M / R`.  For each `v`, the one-variable estimate
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) on the circles of radius `ρ < R / ‖v‖` of
the slice `t ↦ g (x + t • v)` gives `‖D g(x) v‖ ≤ M / ρ`, and `ρ` increases to `R / ‖v‖`.
Upstream's `CoreLean.AnalyticSeries.norm_fderiv_le_center` is the same statement. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le {x : E} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball x R)) (hM : ∀ y ∈ ball x R, ‖g y‖ ≤ M) :
    ‖fderiv ℂ g x‖ ≤ M / R := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hR.le) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmaps : ∀ t : ℂ, ‖t‖ < R / ‖v‖ → x + t • v ∈ ball x R := fun t ht ↦ by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← lt_div_iff₀ hv0]
  have hφ : HasDerivAt (fun t : ℂ ↦ g (x + t • v)) (fderiv ℂ g x v) 0 := by
    have hl : HasDerivAt (fun t : ℂ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hgx : HasFDerivAt g (fderiv ℂ g x) (x + (0 : ℂ) • v) := by
      simpa using (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))).hasFDerivAt
    exact hgx.comp_hasDerivAt (0 : ℂ) hl
  -- the estimate on the circles of radius `ρ < R / ‖v‖`
  have hcau : ∀ ρ ∈ Ioo 0 (R / ‖v‖), ‖fderiv ℂ g x v‖ ≤ M / ρ := by
    rintro ρ ⟨hρ, hρR⟩
    have hd : DifferentiableOn ℂ (fun t : ℂ ↦ g (x + t • v)) (closedBall 0 ρ) := by
      intro t ht
      have htR : x + t • v ∈ ball x R :=
        hmaps t (by rw [mem_closedBall_zero_iff] at ht; linarith)
      exact ((hg.differentiableAt (isOpen_ball.mem_nhds htR)).comp t
        ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
    rw [← hφ.deriv]
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hd.diffContOnCl_ball subset_rfl)
      fun t ht ↦ hM _ (hmaps t (by rw [mem_sphere_zero_iff_norm] at ht; linarith))
  have hlim : Tendsto (fun ρ : ℝ ↦ M / ρ) (𝓝[<] (R / ‖v‖)) (𝓝 (M / (R / ‖v‖))) :=
    ((continuousAt_const.div continuousAt_id (div_pos hR hv0).ne').tendsto).mono_left
      nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT (div_pos hR hv0)) hcau)
  rwa [div_div_eq_mul_div, mul_div_right_comm] at h

/-- **Cauchy estimate of order one for a difference**: for `g` and `h` complex differentiable on
`ball x R` with `‖g y - h y‖ ≤ M` there, `‖D g(x) - D h(x)‖ ≤ M / R`; the estimate
`norm_fderiv_le_of_forall_mem_ball_norm_le` for `g - h`. -/
theorem norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le {h : E → F} {x : E} {R M : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball x R)) (hh : DifferentiableOn ℂ h (ball x R))
    (hM : ∀ y ∈ ball x R, ‖g y - h y‖ ≤ M) : ‖fderiv ℂ g x - fderiv ℂ h x‖ ≤ M / R := by
  have hx : ball x R ∈ 𝓝 x := ball_mem_nhds x hR
  rw [← fderiv_sub (hg.differentiableAt hx) (hh.differentiableAt hx)]
  exact norm_fderiv_le_of_forall_mem_ball_norm_le hR (hg.sub hh) hM

/-- **A bounded holomorphic map is Lipschitz on a smaller ball**: for `g` complex differentiable
on `ball x (R + r)` with `‖g‖ ≤ M` there, `g` is `M / r`-Lipschitz on `ball x R`.  On `ball x R`,
`‖D g‖ ≤ M / r` by the estimate of order one on the balls of radius `r`, and the ball is convex.
Upstream proves special cases with `x = 0`: `CoreLean.RelativeAverage.lip_half_ball`
(`2K/R`-Lipschitz on the closed half-ball), `CoreLean.ParamDeriv.half_ball_lip` and
`CoreLean.CauchyBanach.norm_sub_le_of_ball`. -/
theorem lipschitzOnWith_of_forall_mem_ball_norm_le {x : E} {R r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball x (R + r))) (hM : ∀ y ∈ ball x (R + r), ‖g y‖ ≤ M) :
    LipschitzOnWith (M / r).toNNReal g (ball x R) := by
  have hsub : ∀ z ∈ ball x R, ball z r ⊆ ball x (R + r) := fun z hz ↦
    ball_subset_ball' (by rw [mem_ball] at hz; linarith)
  refine (convex_ball x R).lipschitzOnWith_of_nnNorm_fderiv_le (fun z hz ↦ hg.differentiableAt
    (isOpen_ball.mem_nhds (hsub z hz (mem_ball_self hr)))) fun z hz ↦ ?_
  rw [← norm_toNNReal]
  exact Real.toNNReal_le_toNNReal (norm_fderiv_le_of_forall_mem_ball_norm_le hr
    (hg.mono (hsub z hz)) fun w hw ↦ hM w (hsub z hz hw))

/-- **The derivative of a bounded holomorphic map is Lipschitz**: for `g` complex differentiable
on `ball x (3 R)` with `‖g‖ ≤ M` there, `D g` is `M / R²`-Lipschitz on `ball x R`.  The map `g`
is `M / R`-Lipschitz on `ball x (2 R)` (`lipschitzOnWith_of_forall_mem_ball_norm_le`); for
`y, y' ∈ ball x R`, the estimate of order one for the difference of `w ↦ g (w + (y - y'))` and `g`
on `ball y' R` then bounds `‖D g(y) - D g(y')‖` by `(M / R) ‖y - y'‖ / R`.  No second derivative
of `g` is used.  Upstream's `CoreLean.ParamDeriv.fderiv_lip` (`x = 0`, constant `32 / 3`, on the
ball of radius `r / 8` for a bound on `ball 0 r`) is a special case, with `R = r / 3`. -/
theorem lipschitzOnWith_fderiv_of_forall_mem_ball_norm_le {x : E} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball x (3 * R))) (hM : ∀ y ∈ ball x (3 * R), ‖g y‖ ≤ M) :
    LipschitzOnWith (M / R ^ 2).toNNReal (fderiv ℂ g) (ball x R) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self (by positivity)))
  have h3 : 2 * R + R = 3 * R := by ring
  have hd : ∀ z ∈ ball x (2 * R), DifferentiableAt ℂ g z := fun z hz ↦
    hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))
  -- `g` is `M / R`-Lipschitz on `ball x (2 R)`
  have hlip : ∀ a ∈ ball x (2 * R), ∀ b ∈ ball x (2 * R), ‖g a - g b‖ ≤ M / R * ‖a - b‖ := by
    intro a ha b hb
    have h := (lipschitzOnWith_of_forall_mem_ball_norm_le (R := 2 * R) hR (by rwa [h3])
      (by rwa [h3])).dist_le_mul a ha b hb
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
  refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  rw [mem_ball] at hy hy'
  -- on `ball y' R`, both `w` and `w + (y - y')` lie in `ball x (2 R)`
  have hw : ∀ w ∈ ball y' R, w ∈ ball x (2 * R) ∧ w + (y - y') ∈ ball x (2 * R) := by
    intro w hw
    rw [mem_ball] at hw
    refine ⟨by rw [mem_ball]; linarith [dist_triangle w y' x], ?_⟩
    rw [mem_ball, dist_eq_norm, show w + (y - y') - x = (w - y') + (y - x) by abel]
    rw [dist_eq_norm] at hw hy
    linarith [norm_add_le (w - y') (y - x)]
  have h := norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le (g := fun w ↦ g (w + (y - y')))
    (h := g) (M := M / R * ‖y - y'‖) hR
    (fun w hw' ↦ ((hd _ (hw w hw').2).comp w
      (differentiableAt_id.add_const (y - y'))).differentiableWithinAt)
    (fun w hw' ↦ (hd w (hw w hw').1).differentiableWithinAt)
    (fun w hw' ↦ by simpa using hlip _ (hw w hw').2 w (hw w hw').1)
  rw [fderiv_comp_add_right, add_sub_cancel] at h
  refine h.trans_eq ?_
  field_simp

end FirstOrder

section IteratedOperatorNorm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {g : E → F}

/-- **Cauchy estimate for the operator norm of the iterated derivatives**: let the iterated
derivatives `D^j g`, `j < k`, be complex differentiable on a set `s`, with `‖g‖ ≤ M` on `s`.  Then
`‖D^k g(x)‖ ≤ M / R^k` if `x ∈ s` and `ball x (k R) ⊆ s`.  By induction on `k`, from the estimate
of order one (`norm_fderiv_le_of_forall_mem_ball_norm_le`) applied to `D^(k-1) g` on
`ball x R`.  `AnalyticOnNhd.norm_iteratedFDeriv_le_of_ball` and
`ContDiffOn.norm_iteratedFDeriv_le_of_ball` are its forms for analytic maps and for maps of class
`C^k` on an open set.  Upstream's `CoreLean.AnalyticSeries.norm_iteratedFDeriv_le` is the analytic
form. -/
theorem norm_iteratedFDeriv_le_of_ball_of_differentiableOn {s : Set E} {k : ℕ}
    (hg : ∀ j < k, DifferentiableOn ℂ (iteratedFDeriv ℂ j g) s) {M R : ℝ}
    (hM : ∀ y ∈ s, ‖g y‖ ≤ M) (hR : 0 < R) {x : E} (hx : x ∈ s) (hs : ball x (k * R) ⊆ s) :
    ‖iteratedFDeriv ℂ k g x‖ ≤ M / R ^ k := by
  induction k generalizing x with
  | zero => simpa using hM x hx
  | succ k ih =>
    have hsub : ∀ y ∈ ball x R, ball y (k * R) ⊆ s := fun y hy ↦
      (ball_subset_ball' (by push_cast at hy ⊢; rw [mem_ball] at hy; linarith)).trans hs
    have hxR : ball x R ⊆ s :=
      (ball_subset_ball (by push_cast; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])).trans hs
    have h := norm_fderiv_le_of_forall_mem_ball_norm_le hR ((hg k k.lt_succ_self).mono hxR)
      fun y hy ↦ ih (fun j hj ↦ hg j (hj.trans k.lt_succ_self)) (hxR hy) (hsub y hy)
    rwa [norm_fderiv_iteratedFDeriv, div_div, ← pow_succ] at h

/-- **Cauchy estimate for the operator norm of the iterated derivatives of a map of class
`C^k`**: for `g` of class `C^k` on an open set `s` with `‖g‖ ≤ M` there, `‖D^k g(x)‖ ≤ M / R^k`
if `x ∈ s` and `ball x (k R) ⊆ s`. -/
theorem ContDiffOn.norm_iteratedFDeriv_le_of_ball {s : Set E} {k : ℕ} (hg : ContDiffOn ℂ k g s)
    (hs' : IsOpen s) {M R : ℝ} (hM : ∀ y ∈ s, ‖g y‖ ≤ M) (hR : 0 < R) {x : E} (hx : x ∈ s)
    (hs : ball x (k * R) ⊆ s) : ‖iteratedFDeriv ℂ k g x‖ ≤ M / R ^ k :=
  norm_iteratedFDeriv_le_of_ball_of_differentiableOn (fun j hj ↦
    (hg.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hj) hs'.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen j hs' hy).symm) hM hR hx hs

end IteratedOperatorNorm

section Cauchy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {g : E → F}

/-- **Cauchy estimate along a line**: let `g` be analytic on a set `s`, and let `σ ≥ 0`, `R > 0`.
If `x + t • v ∈ s` and `‖g (x + t • v)‖ ≤ M` for all `t` with `‖t‖ σ < R`, then
`‖D^k g(x)(v, …, v)‖ ≤ k! M σ^k / R^k`. -/
theorem AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line {s : Set E} (hg : AnalyticOnNhd ℂ g s)
    {x v : E} {σ R M : ℝ} (hσ : 0 ≤ σ) (hR : 0 < R)
    (hline : ∀ t : ℂ, ‖t‖ * σ < R → x + t • v ∈ s)
    (hM : ∀ t : ℂ, ‖t‖ * σ < R → ‖g (x + t • v)‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k g x fun _ ↦ v‖ ≤ k.factorial * M * σ ^ k / R ^ k := by
  have hx : x ∈ s := by simpa using hline 0 (by simpa using hR)
  rw [← (hg x hx).contDiffAt.iteratedDeriv_comp_line (n := ⊤) v le_top]
  set φ : ℂ → F := fun t ↦ g (x + t • v)
  -- the Cauchy estimate on each circle `‖t‖ = 1/u` along which the line stays in `s`
  have hcau : ∀ u : ℝ, σ / R < u → ‖iteratedDeriv k φ 0‖ ≤ k.factorial * M * u ^ k := by
    intro u hu
    have hu0 : 0 < u := (div_nonneg hσ hR.le).trans_lt hu
    have hlt : ∀ t : ℂ, ‖t‖ ≤ u⁻¹ → ‖t‖ * σ < R := fun t ht ↦ by
      rw [div_lt_iff₀ hR] at hu
      calc ‖t‖ * σ ≤ u⁻¹ * σ := mul_le_mul_of_nonneg_right ht hσ
        _ < R := by rw [inv_mul_lt_iff₀ hu0]; linarith
    have hd : DifferentiableOn ℂ φ (closedBall 0 u⁻¹) := fun t ht ↦
      ((hg _ (hline t (hlt t (by simpa using ht)))).differentiableAt.comp t
        ((differentiableAt_id.smul_const v).const_add x)).differentiableWithinAt
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (inv_pos.2 hu0)
      (hd.diffContOnCl_ball subset_rfl) fun t ht ↦ hM t (hlt t (by simp_all))
    rwa [inv_pow, div_inv_eq_mul] at hC
  -- letting the radius increase to `R / σ`
  have hcont : Tendsto (fun u : ℝ ↦ k.factorial * M * u ^ k) (𝓝[>] (σ / R))
      (𝓝 (k.factorial * M * (σ / R) ^ k)) :=
    ((continuous_const.mul (continuous_pow k)).tendsto _).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun u hu ↦ hcau u hu)
  rwa [div_pow, ← mul_div_assoc] at this

/-- **Cauchy estimate on a ball**: for `g` analytic on `ball x R` with `‖g‖ ≤ M` there,
`‖D^k g(x)(v, …, v)‖ ≤ k! M ‖v‖^k / R^k`. -/
theorem AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_ball {x : E} {R M : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball x R)) (hR : 0 < R) (hM : ∀ y ∈ ball x R, ‖g y‖ ≤ M) (k : ℕ)
    (v : E) : ‖iteratedFDeriv ℂ k g x fun _ ↦ v‖ ≤ k.factorial * M * ‖v‖ ^ k / R ^ k := by
  have hline : ∀ t : ℂ, ‖t‖ * ‖v‖ < R → x + t • v ∈ ball x R := fun t ht ↦ by
    simpa [norm_smul] using ht
  exact hg.norm_iteratedFDeriv_apply_le_of_line (norm_nonneg v) hR hline
    (fun t ht ↦ hM _ (hline t ht)) k

/-- **Cauchy estimate for the operator norm of the iterated derivatives of an analytic map**: for
`g` analytic on a set `s` with `‖g‖ ≤ M` there, `‖D^k g(x)‖ ≤ M / R^k` if `x ∈ s` and
`ball x (k R) ⊆ s`; a case of `norm_iteratedFDeriv_le_of_ball_of_differentiableOn`.  Upstream's
`CoreLean.AnalyticSeries.norm_iteratedFDeriv_le` is the same statement. -/
theorem AnalyticOnNhd.norm_iteratedFDeriv_le_of_ball {s : Set E} (hg : AnalyticOnNhd ℂ g s)
    {M R : ℝ} (hM : ∀ y ∈ s, ‖g y‖ ≤ M) (hR : 0 < R) (k : ℕ) {x : E} (hx : x ∈ s)
    (hs : ball x (k * R) ⊆ s) : ‖iteratedFDeriv ℂ k g x‖ ≤ M / R ^ k :=
  norm_iteratedFDeriv_le_of_ball_of_differentiableOn
    (fun j _ ↦ (hg.iteratedFDeriv j).differentiableOn) hM hR hx hs

/-- **Cauchy estimate for the second derivative on a ball**: for `g` analytic on `ball x (2 R)`
with `‖g‖ ≤ M` there, `‖D (D g)(x)‖ ≤ M / R²`; the case `k = 2` of
`AnalyticOnNhd.norm_iteratedFDeriv_le_of_ball`. -/
theorem AnalyticOnNhd.norm_fderiv_fderiv_le_of_ball {x : E} {R M : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball x (2 * R))) (hR : 0 < R) (hM : ∀ y ∈ ball x (2 * R), ‖g y‖ ≤ M) :
    ‖fderiv ℂ (fderiv ℂ g) x‖ ≤ M / R ^ 2 := by
  have h := hg.norm_iteratedFDeriv_le_of_ball hM hR 2 (mem_ball_self (by positivity))
    (by norm_num)
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h

/-- **A map vanishing to the order `k + 1` along a line has no Taylor coefficient of order `k`
there**: for `g` analytic on `s`, if `x + t • v ∈ s` and `‖g (x + t • v)‖ ≤ K ‖t‖^(k+1)` for
`‖t‖ < δ`, then `D^k g(x)(v, …, v) = 0`.  The Cauchy estimate on the circle of radius `ρ < δ`
(`AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line`) bounds it by `k! K ρ`, for every such `ρ`. -/
theorem AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line {s : Set E} (hg : AnalyticOnNhd ℂ g s)
    {x v : E} {k : ℕ} {K δ : ℝ} (hδ : 0 < δ) (hline : ∀ t : ℂ, ‖t‖ < δ → x + t • v ∈ s)
    (hK : ∀ t : ℂ, ‖t‖ < δ → ‖g (x + t • v)‖ ≤ K * ‖t‖ ^ (k + 1)) :
    iteratedFDeriv ℂ k g x (fun _ ↦ v) = 0 := by
  have hK0 : 0 ≤ K := by
    have ht : ‖((δ / 2 : ℝ) : ℂ)‖ < δ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK _ ht)) (pow_pos (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; positivity) _)
  have hle : ∀ ρ ∈ Ioo 0 δ, ‖iteratedFDeriv ℂ k g x fun _ ↦ v‖ ≤ k.factorial * K * ρ := by
    rintro ρ ⟨hρ, hρδ⟩
    have hlt : ∀ t : ℂ, ‖t‖ * 1 < ρ → ‖t‖ < δ := fun t ht ↦ by linarith
    have h := hg.norm_iteratedFDeriv_apply_le_of_line (M := K * ρ ^ (k + 1)) zero_le_one hρ
      (fun t ht ↦ hline t (hlt t ht)) (fun t ht ↦ (hK t (hlt t ht)).trans <| by
        gcongr
        linarith) k
    refine h.trans_eq ?_
    field_simp
    ring
  have hcont : Tendsto (fun ρ : ℝ ↦ k.factorial * K * ρ) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul ((k.factorial : ℝ) * K)
  exact norm_le_zero_iff.1 (ge_of_tendsto hcont (eventually_of_mem (Ioo_mem_nhdsGT hδ) hle))

end Cauchy
