module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

@[expose] public section

/-!
# Limits and series of holomorphic maps of several variables

Weierstrass's theorem for maps `E → F` between complex normed spaces, `F` complete: a uniform limit
of holomorphic maps on an open set is holomorphic (`TendstoUniformlyOn.differentiableOn`), with no
finite-dimensionality, and so is a locally uniform limit if `E` is locally compact
(`TendstoLocallyUniformlyOn.differentiableOn'`, generalising Mathlib's unprimed
`TendstoLocallyUniformlyOn.differentiableOn` from `U : Set ℂ`).  The derivatives converge too:
uniformly on the sets whose thickening lies in `U`
(`TendstoUniformlyOn.tendstoUniformlyOn_fderiv`), and locally uniformly if `E` is locally compact
(`TendstoLocallyUniformlyOn.fderiv`).  By Cauchy's estimate of order one for a difference
(`norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le`), the derivatives of maps converging
uniformly on `ball x (2 r)` are uniformly Cauchy on `ball x r`; they converge uniformly, since
`E →L[ℂ] F` is complete, and the limit of the maps is differentiable with the limit of the
derivatives as derivative (`hasFDerivAt_of_tendstoUniformlyOnFilter`).  In infinite dimension,
Mathlib's locally uniform convergence (on a neighbourhood of each point which depends on the
accuracy) is too weak for this argument, which needs uniform convergence on a ball.

Mathlib's `Complex.differentiableOn_tsum_of_summable_norm` says that a series of holomorphic
functions of one complex variable, bounded on an open set by a summable sequence, is holomorphic
there.  This file proves the same for maps `E → F`, with no finite-dimensionality:
`Complex.differentiableOn_tsum_of_summable_norm'`, generalising Mathlib's unprimed
`Complex.differentiableOn_tsum_of_summable_norm` from `U : Set ℂ`.

The proof bounds the derivatives by Cauchy's estimate of order one
(`norm_fderiv_le_of_forall_mem_ball_norm_le`): a holomorphic map bounded by `u` on a ball of radius
`2r` has derivatives bounded by `u/r` on the ball of radius `r`, and a series whose derivatives are
bounded by a summable sequence may be differentiated term by term
(`hasFDerivAt_tsum_of_isPreconnected`).

The Core uses it for the holomorphy of the logarithm of a polymer sum in several complex
parameters (`thm:polymer-logarithm`, e.g. the pair `(A', J)` of the step).

A Mathlib candidate, for `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`.
-/

open Filter Metric Set Topology

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

section Weierstrass

variable [CompleteSpace F] {φ : Filter ι} [φ.NeBot] {f : ι → E → F} {g : E → F} {U : Set E}

/-- **Weierstrass's theorem in several variables**: a uniform limit of holomorphic maps on an open
set is holomorphic.  `E` may be of infinite dimension.  The derivatives of the maps are uniformly
Cauchy on the ball of radius `r` around each point if the ball of radius `2 r` lies in `U`
(`norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le`), so they converge uniformly there,
and the limit `g` has the limit of the derivatives as derivative
(`hasFDerivAt_of_tendstoUniformlyOnFilter`). -/
theorem TendstoUniformlyOn.differentiableOn (hf : TendstoUniformlyOn f g φ U)
    (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) U) (hU : IsOpen U) : DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  set r := R / 2
  have hr : 0 < r := half_pos hR
  have hsub : ∀ y ∈ ball x r, ball y r ⊆ U := fun y hy z hz ↦ hRU <| by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x, show r = R / 2 from rfl]
  -- the derivatives are uniformly Cauchy on `ball x r`
  have hcauchy : UniformCauchySeqOn (fun n ↦ fderiv ℂ (f n)) φ (ball x r) := by
    intro u hu
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    have h1 : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) U ∧ ∀ y ∈ U, dist (g y) (f n y) < ε * r / 3 :=
      hF.and (Metric.tendstoUniformlyOn_iff.1 hf _ (by positivity))
    filter_upwards [h1.prod_mk h1] with nm ⟨⟨hn, hn'⟩, hm, hm'⟩ y hy
    refine hεu ?_
    rw [dist_eq_norm]
    have h2 := norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le (M := 2 * (ε * r / 3)) hr
      (hn.mono (hsub y hy)) (hm.mono (hsub y hy)) fun z hz ↦ by
        have hzU := hsub y hy hz
        have h3 := dist_triangle_left (f nm.1 z) (f nm.2 z) (g z)
        rw [dist_eq_norm] at h3
        linarith [hn' z hzU, hm' z hzU]
    calc _ ≤ 2 * (ε * r / 3) / r := h2
      _ < ε := by
        rw [mul_div_assoc, mul_div_right_comm, mul_div_cancel_right₀ _ hr.ne']
        linarith
  -- so they converge uniformly on `ball x r`, `E →L[ℂ] F` being complete
  have hunif : TendstoUniformlyOn (fun n ↦ fderiv ℂ (f n))
      (fun y ↦ limUnder φ fun n ↦ fderiv ℂ (f n) y) φ (ball x r) :=
    hcauchy.tendstoUniformlyOn_of_tendsto fun y hy ↦
      tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (hcauchy.cauchy_map hy))
  refine (hasFDerivAt_of_tendstoUniformlyOnFilter (f := f)
    ((tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1 hunif).mono_right
      (le_principal_iff.2 (ball_mem_nhds x hr))) ?_ ?_).differentiableAt.differentiableWithinAt
  · filter_upwards [hF.prod_mk (hU.mem_nhds hx)] with nz ⟨hn, hz⟩
    exact (hn.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  · filter_upwards [hU.mem_nhds hx] with y hy using hf.tendsto_at hy

/-- **Weierstrass's theorem in several variables, locally uniform form**: if `E` is locally compact
(for instance finite-dimensional), a locally uniform limit of holomorphic maps on an open set is
holomorphic.  The convergence is uniform on the compact neighbourhoods of each point, and
`TendstoUniformlyOn.differentiableOn` applies on their interiors.  This generalises Mathlib's
`TendstoLocallyUniformlyOn.differentiableOn` (for `U : Set ℂ`) with the same hypotheses; the
Mathlib PR would generalise the unprimed lemma in place, and the prime only avoids the clash
here. -/
theorem TendstoLocallyUniformlyOn.differentiableOn' [LocallyCompactSpace E]
    (hf : TendstoLocallyUniformlyOn f g φ U) (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) U)
    (hU : IsOpen U) : DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨K, ⟨hKx, hK⟩, hKU⟩ := (compact_basis_nhds x).mem_iff.mp (hU.mem_nhds hx)
  have h := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hf K hKU hK).mono
    interior_subset
  have hd := h.differentiableOn (hF.mono fun n hn ↦ hn.mono (interior_subset.trans hKU))
    isOpen_interior
  exact (hd.differentiableAt (interior_mem_nhds.2 hKx)).differentiableWithinAt

/-- **The derivatives converge uniformly**: if holomorphic maps converge uniformly to `g` on an open
set `U`, their derivatives converge uniformly to `D g` on every set `K` whose `r`-thickening lies
in `U`.  The limit `g` is holomorphic (`TendstoUniformlyOn.differentiableOn`), and the estimate of
order one for `f n - g` on the balls of radius `r` around the points of `K`
(`norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le`) gives
`‖D f n - D g‖ ≤ sup_U ‖f n - g‖ / r` on `K`. -/
theorem TendstoUniformlyOn.tendstoUniformlyOn_fderiv (hf : TendstoUniformlyOn f g φ U)
    (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) U) (hU : IsOpen U) {K : Set E} {r : ℝ} (hr : 0 < r)
    (hK : thickening r K ⊆ U) :
    TendstoUniformlyOn (fun n ↦ fderiv ℂ (f n)) (fderiv ℂ g) φ K := by
  have hg := hf.differentiableOn hF hU
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) U ∧ ∀ y ∈ U, dist (g y) (f n y) < ε * r / 2 :=
    hF.and (Metric.tendstoUniformlyOn_iff.1 hf _ (by positivity))
  filter_upwards [h1] with n ⟨hn, hn'⟩ y hy
  have hsub : ball y r ⊆ U := (ball_subset_thickening hy r).trans hK
  have h2 := norm_fderiv_sub_fderiv_le_of_forall_mem_ball_norm_sub_le (M := ε * r / 2) hr
    (hg.mono hsub) (hn.mono hsub) fun z hz ↦ by
      rw [← dist_eq_norm]
      exact (hn' z (hsub hz)).le
  rw [dist_eq_norm]
  calc _ ≤ ε * r / 2 / r := h2
    _ < ε := by
      rw [div_right_comm, mul_div_cancel_right₀ _ hr.ne']
      linarith

/-- **The derivatives converge locally uniformly**: if `E` is locally compact and holomorphic maps
converge locally uniformly to `g` on an open set `U`, their derivatives converge locally uniformly
to `D g` on `U`.  The version of Mathlib's `TendstoLocallyUniformlyOn.deriv` for maps of several
complex variables (which also allows `φ = ⊥`). -/
theorem TendstoLocallyUniformlyOn.fderiv [LocallyCompactSpace E]
    (hf : TendstoLocallyUniformlyOn f g φ U) (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (f n) U)
    (hU : IsOpen U) : TendstoLocallyUniformlyOn (fun n ↦ fderiv ℂ (f n)) (fderiv ℂ g) φ U := by
  have : ProperSpace E := ProperSpace.of_locallyCompactSpace ℂ
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  have hV : thickening δ K ⊆ U := (thickening_subset_cthickening δ K).trans hKδ
  have hfV : TendstoUniformlyOn f g φ (thickening δ K) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hf _ hKδ hK.cthickening).mono
      (thickening_subset_cthickening δ K)
  exact hfV.tendstoUniformlyOn_fderiv (hF.mono fun n hn ↦ hn.mono hV) isOpen_thickening hδ
    subset_rfl

end Weierstrass

/-- **A series of holomorphic maps bounded by a summable sequence is holomorphic**: if each
`f i : E → F` is holomorphic on an open set `U` with `‖f i‖ ≤ u i` there and `Σ u i < ∞`, then
`x ↦ Σ' i, f i x` is holomorphic on `U`.  The version of
`Complex.differentiableOn_tsum_of_summable_norm` for maps of several complex variables. -/
theorem Complex.differentiableOn_tsum_of_summable_norm' [CompleteSpace F] {f : ι → E → F}
    {u : ι → ℝ} {U : Set E} (hu : Summable u) (hf : ∀ i, DifferentiableOn ℂ (f i) U) (hU : IsOpen U)
    (hfu : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) :
    DifferentiableOn ℂ (fun x ↦ ∑' i, f i x) U := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  set r := R / 2
  have hr : 0 < r := half_pos hR
  -- on `B(x, r)` the balls `B(y, r)` stay in `B(x, R) ⊆ U`
  have hsub : ∀ y ∈ ball x r, ball y r ⊆ U := fun y hy z hz ↦ hRU <| by
    rw [mem_ball] at hy hz ⊢
    linarith [dist_triangle z y x, show r = R / 2 from rfl]
  have hd : ∀ i, ∀ y ∈ ball x r, HasFDerivAt (f i) (fderiv ℂ (f i) y) y := fun i y hy ↦
    ((hf i).differentiableAt (hU.mem_nhds (hsub y hy (mem_ball_self hr)))).hasFDerivAt
  have hb : ∀ i, ∀ y ∈ ball x r, ‖fderiv ℂ (f i) y‖ ≤ u i / r := fun i y hy ↦
    norm_fderiv_le_of_forall_mem_ball_norm_le hr ((hf i).mono (hsub y hy))
      fun z hz ↦ hfu i z (hsub y hy hz)
  have hs : Summable fun i ↦ u i / r := hu.div_const r
  have h0 : Summable fun i ↦ f i x := Summable.of_norm_bounded hu fun i ↦ hfu i x hx
  exact (hasFDerivAt_tsum_of_isPreconnected hs isOpen_ball (convex_ball x r).isPreconnected hd hb
    (mem_ball_self hr) h0 (mem_ball_self hr)).differentiableAt.differentiableWithinAt
