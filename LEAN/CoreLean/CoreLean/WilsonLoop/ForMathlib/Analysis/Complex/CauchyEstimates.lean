import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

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
* `AnalyticOnNhd.iteratedFDeriv_apply_eq_zero_of_line`: if `‖g (x + t • v)‖ ≤ K ‖t‖^(k+1)` for
  small `t`, then `D^k g(x)(v, …, v) = 0`; the Taylor coefficients of a map which vanishes to the
  order `k + 1` along a line vanish up to the order `k`.

## Implementation notes

* The estimates of order `k ≥ 2` assume analyticity, not only complex differentiability: Mathlib
  does not yet know that a complex differentiable map of several variables is analytic, and
  without it the iterated derivative carries no information.  The estimates of order `1` under
  complex differentiability alone are upstream's `CoreLean.SchwarzCauchy.cauchy_fderiv` and
  `CoreLean.CauchyBanach.norm_fderiv_le`.
* Upstream proves special cases of the slice identity along rays from `0` for maps analytic on a
  ball or at `0`: `CoreLean.Ward.iteratedDeriv_ray`, `CoreLean.hasDerivAt_fderiv_ray`
  (`CubicCauchy`), `CoreLean.Linearising.hasDerivAt_ray`.
* A Mathlib candidate, for `Mathlib/Analysis/Complex/Liouville.lean`, next to
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`.
-/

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
