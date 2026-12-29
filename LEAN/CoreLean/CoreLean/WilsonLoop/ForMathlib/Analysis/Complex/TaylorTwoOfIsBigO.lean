module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SecondOrderExpansion

/-!
# The Taylor polynomial of degree two from an expansion on a real subspace

If a holomorphic map `f` (of class `C²` over `ℂ` at `0`) agrees on the image of a real-linear map
`ι` with a function `q` homogeneous of degree two, up to `O(‖v‖³)`, then its Taylor polynomial of
degree two at `0` is `q` on that image: `f(0) + Df(0)(ι v) + ½ D²f(0)(ι v, ι v) = q(v)`.  This is
how one identifies the part of degree two of a holomorphic function from its real values, as in the
proof of Core `lem:remainder-local`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`), where
`T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩` is read off from the real `A`.  The Taylor polynomial of degree two
of a finite sum is the sum of those of the terms.

## Main statements

* `fderiv_fderiv_fun_sum_apply`: `D²(Σ_i f_i)(x)(v, w) = Σ_i D²f_i(x)(v, w)`.
* `ContDiffAt.taylor_two_eq_of_isBigO`: the Taylor polynomial of degree two of `f` at `0` on the
  image of `ι` is `q`.
-/

@[expose] public section

open Asymptotics Filter Topology

section Sum

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The second derivative of a finite sum** is the sum of the second derivatives, for terms of
class `C²` at the point. -/
theorem fderiv_fderiv_fun_sum_apply {f : ι → E → F} {u : Finset ι} {x : E}
    (h : ∀ i ∈ u, ContDiffAt 𝕜 2 (f i) x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ ∑ i ∈ u, f i y) x v w =
      ∑ i ∈ u, fderiv 𝕜 (fderiv 𝕜 (f i)) x v w := by
  have hs := congrArg (fun T ↦ T ![v, w])
    (iteratedFDeriv_fun_sum_apply (n := 2) (x := x) (f := f) (u := u) h)
  simpa [iteratedFDeriv_two_apply] using hs

end Sum

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Taylor polynomial of degree two from an expansion on a real subspace**: if `f` is of
class `C²` over `ℂ` at `0`, `ι : V → E` is real-linear, `q` is homogeneous of degree two over `ℝ`,
and `f(ι v) = q(v) + O(‖v‖³)` for `v → 0`, then `f(0) + Df(0)(ι v) + ½ D²f(0)(ι v, ι v) = q(v)` for
every `v`: on the line through `ι v` the expansion of `f` at `0` is `t² q(v) + O(|t|³)`, whose
coefficients are those of the Taylor polynomial. -/
theorem ContDiffAt.taylor_two_eq_of_isBigO {f : E → F} (hf : ContDiffAt ℂ 2 f 0)
    (ι : V →ₗ[ℝ] E) {q : V → F} (hq : ∀ (t : ℝ) (v : V), q (t • v) = t ^ 2 • q v)
    (h : (fun v ↦ f (ι v) - q v) =O[𝓝 0] fun v ↦ ‖v‖ ^ 3) (v : V) :
    f 0 + fderiv ℂ f 0 (ι v) + (2 : ℝ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0 (ι v) (ι v) = q v := by
  have hq₀ : q 0 = 0 := by simpa using hq 0 0
  -- the value at `0`
  have hf₀ : f 0 = 0 := by
    have h' : (fun v ↦ f (ι v) - q v) =O[𝓝 0] fun v ↦ ‖v - 0‖ ^ 3 := by simpa using h
    simpa [hq₀] using h'.eq_zero_of_norm_pow (by norm_num)
  -- the expansion on the line through `ι v`
  have hline : (fun t : ℝ ↦ f (t • ι v) - (t : ℂ) ^ 2 • q v) =O[𝓝 0] fun t ↦ ‖t‖ ^ 3 := by
    have ht : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
    have h₁ := h.comp_tendsto ht
    refine (h₁.congr_left fun t ↦ ?_).trans ?_
    · simp only [Function.comp_apply, map_smul, hq, ← Complex.coe_smul, Complex.ofReal_pow]
    · refine ((isBigO_refl (fun t : ℝ ↦ ‖t‖ ^ 3) _).const_mul_left (‖v‖ ^ 3)).congr_left
        fun t ↦ ?_
      simp only [Function.comp_apply, norm_smul, mul_pow, mul_comm]
  -- the derivative
  have hf₁ : fderiv ℂ f 0 (ι v) = 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ f (t • ι v) - (t : ℂ) ^ 2 • q v)
        (fderiv ℂ f 0 (ι v) - 0) 0 := by
      refine HasDerivAt.sub ?_ ?_
      · have hl : HasDerivAt (fun t : ℝ ↦ t • ι v) (ι v) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ι v)
        have hF := ((hf.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ)
        rw [← zero_smul ℝ (ι v)] at hF
        simpa [Function.comp_def] using hF.comp_hasDerivAt (0 : ℝ) hl
      · have := ((Complex.ofRealCLM.hasDerivAt (x := 0)).pow 2).smul_const (q v)
        simpa using this
    have hline' : (fun t : ℝ ↦ f (t • ι v) - (t : ℂ) ^ 2 • q v) =O[𝓝 0]
        fun t ↦ ‖t - 0‖ ^ 3 := by simpa using hline
    have h0 := (hline'.hasFDerivAt (𝕜 := ℝ) (by norm_num)).hasDerivAt
    rw [sub_zero] at hd
    simpa using hd.unique (by simpa using h0)
  -- the second derivative
  have hf₂ : fderiv ℂ (fderiv ℂ f) 0 (ι v) (ι v) = (2 : ℂ) • q v :=
    hf.fderiv_fderiv_apply_self_of_isBigO (c := 0) (a := 0) (n := 3) (by norm_num)
      (by simpa using hline)
  rw [hf₀, hf₁, hf₂, zero_add, zero_add, ← Complex.coe_smul, smul_smul]
  norm_num
