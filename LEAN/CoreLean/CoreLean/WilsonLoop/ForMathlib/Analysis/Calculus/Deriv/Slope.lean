import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

/-!
# Derivatives of curves in a closed subspace

The derivative of a curve which takes its values in a closed submodule near a point lies in the
submodule: it is the limit of the slopes, which lie in the submodule.  Mathlib's
`range_deriv_subset_closure_span_image` is the global form of this remark.  Along a real ray of a
complex space, the same holds for the complex derivative in the direction of the ray, with a
submodule over the reals: this is how the reality of a holomorphic map on real arguments passes to
its derivative.

## Main statements

* `HasDerivAt.mem_of_eventually_mem`: the derivative at `x` of a curve with values in a closed
  submodule near `x` lies in the submodule.
* `fderiv_apply_mem_of_eventually_ofReal_smul_mem`: if `f (x + t v)` lies in a closed real
  submodule for all small real `t`, so does `Df(x) v`.
-/

open Filter Topology

section Slope

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative of a curve in a closed submodule**: if `f` takes its values in a closed
submodule `S` near `x`, its derivative at `x` lies in `S`, as the limit of the slopes
`(y - x)⁻¹ • (f y - f x) ∈ S`. -/
theorem HasDerivAt.mem_of_eventually_mem {f : 𝕜 → F} {f' : F} {x : 𝕜} (hf : HasDerivAt f f' x)
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) (h : ∀ᶠ y in 𝓝 x, f y ∈ S) : f' ∈ S := by
  refine hS.mem_of_tendsto hf.tendsto_slope ?_
  filter_upwards [nhdsWithin_le_nhds h] with y hy
  rw [slope_def_module]
  exact S.smul_mem _ (S.sub_mem hy h.self_of_nhds)

end Slope

section RealRay

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The complex derivative along a real ray in a closed real submodule**: if `f (x + t v)` lies
in a closed real submodule `S` for all small real `t`, then `Df(x) v ∈ S`.  Where `f` is
differentiable at `x`, `Df(x) v` is the derivative at `0` of the real curve `t ↦ f (x + t v)`
(`HasDerivAt.mem_of_eventually_mem`); elsewhere it is `0`. -/
theorem fderiv_apply_mem_of_eventually_ofReal_smul_mem {f : E → F} {S : Submodule ℝ F}
    (hS : IsClosed (S : Set F)) {x : E} (v : E)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f (x + (t : ℂ) • v) ∈ S) : fderiv ℂ f x v ∈ S := by
  by_cases hd : DifferentiableAt ℂ f x
  · have hℓ : HasDerivAt (fun t : ℝ ↦ x + (t : ℂ) • v) v 0 := by
      have := ((Complex.ofRealCLM.smulRight v).hasDerivAt (x := (0 : ℝ))).const_add x
      rwa [ContinuousLinearMap.smulRight_apply, Complex.ofRealCLM_apply, Complex.ofReal_one,
        one_smul] at this
    have hd' : HasFDerivAt f ((fderiv ℂ f x).restrictScalars ℝ)
        ((fun t : ℝ ↦ x + (t : ℂ) • v) 0) := by
      simpa using hd.hasFDerivAt.restrictScalars ℝ
    exact (hd'.comp_hasDerivAt (0 : ℝ) hℓ).mem_of_eventually_mem hS h
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact S.zero_mem

end RealRay
