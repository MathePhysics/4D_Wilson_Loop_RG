module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope

/-!
# The second complex derivative of a function with values in a real subspace on a real plane

If `f(x + t u + s v)` lies in a closed real subspace `S` for all small real `t`, `s`, then the mixed
second derivative `D²f(x)(u, v)` lies in `S`.  The case `u = v` is
`fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem`; no symmetry of `D²f(x)` is needed.

## Main statements

* `fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_add_mem`.
-/

@[expose] public section

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The mixed second complex derivative of a function with values in a closed real submodule on a
real plane lies in it**: if `f(x + tu + sv) ∈ S` for all small real `t`, `s`, then
`D²f(x)(u, v) ∈ S`. -/
theorem fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_add_mem {f : E → F} {S : Submodule ℝ F}
    (hS : IsClosed (S : Set F)) {x u v : E}
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 0, f (x + (p.1 : ℂ) • u + (p.2 : ℂ) • v) ∈ S) :
    fderiv ℂ (fderiv ℂ f) x u v ∈ S := by
  by_cases hd : DifferentiableAt ℂ (fderiv ℂ f) x
  · have hray : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℂ f (x + (t : ℂ) • u) v ∈ S := by
      filter_upwards [(show ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), _ from h).curry_nhds] with t ht
      exact fderiv_apply_mem_of_eventually_ofReal_smul_mem hS v ht
    have hk := fderiv_apply_mem_of_eventually_ofReal_smul_mem (f := fun w ↦ fderiv ℂ f w v) hS u
      hray
    rwa [fderiv_clm_apply hd (differentiableAt_const v), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at hk
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact S.zero_mem
