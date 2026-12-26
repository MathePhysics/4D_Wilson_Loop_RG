module

public import CoreLean.WilsonLoop.Core.ParameterCoefficient

/-!
# The coefficients of the expansion in parameters in an outer holomorphic variable

The Core's coefficient `f_σ` of `lem:parameter-expansion` (`ParamExp.coeff`) of a function
`f(x; ·)` which depends on a further variable `x` is holomorphic in `x` wherever `f(x; s)` is, at
every point `s` of the box of `σ`: on the box, `f_σ` is the alternating sum of `f` over the corners
(`ParamExp.coeff_eq_boxDiff`).  The activities of the fluctuation integral are holomorphic in the
parameters `λ` for this reason (Core, `lem:activity-sum`).

## Main statements

* `ParamExp.differentiableOn_coeff`: the coefficient is holomorphic in an outer variable, the
  holomorphic counterpart of `ParamExp.continuous_coeff`; `ParamExp.analyticOnNhd_coeff`: it is
  analytic in an outer variable on an open set on which the function is.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`, `lem:activity-sum`.
-/

@[expose] public section

namespace CoreLean.ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- **The coefficient is holomorphic in an outer variable** (Core, `lem:parameter-expansion`; the
holomorphy in `λ` of `lem:activity-sum`): the coefficient `f_σ` of `f(x; ·)` is holomorphic in
`x ∈ U` when `f(x; p)` is holomorphic in `x` at every point `p` of the box and `f(x; ·)` is
analytic on the box. -/
theorem differentiableOn_coeff {U : Set X} {σ : Finset ι} {F : X → (ι → ℂ) → E} {s : ι → ℂ}
    (hF : ∀ x ∈ U, AnalyticOnNhd ℂ (F x) (unitBox σ s))
    (hd : ∀ p ∈ unitBox σ s, DifferentiableOn ℂ (fun x ↦ F x p) U) :
    DifferentiableOn ℂ (fun x ↦ coeff σ (F x) s) U := by
  refine DifferentiableOn.congr (f := fun x ↦ boxDiff σ (F x) s) ?_
    fun x hx ↦ coeff_eq_boxDiff (hF x hx)
  simp_rw [boxDiff_eq_sum_smul ℂ]
  exact DifferentiableOn.fun_sum fun τ hτ ↦
    (hd _ (piecewise_mem_unitBox (Finset.mem_powerset.1 hτ) s)).const_smul _

/-- **The coefficient is analytic in an outer variable** on an open set `U` on which `f(x; p)` is
analytic in `x` at every point `p` of the box, `f(x; ·)` being analytic on the box: on the box the
coefficient is the alternating sum of `f` over the corners (`ParamExp.coeff_eq_boxDiff`).

Upstream's `CoreLean.ParamExp.term_holo` (`ParamTermHolo.lean`) proves the same for its iterated
integral `term`, by holomorphy under the integral sign, from joint analyticity on a stable open set;
the corner formula here asks only for separate analyticity, and gives it on any open `U`. -/
theorem analyticOnNhd_coeff {U : Set X} (hU : IsOpen U) {σ : Finset ι}
    {F : X → (ι → ℂ) → E} {s : ι → ℂ} (hF : ∀ x ∈ U, AnalyticOnNhd ℂ (F x) (unitBox σ s))
    (hd : ∀ p ∈ unitBox σ s, AnalyticOnNhd ℂ (fun x ↦ F x p) U) :
    AnalyticOnNhd ℂ (fun x ↦ coeff σ (F x) s) U := by
  refine AnalyticOnNhd.congr (f := fun x ↦ boxDiff σ (F x) s) hU ?_
    fun x hx ↦ (coeff_eq_boxDiff (hF x hx)).symm
  simp_rw [boxDiff_eq_sum_smul ℂ]
  exact Finset.analyticOnNhd_fun_sum _ fun τ hτ ↦
    (hd _ (piecewise_mem_unitBox (Finset.mem_powerset.1 hτ) s)).const_smul

end CoreLean.ParamExp
