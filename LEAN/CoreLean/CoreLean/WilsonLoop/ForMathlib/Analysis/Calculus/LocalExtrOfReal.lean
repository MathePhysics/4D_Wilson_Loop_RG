module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# The derivative of a complex curve with real values at a local minimum

Mathlib has `IsLocalMin.hasDerivAt_eq_zero` for functions with values in `ℝ` only.  Here the same is
shown for a function `f : ℝ → ℂ` which is real near the point, `f = g` with `g : ℝ → ℝ`.  (Neither a
search for `IsLocalMin` with `Complex` or `RCLike` in the statement nor one for `HasDerivAt` of
`fun t ↦ (g t : ℂ)` gives it, nor that such a derivative is real.)

## Main statements

* `HasDerivAt.eq_zero_of_isLocalMin_ofReal`.
-/

@[expose] public section

open Filter Topology

/-- A complex curve whose values near `a` are real, with a local minimum at `a`, has the derivative
`0` there. -/
theorem HasDerivAt.eq_zero_of_isLocalMin_ofReal {f : ℝ → ℂ} {g : ℝ → ℝ} {d : ℂ} {a : ℝ}
    (hf : HasDerivAt f d a) (hfg : f =ᶠ[𝓝 a] fun t ↦ (g t : ℂ)) (hg : IsLocalMin g a) : d = 0 := by
  have hf := hf.congr_of_eventuallyEq hfg.symm
  refine Complex.ext (hg.hasDerivAt_eq_zero ?_) (HasDerivAt.unique ?_ (hasDerivAt_const a (0 : ℝ)))
  · simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt a hf
  · simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hf
