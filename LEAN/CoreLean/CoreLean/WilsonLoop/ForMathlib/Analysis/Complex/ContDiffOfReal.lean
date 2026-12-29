module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic

/-!
# The inclusion `ℝ → ℂ` is smooth

`Complex.contDiff_ofReal`, tagged `fun_prop`, so that `fun_prop` proves the smoothness over `ℝ`
of trigonometric polynomials such as `p ↦ exp(i ⟨p, v⟩)`.
-/

@[expose] public section

open scoped ContDiff

/-- **The inclusion `ℝ → ℂ` is `C^n` over `ℝ`**, being a continuous `ℝ`-linear map. -/
@[fun_prop]
theorem Complex.contDiff_ofReal {n : WithTop ℕ∞} : ContDiff ℝ n ((↑) : ℝ → ℂ) :=
  ofRealCLM.contDiff
