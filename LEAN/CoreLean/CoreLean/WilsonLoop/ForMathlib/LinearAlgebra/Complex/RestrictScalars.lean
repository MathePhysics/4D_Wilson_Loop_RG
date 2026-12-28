module

public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The restriction to `ℝ` of a real multiple of a complex linear map

## Main statements

* `LinearMap.restrictScalars_ofReal_smul`:
  `((r : ℂ) • T).restrictScalars ℝ = r • T.restrictScalars ℝ`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Algebra/Module/LinearMap/Defs.lean`, next to
`LinearMap.restrictScalars_smul`.
-/

@[expose] public section

/-- **The restriction to `ℝ` of a real multiple** is the real multiple of the restriction. -/
theorem LinearMap.restrictScalars_ofReal_smul {M M' : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup M'] [Module ℂ M'] (r : ℝ) (T : M →ₗ[ℂ] M') :
    ((r : ℂ) • T).restrictScalars ℝ = r • T.restrictScalars ℝ :=
  LinearMap.ext fun x ↦ Complex.coe_smul r (T x)
