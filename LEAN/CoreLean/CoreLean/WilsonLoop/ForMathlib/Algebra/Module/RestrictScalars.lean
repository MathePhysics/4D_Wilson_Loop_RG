module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# The restriction of scalars of a difference of linear maps

`LinearMap.restrictScalars_sub`, next to Mathlib's `LinearMap.restrictScalars_add` and
`LinearMap.restrictScalars_neg`.
-/

@[expose] public section

/-- The restriction of scalars commutes with differences. -/
@[simp]
theorem LinearMap.restrictScalars_sub {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommGroup N] [Module R M] [Module R N] [Module S M] [Module S N]
    [LinearMap.CompatibleSMul M N R S] (f g : M →ₗ[S] N) :
    (f - g).restrictScalars R = f.restrictScalars R - g.restrictScalars R :=
  rfl
