module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

@[expose] public section

/-!
# Left inverses of linear maps which preserve a finite-dimensional subspace

An injective linear map which maps a finite-dimensional subspace `p` into itself maps it onto
itself (Mathlib's `LinearMap.injOn_iff_surjOn`); so a left inverse of it, linear or not, maps `p`
into itself as well.  In particular the inverse (`Ring.inverse`) of an invertible continuous
linear map which preserves a finite-dimensional subspace preserves it.

## Main statements

* `LinearMap.mapsTo_of_leftInverse`: a left inverse of a linear map which preserves a
  finite-dimensional subspace preserves it.
* `ContinuousLinearMap.ringInverse_apply_apply`: `f⁻¹ (f x) = x` for a unit `f`.
* `ContinuousLinearMap.mapsTo_ringInverse`: the inverse of an invertible continuous linear map
  which preserves a finite-dimensional subspace, over a possibly smaller division ring, preserves
  it.
-/

open Function Set

/-- **A left inverse preserves a finite-dimensional invariant subspace**: if the linear map `f`
maps the finite-dimensional subspace `p` into itself and `g` is a left inverse of `f`, then `g`
maps `p` into itself: `f` is injective, hence onto `p` on `p` (`LinearMap.injOn_iff_surjOn`). -/
theorem LinearMap.mapsTo_of_leftInverse {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {p : Submodule K V} [FiniteDimensional K p] {f : V →ₗ[K] V} {g : V → V}
    (hgf : LeftInverse g f) (hf : MapsTo f p p) : MapsTo g p p :=
  (hgf.leftInvOn _).mapsTo ((LinearMap.injOn_iff_surjOn hf).1 hgf.injective.injOn)

/-- `f⁻¹ (f x) = x` for a unit `f` of the continuous linear maps of `M` (`Ring.inverse`). -/
theorem ContinuousLinearMap.ringInverse_apply_apply {R M : Type*} [Semiring R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] {f : M →L[R] M} (hf : IsUnit f) (x : M) :
    (Ring.inverse f : M →L[R] M) (f x) = x := by
  change (Ring.inverse f * f) x = x
  rw [Ring.inverse_mul_cancel f hf]
  rfl

/-- **The inverse of an invertible continuous linear map preserves a finite-dimensional invariant
subspace**: if `f : M →L[R] M` is a unit and maps the subspace `S`, finite-dimensional over a
division ring `K` whose scalars commute with `f`, into itself, then so does `Ring.inverse f`
(`LinearMap.mapsTo_of_leftInverse`).  For instance `R = ℂ`, `K = ℝ` and `S` a real Lie
algebra of matrices. -/
theorem ContinuousLinearMap.mapsTo_ringInverse {R K M : Type*} [Semiring R] [DivisionRing K]
    [TopologicalSpace M] [AddCommGroup M] [Module R M] [Module K M]
    [LinearMap.CompatibleSMul M M K R] {S : Submodule K M} [FiniteDimensional K S]
    {f : M →L[R] M} (hf : IsUnit f) (hS : MapsTo f S S) :
    MapsTo (Ring.inverse f : M →L[R] M) S S :=
  LinearMap.mapsTo_of_leftInverse (f := (f : M →ₗ[R] M).restrictScalars K)
    (ringInverse_apply_apply hf) hS
