import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Left inverses of linear maps which preserve a finite-dimensional subspace

An injective linear map which maps a finite-dimensional subspace `p` into itself maps it onto
itself (Mathlib's `LinearMap.injOn_iff_surjOn`); so a left inverse of it, linear or not, maps `p`
into itself as well.

## Main statements

* `LinearMap.mapsTo_of_leftInverse`: a left inverse of a linear map which preserves a
  finite-dimensional subspace preserves it.
-/

open Function Set

/-- **A left inverse preserves a finite-dimensional invariant subspace**: if the linear map `f`
maps the finite-dimensional subspace `p` into itself and `g` is a left inverse of `f`, then `g`
maps `p` into itself: `f` is injective, hence onto `p` on `p` (`LinearMap.injOn_iff_surjOn`). -/
theorem LinearMap.mapsTo_of_leftInverse {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {p : Submodule K V} [FiniteDimensional K p] {f : V →ₗ[K] V} {g : V → V}
    (hgf : LeftInverse g f) (hf : MapsTo f p p) : MapsTo g p p :=
  (hgf.leftInvOn _).mapsTo ((LinearMap.injOn_iff_surjOn hf).1 hgf.injective.injOn)
