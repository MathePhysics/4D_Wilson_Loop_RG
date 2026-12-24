module

public import Mathlib.Topology.Algebra.Module.Determinant

@[expose] public section

/-!
# The determinant of a block diagonal map

The determinant of the coordinatewise map `piMap f : (ι → M) → ι → M` of a finite family of maps
`f i` of a finite free module `M` is the product of the determinants of the maps `f i`.  This is
Mathlib's `LinearMap.det_pi` (and `ContinuousLinearMap.det_pi`), which is stated for the unfolded
form `pi fun i ↦ f i ∘ proj i`, in the form of the bundled `Pi.map`.  A Mathlib candidate, next to
`LinearMap.det_pi`.

## Main statements

* `LinearMap.det_piMap`, `ContinuousLinearMap.det_piMap`: `det (piMap f) = ∏ i, det (f i)`.
-/

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- **The determinant of a block diagonal map** is the product of the determinants of its
blocks. -/
@[simp]
theorem LinearMap.det_piMap (f : ι → M →ₗ[R] M) :
    (LinearMap.piMap f).det = ∏ i, (f i).det :=
  LinearMap.det_pi f

/-- **The determinant of a block diagonal map** is the product of the determinants of its
blocks. -/
theorem ContinuousLinearMap.det_piMap [TopologicalSpace M] (f : ι → M →L[R] M) :
    (ContinuousLinearMap.piMap f).det = ∏ i, (f i).det :=
  ContinuousLinearMap.det_pi f
