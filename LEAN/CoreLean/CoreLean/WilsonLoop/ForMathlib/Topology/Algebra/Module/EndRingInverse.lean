module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Instances.Matrix

/-!
# The inverse of the endomorphisms of a finite-dimensional space is continuous

For a finite-dimensional vector space `M` over a topological field `K` whose inversion is
continuous away from `0` (for instance `ℝ` or `ℂ`), with the module topology on `Module.End K M`,
`Ring.inverse` is continuous at every invertible endomorphism.  Through the matrices in a basis
(`LinearMap.toMatrixAlgEquiv`), a continuous algebra isomorphism which commutes with
`Ring.inverse` (`map_ringInverse`), this is the continuity of the inverse of the matrices with an
invertible determinant (`continuousAt_matrix_inv`).

Mathlib has the continuity of `Ring.inverse` in a complete normed ring
(`NormedRing.inverse_continuousAt`), which needs a norm on `Module.End K M`, and that of the
inverse of the matrices; the endomorphisms of a space without a chosen norm, such as the symbols
of the operators of a lattice on the functions on a cell, carry only their module topology.

## Main statements

* `Module.End.continuousAt_ringInverse`: `Ring.inverse` is continuous at the units.
* `ContinuousOn.moduleEnd_ringInverse`: so `x ↦ f(x)⁻¹` is continuous on a set where `f` is
  continuous and invertible (`ContinuousOn.ringInverse`, for any monoid with zero).
* `ContinuousLinearMap.coe_ringInverse`, `LinearMap.toContinuousLinearMap_ringInverse`: in finite
  dimension the inverse of a continuous endomorphism is its inverse as an endomorphism.

## Implementation notes

A Mathlib candidate, for `Mathlib/Topology/Instances/Matrix.lean`, next to
`continuousAt_matrix_inv`, or for `Mathlib/Topology/Algebra/Module/FiniteDimension.lean`.
-/

@[expose] public section

namespace Module.End

variable {K M : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [TopologicalSpace (Module.End K M)] [IsModuleTopology K (Module.End K M)]

/-- **The inverse of the endomorphisms of a finite-dimensional space is continuous** at the
invertible ones, in the module topology: through the matrices in a basis, it is the inverse of
the matrices (`continuousAt_matrix_inv`). -/
theorem continuousAt_ringInverse {f : Module.End K M} (hf : IsUnit f) :
    ContinuousAt Ring.inverse f := by
  have := IsModuleTopology.toContinuousAdd K (Module.End K M)
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K M)
  have : IsModuleTopology K (Matrix (Fin (Module.finrank K M)) (Fin (Module.finrank K M)) K) :=
    inferInstanceAs (IsModuleTopology K (Fin _ → Fin _ → K))
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hinv : (Ring.inverse : Module.End K M → Module.End K M) = e.symm ∘ Ring.inverse ∘ e :=
    funext fun g ↦ by simp [map_ringInverse]
  have hdet : (e f).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (hf.map e)).ne_zero
  have hdet' : ContinuousAt Ring.inverse (e f).det := by
    rw [show (Ring.inverse : K → K) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  rw [hinv]
  refine he'.continuousAt.comp (ContinuousAt.comp ?_ he.continuousAt)
  simpa only [← funext Matrix.nonsing_inv_eq_ringInverse] using
    continuousAt_matrix_inv (e f) hdet'

end Module.End

/-- **The inverse of a continuous family is continuous** on a set where the family is continuous
and takes values at which `Ring.inverse` is continuous. -/
theorem ContinuousOn.ringInverse {R X : Type*} [MonoidWithZero R] [TopologicalSpace R]
    [TopologicalSpace X] {f : X → R} {s : Set X} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ContinuousAt Ring.inverse (f x)) :
    ContinuousOn (fun x ↦ Ring.inverse (f x)) s := fun x hx ↦
  (h x hx).comp_continuousWithinAt (hf x hx)

/-- **The inverse of a continuous family of invertible endomorphisms is continuous** on a set
where the family is continuous and invertible, in the module topology of the endomorphisms of a
finite-dimensional space (`Module.End.continuousAt_ringInverse`). -/
theorem ContinuousOn.moduleEnd_ringInverse {K M X : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [TopologicalSpace (Module.End K M)]
    [IsModuleTopology K (Module.End K M)] [TopologicalSpace X] {f : X → Module.End K M}
    {s : Set X} (hf : ContinuousOn f s) (hu : ∀ x ∈ s, IsUnit (f x)) :
    ContinuousOn (fun x ↦ Ring.inverse (f x)) s :=
  hf.ringInverse fun x hx ↦ Module.End.continuousAt_ringInverse (hu x hx)

/-- **The inverse of a continuous endomorphism of a finite-dimensional space is its inverse as an
endomorphism**: `Module.End.toContinuousLinearMap` is an algebra isomorphism, which commutes with
`Ring.inverse` (`map_ringInverse`). -/
@[simp, norm_cast]
theorem ContinuousLinearMap.coe_ringInverse {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (a : V →L[𝕜] V) : ((Ring.inverse a : V →L[𝕜] V) : V →ₗ[𝕜] V) = Ring.inverse (a : V →ₗ[𝕜] V) :=
  map_ringInverse (Module.End.toContinuousLinearMap V).symm a

/-- **The inverse of an endomorphism of a finite-dimensional space, as a continuous endomorphism**,
is the inverse of the continuous endomorphism (`map_ringInverse` for
`Module.End.toContinuousLinearMap`). -/
theorem LinearMap.toContinuousLinearMap_ringInverse {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (f : Module.End 𝕜 V) :
    LinearMap.toContinuousLinearMap (Ring.inverse f) =
      Ring.inverse (LinearMap.toContinuousLinearMap f) :=
  map_ringInverse (Module.End.toContinuousLinearMap V) f
