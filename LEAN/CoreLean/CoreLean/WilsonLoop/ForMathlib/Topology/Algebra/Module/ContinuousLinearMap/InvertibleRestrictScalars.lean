module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.EndRingInverse
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invertible continuous linear maps: restriction of scalars and finite dimension

The restriction of scalars of an invertible continuous linear map is invertible, with the
restriction of the inverse as inverse, and an endomorphism of a finite-dimensional space is
invertible as a continuous linear map if and only if it is a unit, with the same inverse.  So a
unit of the algebra of the complex endomorphisms gives an invertible continuous real linear map, to
which the calculus over `ℝ` applies.

## Main statements

* `ContinuousLinearMap.IsInvertible.restrictScalars`,
  `ContinuousLinearMap.IsInvertible.inverse_restrictScalars`: the restriction of scalars.
* `LinearMap.isInvertible_toContinuousLinearMap_iff`,
  `LinearMap.toContinuousLinearMap_ringInverse_eq_inverse`: the endomorphisms of a
  finite-dimensional space.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {S M N : Type*} (R : Type*) [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N]
  [TopologicalSpace M] [TopologicalSpace N] [Module R M] [Module R N] [Module S M] [Module S N]
  [LinearMap.CompatibleSMul M N R S] [LinearMap.CompatibleSMul N M R S] {f : M →L[S] N}

/-- The restriction of scalars of an invertible continuous linear map is invertible. -/
theorem IsInvertible.restrictScalars (hf : f.IsInvertible) :
    (f.restrictScalars R).IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  exact .of_inverse (g := (e.symm : N →L[S] M).restrictScalars R) (by ext; simp) (by ext; simp)

/-- The inverse of the restriction of scalars of an invertible continuous linear map is the
restriction of its inverse. -/
theorem IsInvertible.inverse_restrictScalars (hf : f.IsInvertible) :
    (f.restrictScalars R).inverse = f.inverse.restrictScalars R := by
  obtain ⟨e, rfl⟩ := hf
  rw [inverse_equiv]
  exact inverse_eq (by ext; simp) (by ext; simp)

end ContinuousLinearMap

section FiniteDimensional

namespace LinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- An endomorphism of a finite-dimensional space is invertible as a continuous linear map if and
only if it is a unit (`ContinuousLinearMap.isInvertible_iff_isUnit`). -/
theorem isInvertible_toContinuousLinearMap_iff {f : Module.End 𝕜 V} :
    (toContinuousLinearMap f).IsInvertible ↔ IsUnit f :=
  ContinuousLinearMap.isInvertible_iff_isUnit.trans
    (isUnit_map_iff (Module.End.toContinuousLinearMap V) f)

alias ⟨_, isInvertible_toContinuousLinearMap⟩ := isInvertible_toContinuousLinearMap_iff

/-- The inverse of an endomorphism of a finite-dimensional space, `0` if there is none, does not
depend on the form in which the endomorphism is given. -/
theorem toContinuousLinearMap_ringInverse_eq_inverse (f : Module.End 𝕜 V) :
    toContinuousLinearMap (Ring.inverse f) = (toContinuousLinearMap f).inverse := by
  rw [toContinuousLinearMap_ringInverse, ContinuousLinearMap.ringInverse_eq_inverse]

end LinearMap

end FiniteDimensional
