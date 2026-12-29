module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The operators of a representation as continuous linear equivalences

On a finite-dimensional space over a complete nontrivially normed field, the operator `ρ g` of a
representation is a continuous linear equivalence, with inverse `ρ g⁻¹`
(`Representation.toContinuousLinearEquiv`).  It is the form in which `ρ g` enters the analytic
statements: averages over the group, and the covariance of the derivatives of covariant maps.

## Main definitions

* `Representation.toContinuousLinearEquiv ρ g`: `ρ g` as `V ≃L[𝕜] V`.
-/

@[expose] public section

namespace Representation

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Group G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The operator `ρ g` of a representation on a finite-dimensional space, as a continuous linear
equivalence**, with inverse `ρ g⁻¹`. -/
noncomputable def toContinuousLinearEquiv (ρ : Representation 𝕜 G V) (g : G) : V ≃L[𝕜] V :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv 𝕜 V (ρ.asGroupHom g)).toContinuousLinearEquiv

@[simp]
theorem toContinuousLinearEquiv_apply (ρ : Representation 𝕜 G V) (g : G) (v : V) :
    ρ.toContinuousLinearEquiv g v = ρ g v :=
  rfl

@[simp]
theorem toContinuousLinearEquiv_symm_apply (ρ : Representation 𝕜 G V) (g : G) (v : V) :
    (ρ.toContinuousLinearEquiv g).symm v = ρ g⁻¹ v :=
  rfl

end Representation
