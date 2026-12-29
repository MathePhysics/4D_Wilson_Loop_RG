module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Transport of a covariance by a linear isometry

The identity `e (Q F Q†) e⁻¹ = (e Q) F (e Q)†` transports a covariance without changing
the space of the intermediate operator `F`. It follows from the adjoint of a composite
and applies to the change of coordinates of the layer in Core `eq:unit-form`.

## Main statements

* `LinearIsometryEquiv.conj_comp_comp_adjoint` transports the two outer factors of a covariance.
-/

@[expose] public section

/-- Conjugating `Q F Q†` by an isometric equivalence amounts to postcomposing `Q`.
No symmetry of `F` is needed (cf. Core `def:landau-operators`(iv)). -/
theorem LinearIsometryEquiv.conj_comp_comp_adjoint {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
    [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
    (e : Y ≃ₗᵢ[𝕜] Z) (Q : X →ₗ[𝕜] Y) (F : Module.End 𝕜 X) :
    e.toLinearEquiv.conj (Q ∘ₗ F ∘ₗ Q.adjoint) =
      (e.toLinearMap ∘ₗ Q) ∘ₗ F ∘ₗ (e.toLinearMap ∘ₗ Q).adjoint := by
  rw [LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  rfl
