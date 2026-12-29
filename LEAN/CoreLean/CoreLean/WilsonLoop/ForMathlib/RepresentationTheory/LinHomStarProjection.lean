module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHom

/-!
# The projections onto the kernels of conjugate maps

For a unitary representation `ρ` of `G` on `E`, a representation `σ` on `F` and a linear map
`A : E → F`, the kernel of the conjugate `σ(g) A ρ(g)⁻¹` (`Representation.linHom`) is the image of
the kernel of `A` under `ρ(g)`, so that the orthogonal projections onto the two kernels are
conjugate by `ρ(g)` (`Representation.IsUnitary.starProjection_ker_linHom_apply`).  This is what
makes the projection `Π(x)` onto the kernel of a covariant family `x ↦ A(x)` covariant: if
`A(τ_g x) = σ(g) A(x) ρ(g)⁻¹`, then `Π(τ_g x) = ρ(g) Π(x) ρ(g)⁻¹`.

## Main statements

* `Representation.ker_linHom_apply`: `ker (σ(g) A ρ(g)⁻¹) = ρ(g) (ker A)`, over any commutative
  ring.
* `Representation.IsUnitary.starProjection_map_apply`: `Π_{ρ(g) K} ρ(g) = ρ(g) Π_K`, for unitary
  `ρ`.
* `Representation.IsUnitary.starProjection_ker_linHom_apply`: `Π_{ker σ(g) A ρ(g)⁻¹} ρ(g) =
  ρ(g) Π_{ker A}`, for unitary `ρ`.

## Implementation notes

A Mathlib candidate, next to `Representation.linHom` and `Submodule.starProjection_map_apply`.
-/

@[expose] public section

namespace Representation

section CommRing

variable {k G E F : Type*} [CommRing k] [Group G] [AddCommGroup E] [Module k E] [AddCommGroup F]
  [Module k F] {ρ : Representation k G E} {σ : Representation k G F}

/-- **The kernel of a conjugate map is the image of the kernel**:
`ker (σ(g) A ρ(g)⁻¹) = ρ(g) (ker A)`. -/
theorem ker_linHom_apply (g : G) (A : E →ₗ[k] F) :
    LinearMap.ker (ρ.linHom σ g A) = (LinearMap.ker A).map (ρ g) := by
  ext x
  have hσ : Function.Injective (σ g) := fun y y' h ↦ by
    simpa only [inv_self_apply] using congrArg (σ g⁻¹) h
  refine ⟨fun hx ↦ ⟨ρ g⁻¹ x, ?_, by simp⟩, ?_⟩
  · simp only [LinearMap.mem_ker, linHom_apply, LinearMap.comp_apply] at hx ⊢
    exact hσ (by simpa using hx)
  · rintro ⟨y, hy, rfl⟩
    simp_all [linHom_apply]

end CommRing

variable {𝕜 G E F : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] {ρ : Representation 𝕜 G E} {σ : Representation 𝕜 G F}

/-- **The projections onto a subspace and onto its image under a unitary representation are
conjugate**: `Π_{ρ(g) K} (ρ(g) x) = ρ(g) (Π_K x)` (`Submodule.starProjection_map_apply`). -/
theorem IsUnitary.starProjection_map_apply [FiniteDimensional 𝕜 E] (hρ : ρ.IsUnitary) (g : G)
    (K : Submodule 𝕜 E) (x : E) :
    (K.map (ρ g)).starProjection (ρ g x) = ρ g (K.starProjection x) := by
  have := Submodule.starProjection_map_apply (hρ.linearIsometryEquiv g) K (ρ g x)
  rw [← hρ.linearIsometryEquiv_apply g x, LinearIsometryEquiv.symm_apply_apply] at this
  exact this

/-- **The projections onto the kernels of conjugate maps are conjugate**:
`Π_{ker σ(g) A ρ(g)⁻¹} (ρ(g) x) = ρ(g) (Π_{ker A} x)`, for a unitary `ρ`
(`ker_linHom_apply`, `IsUnitary.starProjection_map_apply`). -/
theorem IsUnitary.starProjection_ker_linHom_apply [FiniteDimensional 𝕜 E] (hρ : ρ.IsUnitary)
    (g : G) (A : E →ₗ[𝕜] F) (x : E) :
    (LinearMap.ker (ρ.linHom σ g A)).starProjection (ρ g x) =
      ρ g ((LinearMap.ker A).starProjection x) := by
  rw [ker_linHom_apply]
  exact hρ.starProjection_map_apply g _ x

end Representation
