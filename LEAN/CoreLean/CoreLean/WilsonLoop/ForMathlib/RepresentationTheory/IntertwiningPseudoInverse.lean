module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# The pseudo-inverse of an intertwining map

The Moore–Penrose pseudo-inverse of a map which intertwines two unitary representations
intertwines them in the other direction, as the transpose does
(`Representation.IsIntertwiningMap.adjoint`).

## Main statements

* `Representation.IsIntertwiningMap.pinv`.
-/

@[expose] public section

namespace Representation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W} {T : V →ₗ[𝕜] W}

/-- **The pseudo-inverse of a map intertwining unitary representations is intertwining**: it is
`(T^* T)ᴰ T^*` (`LinearMap.pinv_eq_drazinInverse_comp_adjoint`), and the Drazin inverse of `T^* T`
commutes with everything which commutes with `T^* T`. -/
theorem IsIntertwiningMap.pinv (hT : ρ.IsIntertwiningMap σ T) (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) : σ.IsIntertwiningMap ρ T.pinv := by
  have hTa := hT.adjoint hρ hσ
  rw [LinearMap.pinv_eq_drazinInverse_comp_adjoint]
  refine (isIntertwiningMap_iff _ _ _).2 fun g w ↦ ?_
  have h : Commute (ρ g) (LinearMap.adjoint T ∘ₗ T) := LinearMap.ext fun v ↦ by
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, hT.isIntertwining,
      hTa.isIntertwining]
  rw [LinearMap.comp_apply, hTa.isIntertwining]
  exact (LinearMap.congr_fun h.drazinInverse_right.eq _).symm

end Representation
