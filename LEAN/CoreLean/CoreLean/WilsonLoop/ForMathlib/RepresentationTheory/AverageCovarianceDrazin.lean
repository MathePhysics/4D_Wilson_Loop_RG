module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.DrazinBlockFormInverse
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageCovariance

/-!
# Drazin inverses of intertwining maps, and their Bloch blocks

The Drazin inverse of an intertwining endomorphism is intertwining
(`Representation.IsIntertwiningMap.drazinInverse`), and for an operator `f` which commutes with the
translations `T_p = ker ψ₀` of a torus, **the block of `fᴰ` on each real Bloch block is the Drazin
inverse of the block of `f`** (`Representation.IsKerIntertwining.blochBlockMap_drazinInverse`),
with no invertibility anywhere: the Drazin inverse is natural for the inclusion of an invariant
subspace (`Module.End.drazinInverse_comp_of_comp_eq`).  Contrast
`Representation.IsKerIntertwining.blochBlockMap_ringInverse`, where `f` has to be invertible on the
whole space.

So the blocks of the covariance of the average and of its inverse taken with Drazin inverses
(`LinearMap.drazinAverageCovariance`, `LinearMap.drazinBlockFormInverse`) are those of the blocks of
`T` and `Q`, on every block: this is how the Supplement's inverses "taken fibrewise"
(`S-sec:symbols`) are read off operators of the whole torus, on the cosets where they exist.

## Main statements

* `Representation.IsIntertwiningMap.drazinInverse`,
  `Representation.IsIntertwiningMap.drazinAverageCovariance`,
  `Representation.IsIntertwiningMap.drazinBlockFormInverse`,
  `Representation.IsKerIntertwining.drazinInverse`,
  `Representation.IsKerIntertwining.drazinAverageCovariance`,
  `Representation.IsKerIntertwining.drazinBlockFormInverse`: the operators intertwine.
* `Representation.IsKerIntertwining.blochBlockMap_drazinInverse`,
  `Representation.IsKerIntertwining.blochBlockMap_drazinAverageCovariance`,
  `Representation.IsKerIntertwining.blochBlockMap_drazinBlockFormInverse`: their blocks.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols", "Cosets").
-/

@[expose] public section

open LinearMap

namespace Representation

/-- **The Drazin inverse of an intertwining endomorphism is intertwining**: an endomorphism
commuting with `f` commutes with `fᴰ` (`Commute.drazinInverse_right`). -/
theorem IsIntertwiningMap.drazinInverse {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [IsArtinian k V] [IsNoetherian k V] {ρ : Representation k G V}
    {f : Module.End k V} (hf : ρ.IsIntertwiningMap ρ f) : ρ.IsIntertwiningMap ρ f.drazinInverse :=
  isIntertwiningMap_iff_commute.2 fun g ↦
    ((isIntertwiningMap_iff_commute.1 hf g).symm.drazinInverse_right).symm

section Unitary

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W} {T : V →ₗ[𝕜] V} {Q : V →ₗ[𝕜] W}

/-- **The covariance of the average with the Drazin inverse `Q Tᴰ Q^*` of intertwining maps is
intertwining**, for unitary representations: the Drazin inverse and the adjoint are
(`IsIntertwiningMap.drazinInverse`, `IsIntertwiningMap.adjoint`). -/
theorem IsIntertwiningMap.drazinAverageCovariance (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap σ (T.drazinAverageCovariance Q) :=
  hQ.comp (hT.drazinInverse.comp (hQ.adjoint hρ hσ))

/-- **`(Q Tᴰ Q^*)ᴰ` of intertwining maps is intertwining**, for unitary representations. -/
theorem IsIntertwiningMap.drazinBlockFormInverse (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap σ (T.drazinBlockFormInverse Q) :=
  (hT.drazinAverageCovariance hQ hρ hσ).drazinInverse

end Unitary

section Bloch

variable {H V W : Type*} [AddCommGroup H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ψ₀ : AddChar H ℂ} {T : V →ₗ[ℝ] V} {Q : V →ₗ[ℝ] W}

/-- The Drazin inverse of an operator which commutes with `T_p` commutes with `T_p`. -/
theorem IsKerIntertwining.drazinInverse {f : Module.End ℝ V} (hf : ρ.IsKerIntertwining ρ ψ₀ f) :
    ρ.IsKerIntertwining ρ ψ₀ f.drazinInverse :=
  IsIntertwiningMap.drazinInverse hf

/-- **The covariance of the average with the Drazin inverse of maps which commute with `T_p`
commutes with `T_p`**, for orthogonal representations. -/
theorem IsKerIntertwining.drazinAverageCovariance (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsKerIntertwining σ ψ₀ (T.drazinAverageCovariance Q) :=
  IsIntertwiningMap.drazinAverageCovariance hT hQ (hρ.comp _) (hσ.comp _)

/-- **`(Q Tᴰ Qᵀ)ᴰ` commutes with `T_p`** for maps which do, between orthogonal representations. -/
theorem IsKerIntertwining.drazinBlockFormInverse (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsKerIntertwining σ ψ₀ (T.drazinBlockFormInverse Q) :=
  IsIntertwiningMap.drazinBlockFormInverse hT hQ (hρ.comp _) (hσ.comp _)

variable [Fintype H]

/-- **The block of the Drazin inverse is the Drazin inverse of the block**, `(fᴰ)_𝒪 = (f_𝒪)ᴰ`, for
every operator `f` which commutes with `T_p`: the block of `f` is its restriction
(`IsKerIntertwining.blochBlockMap_eq_restrict`), and the Drazin inverse of a restriction to an
invariant subspace is the restriction of the Drazin inverse
(`Module.End.drazinInverse_comp_of_comp_eq`). -/
theorem IsKerIntertwining.blochBlockMap_drazinInverse {f : Module.End ℝ V}
    (hf : ρ.IsKerIntertwining ρ ψ₀ f) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ f.drazinInverse j =
      Module.End.drazinInverse (blochBlockMap ρ ρ ψ₀ f j) := by
  have hι : f ∘ₗ (ρ.blochBlock ψ₀ j).subtype =
      (ρ.blochBlock ψ₀ j).subtype ∘ₗ blochBlockMap ρ ρ ψ₀ f j :=
    LinearMap.ext fun v ↦ (hf.coe_blochBlockMap_apply v).symm
  ext v
  rw [hf.drazinInverse.coe_blochBlockMap_apply]
  exact Module.End.drazinInverse_apply_of_comp_eq hι v

/-- **The block of `Q Tᴰ Qᵀ` is that of the blocks**, `(Q Tᴰ Qᵀ)_𝒪 = Q_𝒪 T_𝒪ᴰ Q_𝒪ᵀ`, for maps
which commute with `T_p` between orthogonal representations, with no invertibility. -/
theorem IsKerIntertwining.blochBlockMap_drazinAverageCovariance (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap σ σ ψ₀ (T.drazinAverageCovariance Q) j =
      (blochBlockMap ρ ρ ψ₀ T j).drazinAverageCovariance (blochBlockMap ρ σ ψ₀ Q j) := by
  have hQa := hQ.adjoint hρ hσ
  rw [LinearMap.drazinAverageCovariance,
    IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp hT.drazinInverse hQa),
    hQa.blochBlockMap_comp, hT.blochBlockMap_drazinInverse, ← adjoint_blochBlockMap,
    LinearMap.drazinAverageCovariance]

/-- **The block of `(Q Tᴰ Qᵀ)ᴰ` is that of the blocks**, `((Q Tᴰ Qᵀ)ᴰ)_𝒪 = (Q_𝒪 T_𝒪ᴰ Q_𝒪ᵀ)ᴰ`, for
maps which commute with `T_p` between orthogonal representations, with no invertibility: on a block
where `T_𝒪` and `Q_𝒪 T_𝒪⁻¹ Q_𝒪ᵀ` are invertible it is `(Q_𝒪 T_𝒪⁻¹ Q_𝒪ᵀ)⁻¹`
(`LinearMap.drazinBlockFormInverse_of_isUnit`), whatever happens on the other blocks. -/
theorem IsKerIntertwining.blochBlockMap_drazinBlockFormInverse (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap σ σ ψ₀ (T.drazinBlockFormInverse Q) j =
      (blochBlockMap ρ ρ ψ₀ T j).drazinBlockFormInverse (blochBlockMap ρ σ ψ₀ Q j) := by
  rw [LinearMap.drazinBlockFormInverse,
    (hT.drazinAverageCovariance hQ hρ hσ).blochBlockMap_drazinInverse,
    hT.blochBlockMap_drazinAverageCovariance hQ hρ hσ, LinearMap.drazinBlockFormInverse]

end Bloch

end Representation
