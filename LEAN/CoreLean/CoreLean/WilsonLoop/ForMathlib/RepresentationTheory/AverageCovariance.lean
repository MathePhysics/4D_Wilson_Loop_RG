module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockConj

/-!
# The covariance of an average of intertwining maps, and its Bloch blocks

Let `ρ`, `σ` be unitary representations on finite-dimensional inner product spaces.  If an operator
`T` and a map `Q` intertwine them, so do the covariance of the average `Q T⁻¹ Q^*`
(`LinearMap.averageCovariance`), its inverse (`LinearMap.blockFormInverse`) and the average of the
squared inverse `Q T⁻² Q^*` (`LinearMap.averageInverseSq`).  For orthogonal representations of a
finite abelian group `H`, the translations of a torus, the same holds for the maps which commute
with the translations `T_p = ker ψ₀` only, and where the inverses exist the blocks of the operators
on the real Bloch blocks are the operators of the blocks of `T` and `Q`.

## Main statements

* `Representation.IsIntertwiningMap.averageCovariance`,
  `Representation.IsIntertwiningMap.averageInverseSq`,
  `Representation.IsIntertwiningMap.blockFormInverse`;
  `Representation.IsKerIntertwining.averageCovariance`,
  `Representation.IsKerIntertwining.averageInverseSq`,
  `Representation.IsKerIntertwining.blockFormInverse`.
* `Representation.IsKerIntertwining.blochBlockMap_averageCovariance`,
  `Representation.IsKerIntertwining.blochBlockMap_averageInverseSq`,
  `Representation.IsKerIntertwining.blochBlockMap_blockFormInverse`: the blocks.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`.
* Core (`BALABAN_CORE.tex`) `eq:unit-form`, `def:operators`(iii).
-/

@[expose] public section

namespace Representation

section Unitary

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W} {T : V →ₗ[𝕜] V} {Q : V →ₗ[𝕜] W}

/-- **The covariance of the average `Q T⁻¹ Q^*` of intertwining maps is intertwining**, for unitary
representations: the inverse and the adjoint are (`IsIntertwiningMap.ringInverse`,
`IsIntertwiningMap.adjoint`). -/
theorem IsIntertwiningMap.averageCovariance (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap σ (T.averageCovariance Q) :=
  hQ.comp (hT.ringInverse.comp (hQ.adjoint hρ hσ))

/-- **The average of the squared inverse `Q T⁻² Q^*` of intertwining maps is intertwining**, for
unitary representations. -/
theorem IsIntertwiningMap.averageInverseSq (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap σ (T.averageInverseSq Q) :=
  T.averageInverseSq_eq_averageCovariance Q ▸ (hT.comp hT).averageCovariance hQ hρ hσ

/-- **The inverse of the covariance of the average `(Q T⁻¹ Q^*)⁻¹` of intertwining maps is
intertwining**, for unitary representations. -/
theorem IsIntertwiningMap.blockFormInverse (hT : ρ.IsIntertwiningMap ρ T)
    (hQ : ρ.IsIntertwiningMap σ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsIntertwiningMap σ (T.blockFormInverse Q) :=
  (hT.averageCovariance hQ hρ hσ).ringInverse

end Unitary

section Bloch

variable {H V W : Type*} [AddCommGroup H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ψ₀ : AddChar H ℂ} {T : V →ₗ[ℝ] V} {Q : V →ₗ[ℝ] W}

/-- **The covariance of the average of maps which commute with `T_p` commutes with `T_p`**, for
orthogonal representations. -/
theorem IsKerIntertwining.averageCovariance (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsKerIntertwining σ ψ₀ (T.averageCovariance Q) :=
  IsIntertwiningMap.averageCovariance hT hQ (hρ.comp _) (hσ.comp _)

/-- **The average of the squared inverse of maps which commute with `T_p` commutes with `T_p`**,
for orthogonal representations. -/
theorem IsKerIntertwining.averageInverseSq (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsKerIntertwining σ ψ₀ (T.averageInverseSq Q) :=
  IsIntertwiningMap.averageInverseSq hT hQ (hρ.comp _) (hσ.comp _)

/-- **The inverse of the covariance of the average of maps which commute with `T_p` commutes with
`T_p`**, for orthogonal representations. -/
theorem IsKerIntertwining.blockFormInverse (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary) :
    σ.IsKerIntertwining σ ψ₀ (T.blockFormInverse Q) :=
  IsIntertwiningMap.blockFormInverse hT hQ (hρ.comp _) (hσ.comp _)

variable [Fintype H]

/-- **The block of the covariance of the average is the covariance of the average of the blocks**,
`(Q T⁻¹ Qᵀ)_𝒪 = Q_𝒪 T_𝒪⁻¹ Q_𝒪ᵀ`, for an invertible `T` and a map `Q` which commute with `T_p`
between orthogonal representations: the covariance `S = Q (h + D Dᵀ)⁻¹ Qᵀ` of an average on a block
(Supplement `S-eq:two-brackets`; `IsKerIntertwining.blochBlockMap_comp_ringInverse_comp`). -/
theorem IsKerIntertwining.blochBlockMap_averageCovariance (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hu : IsUnit T) (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap σ σ ψ₀ (T.averageCovariance Q) j =
      (blochBlockMap ρ ρ ψ₀ T j).averageCovariance (blochBlockMap ρ σ ψ₀ Q j) := by
  rw [LinearMap.averageCovariance, hT.blochBlockMap_comp_ringInverse_comp hu (hQ.adjoint hρ hσ),
    LinearMap.averageCovariance, adjoint_blochBlockMap]

/-- **The block of the average of the squared inverse is that of the blocks**,
`(Q T⁻² Qᵀ)_𝒪 = Q_𝒪 T_𝒪⁻² Q_𝒪ᵀ`, for an invertible `T` and a map `Q` which commute with `T_p`
between orthogonal representations. -/
theorem IsKerIntertwining.blochBlockMap_averageInverseSq (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hu : IsUnit T) (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap σ σ ψ₀ (T.averageInverseSq Q) j =
      (blochBlockMap ρ ρ ψ₀ T j).averageInverseSq (blochBlockMap ρ σ ψ₀ Q j) := by
  have hTT : ρ.IsKerIntertwining ρ ψ₀ (T ∘ₗ T) := IsIntertwiningMap.comp hT hT
  rw [LinearMap.averageInverseSq_eq_averageCovariance,
    hTT.blochBlockMap_averageCovariance (hu.mul hu) hQ hρ hσ, hT.blochBlockMap_comp,
    LinearMap.averageInverseSq_eq_averageCovariance]

/-- **The block of the inverse of the covariance of the average is that of the blocks**,
`((Q T⁻¹ Qᵀ)⁻¹)_𝒪 = (Q_𝒪 T_𝒪⁻¹ Q_𝒪ᵀ)⁻¹`, for maps `T` and `Q` which commute with `T_p` between
orthogonal representations, `T` and `Q T⁻¹ Qᵀ` invertible. -/
theorem IsKerIntertwining.blochBlockMap_blockFormInverse (hT : ρ.IsKerIntertwining ρ ψ₀ T)
    (hu : IsUnit T) (hQ : ρ.IsKerIntertwining σ ψ₀ Q) (hS : IsUnit (T.averageCovariance Q))
    (hρ : ρ.IsUnitary) (hσ : σ.IsUnitary)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap σ σ ψ₀ (T.blockFormInverse Q) j =
      (blochBlockMap ρ ρ ψ₀ T j).blockFormInverse (blochBlockMap ρ σ ψ₀ Q j) := by
  rw [LinearMap.blockFormInverse, (hT.averageCovariance hQ hρ hσ).blochBlockMap_ringInverse hS,
    hT.blochBlockMap_averageCovariance hu hQ hρ hσ, LinearMap.blockFormInverse]

end Bloch

end Representation
