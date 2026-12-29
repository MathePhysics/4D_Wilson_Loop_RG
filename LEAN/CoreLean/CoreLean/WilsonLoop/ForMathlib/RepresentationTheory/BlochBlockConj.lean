module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# The blocks of `Q Δ⁻¹ R`

Let `ρ`, `σ`, `τ` be representations of a finite abelian group `H` (the translations of a torus)
on finite-dimensional real inner product spaces, and `ψ₀` a character of `H` (the plane wave of a
momentum `p`).  For an invertible operator `Δ` and a map `R` which commute with the translations
`T_p = ker ψ₀`, the block of `Q Δ⁻¹ R` on a real Bloch block is `Q_𝒪 Δ_𝒪⁻¹ R_𝒪`, for any map `Q`
(`IsKerIntertwining.blochBlockMap_comp_ringInverse_comp`): the blocks of composites whose inner
map commutes with `T_p` are the composites of the blocks, and the block of the inverse is the
inverse of the block.  Between orthogonal representations the blocks of adjoints are the adjoints
of the blocks, which gives the blocks of the two sandwiches of the closed forms of the functionals
of the levels (Supplement `S-eq:two-brackets`): the ghost operator `Dᵀ S⁻¹ D`
(`IsKerIntertwining.blochBlockMap_ringInverse_adjoint_conj`) and the covariance `S = Q Δ⁻¹ Qᵀ` of
an average (`IsKerIntertwining.blochBlockMap_averageCovariance`, in
`ForMathlib.RepresentationTheory.AverageCovariance`).

## Main statements

* `Representation.IsKerIntertwining.blochBlockMap_comp_ringInverse_comp`: the block of `Q Δ⁻¹ R`
  is `Q_𝒪 Δ_𝒪⁻¹ R_𝒪`.
* `Representation.IsKerIntertwining.blochBlockMap_ringInverse_adjoint_conj`: the block of
  `Dᵀ S⁻¹ D` is `D_𝒪ᵀ S_𝒪⁻¹ D_𝒪`.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`.
-/

@[expose] public section

open LinearMap

noncomputable section

namespace Representation

variable {H V W U : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {τ : Representation ℝ (Multiplicative H) U} {ψ₀ : AddChar H ℂ} {Δ : Module.End ℝ V}

omit [FiniteDimensional ℝ U] in
/-- **The block of `Q Δ⁻¹ R` is `Q_𝒪 Δ_𝒪⁻¹ R_𝒪`**, for an invertible `Δ` and a map `R` which
commute with `T_p`, and any map `Q`. -/
theorem IsKerIntertwining.blochBlockMap_comp_ringInverse_comp (hΔ : ρ.IsKerIntertwining ρ ψ₀ Δ)
    (hu : IsUnit Δ) {R : U →ₗ[ℝ] V} (hR : τ.IsKerIntertwining ρ ψ₀ R) (Q : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap τ σ ψ₀ (Q ∘ₗ Ring.inverse Δ ∘ₗ R) j =
      blochBlockMap ρ σ ψ₀ Q j ∘ₗ Ring.inverse (blochBlockMap ρ ρ ψ₀ Δ j) ∘ₗ
        blochBlockMap τ ρ ψ₀ R j := by
  rw [IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp
      (IsIntertwiningMap.ringInverse hΔ) hR), hR.blochBlockMap_comp,
    hΔ.blochBlockMap_ringInverse hu]

/-- **The block of `Dᵀ S⁻¹ D` is `D_𝒪ᵀ S_𝒪⁻¹ D_𝒪`**, for an invertible `S` and a map `D` which
commute with `T_p` between orthogonal representations: the ghost operator of a level on a block
(Supplement `S-eq:two-brackets`). -/
theorem IsKerIntertwining.blochBlockMap_ringInverse_adjoint_conj {S : Module.End ℝ W}
    (hS : σ.IsKerIntertwining σ ψ₀ S) (hu : IsUnit S) {D : V →ₗ[ℝ] W}
    (hD : ρ.IsKerIntertwining σ ψ₀ D) (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ (D.adjoint ∘ₗ Ring.inverse S ∘ₗ D) j =
      (blochBlockMap ρ σ ψ₀ D j).adjoint ∘ₗ Ring.inverse (blochBlockMap σ σ ψ₀ S j) ∘ₗ
        blochBlockMap ρ σ ψ₀ D j := by
  rw [hS.blochBlockMap_comp_ringInverse_comp hu hD, adjoint_blochBlockMap]

end Representation
