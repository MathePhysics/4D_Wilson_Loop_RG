module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.RegularisedSchur
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# Regularised Schur complements on the Bloch blocks

Let `ρ`, `σ` be orthogonal representations of a finite abelian group `H` (the translations of a
torus) and `ψ₀` a character of `H` (the plane wave of a momentum `p`).  For operators `M`, `D`, `P`
which commute with the translations `T_p = ker ψ₀`, with `Dᵀ M D + P` invertible, the block on a
coset `𝒪` of the regularised Schur complement `M - M D (Dᵀ M D + P)⁻¹ Dᵀ M` is the regularised
Schur complement of the blocks (`IsKerIntertwining.blochBlockMap_regularisedSchurComplement`).
Where `P` vanishes on the block (as the projection `P₀` onto the coset `ℤp` does on the blocks
`𝒪 ≠ ℤp`) and the block of `D` is injective, it is the Schur complement of the block of `M` on the
range of the block of `D` (`IsKerIntertwining.blochBlockMap_regularisedSchurComplement_of_eq_zero`):
"inverses, projections, and Schur complements are taken fibrewise" (Supplement `S-sec:symbols`,
"Cosets").

## Main statements

* `Representation.IsKerIntertwining.blochBlockMap_regularisedSchurComplement`: the block of the
  regularised Schur complement.
* `Representation.IsKerIntertwining.blochBlockMap_regularisedSchurComplement_of_eq_zero`: on a
  block where `P` vanishes and `D` is injective, the Schur complement of the block.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-prop:top-level` (a).
-/

@[expose] public section

open Function LinearMap

namespace Representation

variable {H V W : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {ψ₀ : AddChar H ℂ} {M : Module.End ℝ V} {D : W →ₗ[ℝ] V} {P : Module.End ℝ W}

/-- **The block of a regularised Schur complement is the regularised Schur complement of the
blocks**, for `M`, `D`, `P` which commute with `T_p` and `Dᵀ M D + P` invertible: the blocks of
composites, adjoints and inverses are the composites, adjoints and inverses of the blocks. -/
theorem IsKerIntertwining.blochBlockMap_regularisedSchurComplement (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) (hM : ρ.IsKerIntertwining ρ ψ₀ M) (hD : σ.IsKerIntertwining ρ ψ₀ D)
    (hP : σ.IsKerIntertwining σ ψ₀ P) (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ (regularisedSchurComplement M D P) j =
      regularisedSchurComplement (blochBlockMap ρ ρ ψ₀ M j) (blochBlockMap σ ρ ψ₀ D j)
        (blochBlockMap σ σ ψ₀ P j) := by
  have hDa : ρ.IsKerIntertwining σ ψ₀ D.adjoint := IsKerIntertwining.adjoint hD hσ hρ
  have hΓ : σ.IsKerIntertwining σ ψ₀ (D.adjoint ∘ₗ M ∘ₗ D + P) :=
    IsIntertwiningMap.add (IsIntertwiningMap.comp hDa (IsIntertwiningMap.comp hM hD)) hP
  have hΓj : blochBlockMap σ σ ψ₀ (D.adjoint ∘ₗ M ∘ₗ D + P) j =
      (blochBlockMap σ ρ ψ₀ D j).adjoint ∘ₗ blochBlockMap ρ ρ ψ₀ M j ∘ₗ blochBlockMap σ ρ ψ₀ D j +
        blochBlockMap σ σ ψ₀ P j := by
    rw [blochBlockMap_add, IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp hM hD),
      hD.blochBlockMap_comp, adjoint_blochBlockMap]
  have hDaM : ρ.IsKerIntertwining σ ψ₀ (D.adjoint ∘ₗ M) := IsIntertwiningMap.comp hDa hM
  have hRDaM := IsIntertwiningMap.comp (IsIntertwiningMap.ringInverse hΓ) hDaM
  rw [regularisedSchurComplement, blochBlockMap_sub,
    IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp hD hRDaM),
    IsKerIntertwining.blochBlockMap_comp hRDaM, IsKerIntertwining.blochBlockMap_comp hDaM,
    hM.blochBlockMap_comp, ← adjoint_blochBlockMap,
    hΓ.blochBlockMap_ringInverse hu, hΓj, regularisedSchurComplement]

/-- **On a block where `P` vanishes and `D` is injective, the regularised Schur complement is the
Schur complement of the block of `M` on the range of the block of `D`**
(`IsKerIntertwining.blochBlockMap_regularisedSchurComplement`,
`LinearMap.regularisedSchurComplement_zero`). -/
theorem IsKerIntertwining.blochBlockMap_regularisedSchurComplement_of_eq_zero (hρ : ρ.IsUnitary)
    (hσ : σ.IsUnitary) (hM : ρ.IsKerIntertwining ρ ψ₀ M) (hD : σ.IsKerIntertwining ρ ψ₀ D)
    (hP : σ.IsKerIntertwining σ ψ₀ P) (hu : IsUnit (D.adjoint ∘ₗ M ∘ₗ D + P))
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hPj : blochBlockMap σ σ ψ₀ P j = 0)
    (hinj : Injective (blochBlockMap σ ρ ψ₀ D j)) :
    blochBlockMap ρ ρ ψ₀ (regularisedSchurComplement M D P) j =
      (blochBlockMap ρ ρ ψ₀ M j).schurComplement (range (blochBlockMap σ ρ ψ₀ D j)) := by
  rw [hM.blochBlockMap_regularisedSchurComplement hρ hσ hD hP hu, hPj,
    regularisedSchurComplement_zero _ hinj]

end Representation
