module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointIsometry
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# The blocks of congruences and Gram operators

For maps which commute with the translations `T_p = ker ψ₀` (`Representation.IsKerIntertwining`)
the block of a congruence `Pᵀ X P` is the congruence of the blocks,
`(Pᵀ X P)_𝒪 = P_𝒪ᵀ X_𝒪 P_𝒪`, and the block of a Gram operator `Aᵀ A` is the Gram operator of the
block, `(Aᵀ A)_𝒪 = A_𝒪ᵀ A_𝒪`; the latter does not change when the block of `A` is read in a
subspace of the block of its target which contains its range.  These are the forms of the operators
of the gauge-fixed parametrisations (Supplement `S-lem:top-representation`: `𝒫ᵀ (Δ + Aᵀ A) 𝒫`) on
the blocks of the cosets (`S-sec:symbols`, "Cosets").

## Main statements

* `Representation.IsKerIntertwining.blochBlockMap_adjoint_comp_comp`:
  `(Pᵀ X P)_𝒪 = P_𝒪ᵀ X_𝒪 P_𝒪`.
* `Representation.IsKerIntertwining.blochBlockMap_adjoint_comp_self`: `(Aᵀ A)_𝒪 = A_𝒪ᵀ A_𝒪`, and
  `Representation.IsKerIntertwining.blochBlockMap_adjoint_comp_self_of_eq_subtype_comp`: the same
  with `A_𝒪` read in a subspace containing its range.
* `Representation.IsKerIntertwining.blochBlockMap_adjoint_comp_smul_add_adjoint_comp_comp`:
  `(Pᵀ (c B + Aᵀ A) P)_𝒪 = P_𝒪ᵀ (c B_𝒪 + A_𝒪ᵀ A_𝒪) P_𝒪`.
-/

@[expose] public section

namespace Representation

variable {H V W U : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {τ : Representation ℝ (Multiplicative H) U} {ψ₀ : AddChar H ℂ}

namespace IsKerIntertwining

/-- **The block of a congruence is the congruence of the blocks**, `(Pᵀ X P)_𝒪 = P_𝒪ᵀ X_𝒪 P_𝒪`,
for `P` and `X` commuting with `T_p` (`IsKerIntertwining.blochBlockMap_comp`,
`adjoint_blochBlockMap`). -/
theorem blochBlockMap_adjoint_comp_comp {P : V →ₗ[ℝ] W} {X : W →ₗ[ℝ] W}
    (hP : ρ.IsKerIntertwining σ ψ₀ P) (hX : σ.IsKerIntertwining σ ψ₀ X)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ ρ ψ₀ (P.adjoint ∘ₗ X ∘ₗ P) j =
      (blochBlockMap ρ σ ψ₀ P j).adjoint ∘ₗ blochBlockMap σ σ ψ₀ X j ∘ₗ
        blochBlockMap ρ σ ψ₀ P j := by
  rw [IsKerIntertwining.blochBlockMap_comp (hX.comp hP), hP.blochBlockMap_comp,
    adjoint_blochBlockMap]

/-- **The block of a Gram operator is the Gram operator of the block**, `(Aᵀ A)_𝒪 = A_𝒪ᵀ A_𝒪`,
for `A` commuting with `T_p`. -/
theorem blochBlockMap_adjoint_comp_self {A : W →ₗ[ℝ] U} (hA : σ.IsKerIntertwining τ ψ₀ A)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap σ σ ψ₀ (A.adjoint ∘ₗ A) j =
      (blochBlockMap σ τ ψ₀ A j).adjoint ∘ₗ blochBlockMap σ τ ψ₀ A j := by
  rw [hA.blochBlockMap_comp, adjoint_blochBlockMap]

/-- **The Gram operator of a block read in a subspace**: if the block of `A` is a map `A'` into a
subspace `K` of the block of its target, followed by the inclusion of `K`, then
`(Aᵀ A)_𝒪 = A'ᵀ A'`, the inclusion being an isometry
(`LinearIsometry.adjoint_comp_self_comp`). -/
theorem blochBlockMap_adjoint_comp_self_of_eq_subtype_comp {A : W →ₗ[ℝ] U}
    (hA : σ.IsKerIntertwining τ ψ₀ A) {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    {K : Submodule ℝ (τ.blochBlock ψ₀ j)} {A' : σ.blochBlock ψ₀ j →ₗ[ℝ] K}
    (h : blochBlockMap σ τ ψ₀ A j = K.subtypeₗᵢ.toLinearMap ∘ₗ A') :
    blochBlockMap σ σ ψ₀ (A.adjoint ∘ₗ A) j = A'.adjoint ∘ₗ A' := by
  rw [hA.blochBlockMap_adjoint_comp_self, h, LinearIsometry.adjoint_comp_self_comp]

/-- **The block of the operator of a gauge-fixed parametrisation** (Supplement
`S-lem:top-representation`; `S-sec:symbols`, "Cosets"): for `P`, `B` and `A` commuting with `T_p`,
orthogonal representations, and the block of `A` read in a subspace `K` containing its range
through `A'`, `(Pᵀ (c B + Aᵀ A) P)_𝒪 = P_𝒪ᵀ (c B_𝒪 + A'ᵀ A') P_𝒪`. -/
theorem blochBlockMap_adjoint_comp_smul_add_adjoint_comp_comp {P : V →ₗ[ℝ] W}
    {B : W →ₗ[ℝ] W} {A : W →ₗ[ℝ] U} (hP : ρ.IsKerIntertwining σ ψ₀ P)
    (hB : σ.IsKerIntertwining σ ψ₀ B) (hA : σ.IsKerIntertwining τ ψ₀ A) (hσ : σ.IsUnitary)
    (hτ : τ.IsUnitary) (c : ℝ) {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    {K : Submodule ℝ (τ.blochBlock ψ₀ j)} {A' : σ.blochBlock ψ₀ j →ₗ[ℝ] K}
    (h : blochBlockMap σ τ ψ₀ A j = K.subtypeₗᵢ.toLinearMap ∘ₗ A') :
    blochBlockMap ρ ρ ψ₀ (P.adjoint ∘ₗ (c • B + A.adjoint ∘ₗ A) ∘ₗ P) j =
      (blochBlockMap ρ σ ψ₀ P j).adjoint ∘ₗ
        (c • blochBlockMap σ σ ψ₀ B j + A'.adjoint ∘ₗ A') ∘ₗ blochBlockMap ρ σ ψ₀ P j := by
  have hX : σ.IsKerIntertwining σ ψ₀ (c • B + A.adjoint ∘ₗ A) :=
    (hB.smul c).add ((hA.adjoint hσ hτ).comp hA)
  rw [hP.blochBlockMap_adjoint_comp_comp hX, blochBlockMap_add, blochBlockMap_smul,
    hA.blochBlockMap_adjoint_comp_self_of_eq_subtype_comp h]

end IsKerIntertwining

end Representation
