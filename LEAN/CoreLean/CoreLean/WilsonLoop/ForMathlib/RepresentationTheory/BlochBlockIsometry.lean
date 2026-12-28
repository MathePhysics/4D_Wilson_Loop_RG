module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockAddEquiv

/-!
# The real Bloch blocks of maps transported by isometries

For representations of a finite abelian group `H` and a character `ψ₀`, the block
`blochBlockMap ρ σ ψ₀ f j` of a map `f` on the real Bloch blocks of `j` (`BlochBlock.lean`) is
functorial in the maps which commute with the translations of `ψ₀.ker`: the block of `g ∘ f` is
the composite of the blocks when either map commutes with them, so the block of a map transported
by such maps is the transported block, and the block of a linear isometry which commutes with
them is a linear isometry of the blocks.

## Main definitions

* `Representation.blochBlockIsometry`: the block of a linear isometry equivalence which commutes
  with the translations of `ψ₀.ker`, a linear isometry equivalence of the blocks.

## Main statements

* `Representation.IsKerIntertwining.blochBlockMap_comp_left`: the block of `g ∘ f` is the
  composite of the blocks when `g` commutes with the translations.
* `Representation.blochBlockMap_apply_of_apply_eq`: **the blocks of transported maps are the
  transported blocks**.
* `Representation.det_blochBlockMap_of_apply_eq` (`BlochBlockAddEquiv.lean`): the blocks of
  operators conjugate by such an isometry have the same determinant.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:bare-polarisation` (Step 4).
-/

@[expose] public section

noncomputable section

namespace Representation

variable {H V W U V' W' : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℝ (Multiplicative H) W}
  {τ : Representation ℝ (Multiplicative H) U} {ρ' : Representation ℝ (Multiplicative H) V'}
  {σ' : Representation ℝ (Multiplicative H) W'} {ψ₀ : AddChar H ℂ}

/-- **The block of a composite is the composite of the blocks**, when the second map commutes with
`T_p` between orthogonal representations: the adjoint of `IsKerIntertwining.blochBlockMap_comp`. -/
theorem IsKerIntertwining.blochBlockMap_comp_left {g : W →ₗ[ℝ] U}
    (hg : σ.IsKerIntertwining τ ψ₀ g) (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) (f : V →ₗ[ℝ] W)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap ρ τ ψ₀ (g ∘ₗ f) j = blochBlockMap σ τ ψ₀ g j ∘ₗ blochBlockMap ρ σ ψ₀ f j := by
  apply LinearMap.adjoint.injective
  rw [adjoint_blochBlockMap, LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_blochBlockMap,
    adjoint_blochBlockMap, (hg.adjoint hσ hτ).blochBlockMap_comp]

/-- **The blocks of transported maps are the transported blocks**: if `f' e = e' f` for maps `e`,
`e'` which commute with `T_p` (into orthogonal representations), then the block of `f'` carries
the block of `e` to the block of `e'` composed with the block of `f`, for any `f`. -/
theorem blochBlockMap_apply_of_apply_eq {f : V →ₗ[ℝ] W} {f' : V' →ₗ[ℝ] W'} {e : V →ₗ[ℝ] V'}
    {e' : W →ₗ[ℝ] W'} (he : ρ.IsKerIntertwining ρ' ψ₀ e) (he' : σ.IsKerIntertwining σ' ψ₀ e')
    (hσ : σ.IsUnitary) (hσ' : σ'.IsUnitary) (hf : ∀ v, f' (e v) = e' (f v))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (v : ρ.blochBlock ψ₀ j) :
    blochBlockMap ρ' σ' ψ₀ f' j (blochBlockMap ρ ρ' ψ₀ e j v) =
      blochBlockMap σ σ' ψ₀ e' j (blochBlockMap ρ σ ψ₀ f j v) := by
  have hf' : f' ∘ₗ e = e' ∘ₗ f := LinearMap.ext hf
  rw [← LinearMap.comp_apply, ← he.blochBlockMap_comp, ← LinearMap.comp_apply,
    ← he'.blochBlockMap_comp_left hσ hσ', hf']

/-- **A linear isometry which commutes with `T_p`, on a real Bloch block**: its block
(`blochBlockMap`), a linear isometry equivalence of the blocks of `j`. -/
def blochBlockIsometry (e : V ≃ₗᵢ[ℝ] W)
    (he : ρ.IsKerIntertwining σ ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] W))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.blochBlock ψ₀ j ≃ₗᵢ[ℝ] σ.blochBlock ψ₀ j :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := blochBlockMap ρ σ ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] W) j
      norm_map' := fun v ↦ by
        rw [← Submodule.norm_coe, he.coe_blochBlockMap_apply]
        exact e.norm_map v }
    (he.surjective_blochBlockMap e.surjective j)

omit [FiniteDimensional ℝ V] in
@[simp]
theorem blochBlockIsometry_apply (e : V ≃ₗᵢ[ℝ] W)
    (he : ρ.IsKerIntertwining σ ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] W))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (v : ρ.blochBlock ψ₀ j) :
    blochBlockIsometry e he j v = blochBlockMap ρ σ ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] W) j v :=
  rfl

omit [FiniteDimensional ℝ V] in
/-- **The block of an isometry is its restriction**: on the vectors of the block, the block of
`e` acts as `e` (`IsKerIntertwining.coe_blochBlockMap_apply`). -/
@[simp]
theorem coe_blochBlockIsometry_apply (e : V ≃ₗᵢ[ℝ] W)
    (he : ρ.IsKerIntertwining σ ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] W))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) (v : ρ.blochBlock ψ₀ j) :
    ((blochBlockIsometry e he j v : σ.blochBlock ψ₀ j) : W) = e v := by
  rw [blochBlockIsometry_apply, he.coe_blochBlockMap_apply]
  rfl

end Representation

end
