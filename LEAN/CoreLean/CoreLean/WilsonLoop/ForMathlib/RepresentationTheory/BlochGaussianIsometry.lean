module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockIsometry
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# The Gaussian integrals and determinants of blocks of operators transported by isometries

For orthogonal representations `ρ`, `ρ'` of a finite abelian group `H` and a character `ψ₀`, a
linear isometry `e` which commutes with the translations of `ψ₀.ker` carries each real Bloch block
of `ρ` isometrically onto the block of `ρ'` of the same pair (`Representation.blochBlockIsometry`).
So the quantities of `log Z` on a block are invariant under such a transport:

* if `A' e = e A`, the Gaussian integrals of the blocks of `A'` and `A` agree
  (`Representation.blochGaussianIntegral_of_apply_eq`): the block of `e` preserves the volume and
  the forms of the blocks;
* if `f' e₁ = e₂ f` for two such isometries, the absolute values of the determinants of the blocks
  of `f'` and `f` agree (`Representation.abs_det_blochBlockMap_of_apply_eq`): the blocks of `e₁`,
  `e₂` have `|det| = 1` (`LinearIsometry.normDet_eq_one`).  With `e₁ = e₂` the determinants
  themselves agree (`Representation.det_blochBlockMap_of_apply_eq`).

These are the forms in which the restrictions of `log Z^{(j)}` to the cosets are invariant under
the symmetries which commute with `T_p` (Supplement `S-sec:symbols`, "Cosets";
`S-prop:current-total`, "The lift").

## Main statements

* `Representation.abs_det_blochBlockMap_of_apply_eq`
* `Representation.blochGaussianIntegral_of_apply_eq`

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-total`, `S-prop:one-loop-window`
  (Step 1).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace Representation

variable {H V V' : Type*} [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {ρ : Representation ℝ (Multiplicative H) V} {ρ' : Representation ℝ (Multiplicative H) V'}
  {ψ₀ : AddChar H ℂ}

/-- **The blocks of operators transported by two isometries which commute with `T_p` have
determinants of equal absolute value**: if `f' e₁ = e₂ f` for linear isometries `e₁`, `e₂` which
commute with the translations of `ker ψ₀` between orthogonal representations, then on every real
Bloch block `|det f'_j| = |det f_j|`, whether or not `f` and `f'` commute with the translations.
The blocks of `e₁` and `e₂` are isometries of the blocks (`blochBlockIsometry`), of `|det| = 1`. -/
theorem abs_det_blochBlockMap_of_apply_eq {f : V →ₗ[ℝ] V} {f' : V' →ₗ[ℝ] V'}
    (e₁ e₂ : V ≃ₗᵢ[ℝ] V') (he₁ : ρ.IsKerIntertwining ρ' ψ₀ (e₁.toLinearEquiv : V →ₗ[ℝ] V'))
    (he₂ : ρ.IsKerIntertwining ρ' ψ₀ (e₂.toLinearEquiv : V →ₗ[ℝ] V')) (hρ : ρ.IsUnitary)
    (hρ' : ρ'.IsUnitary) (hf : ∀ v, f' (e₁ v) = e₂ (f v))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    |LinearMap.det (blochBlockMap ρ' ρ' ψ₀ f' j)| = |LinearMap.det (blochBlockMap ρ ρ ψ₀ f j)| := by
  set E₁ := blochBlockIsometry e₁ he₁ j
  set E₂ := blochBlockIsometry e₂ he₂ j
  have key : blochBlockMap ρ' ρ' ψ₀ f' j ∘ₗ E₁.toLinearIsometry.toLinearMap =
      E₂.toLinearIsometry.toLinearMap ∘ₗ blochBlockMap ρ ρ ψ₀ f j :=
    LinearMap.ext fun v ↦ blochBlockMap_apply_of_apply_eq he₁ he₂ hρ hρ' hf j v
  have h := congrArg LinearMap.normDet key
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ E₁.toLinearEquiv.finrank_eq,
    LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearIsometry.normDet_eq_one,
    LinearIsometry.normDet_eq_one, mul_one, one_mul] at h
  rwa [← LinearMap.normDet_eq_abs_det, ← LinearMap.normDet_eq_abs_det]

/-- **The Gaussian integrals of the blocks of operators conjugate by an isometry which commutes
with `T_p` are equal**: if `A' e = e A` for a linear isometry `e` which commutes with the
translations of `ker ψ₀` between orthogonal representations, then on every real Bloch block
`∫ e^{-⟪x, A'_j x⟫/2} dx = ∫ e^{-⟪x, A_j x⟫/2} dx`, whether or not `A` and `A'` commute with the
translations.  The block of `e` is an isometry of the blocks (`blochBlockIsometry`), which
preserves the volume and carries the block of `A` to that of `A'`
(`blochBlockMap_apply_of_apply_eq`). -/
theorem blochGaussianIntegral_of_apply_eq [MeasurableSpace V] [BorelSpace V] [MeasurableSpace V']
    [BorelSpace V'] {A : V →ₗ[ℝ] V} {A' : V' →ₗ[ℝ] V'} (e : V ≃ₗᵢ[ℝ] V')
    (he : ρ.IsKerIntertwining ρ' ψ₀ (e.toLinearEquiv : V →ₗ[ℝ] V')) (hρ : ρ.IsUnitary)
    (hρ' : ρ'.IsUnitary) (hA : ∀ v, A' (e v) = e (A v))
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ'.blochGaussianIntegral ψ₀ A' j = ρ.blochGaussianIntegral ψ₀ A j := by
  set E := blochBlockIsometry e he j
  rw [blochGaussianIntegral, blochGaussianIntegral,
    ← E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change Real.exp (-⟪E x, blochBlockMap ρ' ρ' ψ₀ A' j (blochBlockMap ρ ρ' ψ₀ _ j x)⟫ / 2) = _
  rw [blochBlockMap_apply_of_apply_eq he he hρ hρ' hA j x, ← blochBlockIsometry_apply e he,
    LinearIsometryEquiv.inner_map_map]

end Representation
