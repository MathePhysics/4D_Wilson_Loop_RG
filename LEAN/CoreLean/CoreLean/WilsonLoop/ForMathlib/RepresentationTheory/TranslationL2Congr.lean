module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLpCongr
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# Weighted permutations which commute with the translations on `ℓ²`

For actions of an additive group `H` on finite sets `ι` and `ι'`, the weighted permutation
`f ↦ w (f ∘ e.symm)` of the `ℓ²` functions (`LinearIsometryEquiv.piLpCongr`) along an equivalence
`e : ι ≃ ι'` intertwines the translation representations (`Representation.translationL2`) of a
subgroup of `H` where `e` is equivariant and the weights are invariant under it
(`Representation.isIntertwiningMap_translationL2_piLpCongr`).  The conjugations of the functions
on the bonds by a gauge transformation invariant under the translations (`e = Equiv.refl`) and
the pull-backs of these functions along the translations of the lattice (trivial weights) are the
instances used for the restrictions of `log Z` to the Bloch cosets.

## Main statements

* `Representation.isIntertwiningMap_translationL2_piLpCongr`.
-/

@[expose] public section

namespace Representation

variable {𝕜 V W H K ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [AddCommGroup H] [Monoid K] [Fintype ι]
  [Fintype ι'] [AddAction H ι] [AddAction H ι']

/-- **A weighted permutation of the `ℓ²` functions commutes with the translations** of a monoid
`K` acting through `φ : K →* Multiplicative H`, where the permutation is equivariant and the
weights are invariant under these translations:
`e.symm (g +ᵥ i') = g +ᵥ e.symm i'` and `w (g +ᵥ i') = w i'` for `g` in the image of `φ`. -/
theorem isIntertwiningMap_translationL2_piLpCongr (φ : K →* Multiplicative H) {e : ι ≃ ι'}
    (he : ∀ k i', e.symm ((φ k).toAdd +ᵥ i') = (φ k).toAdd +ᵥ e.symm i')
    {w : ι' → V ≃ₗᵢ[𝕜] W} (hw : ∀ k i', w ((φ k).toAdd +ᵥ i') = w i') :
    IsIntertwiningMap ((translationL2 𝕜 V H ι).comp φ) ((translationL2 𝕜 W H ι').comp φ)
      ((LinearIsometryEquiv.piLpCongr 2 e w).toLinearEquiv :
        (PiLp 2 fun _ : ι ↦ V) →ₗ[𝕜] PiLp 2 fun _ : ι' ↦ W) :=
  ⟨fun k f ↦ WithLp.ofLp_injective 2 <| funext fun i' ↦ by
    change w i' (f.ofLp ((φ k).toAdd +ᵥ e.symm i')) =
      w ((φ k).toAdd +ᵥ i') (f.ofLp (e.symm ((φ k).toAdd +ᵥ i')))
    rw [he, hw]⟩

end Representation
