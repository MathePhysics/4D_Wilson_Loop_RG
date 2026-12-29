module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TranslationPiCompress
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Reindex

/-!
# The translations and the reindexings of the `𝔤`-valued `ℓ²` functions

Let an additive group `H` act on the index types `κ` and `ι`, and let `f : κ → ι` be equivariant,
`f (g +ᵥ x) = g +ᵥ f x`: the inclusion of a set of bonds invariant under the translations, or the
centres `y ↦ L y` of the blocks of a lattice, with the translations by `L y`.  The pull-back along
`f` (`LieSpace.funLeftL2`) and, for an injective `f`, the extension by zero along `f`
(`LieSpace.extendL2`) commute with the translations of the `𝔤`-valued `ℓ²` functions
(`Representation.translationL2`), as the maps of the functions do
(`Representation.funLeft_comp_translation`, `Representation.extendByZero_comp_translation`).

## Main statements

* `LieSpace.funLeftL2_comp_translationL2`: the pull-back along an equivariant map commutes with
  the translations.
* `LieSpace.extendL2_comp_translationL2`: the extension by zero along an injective equivariant map
  commutes with the translations.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Function Representation

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {H κ ι : Type*} [AddCommGroup H]
  [AddAction H κ] [AddAction H ι] {f : κ → ι}

/-- **The pull-back along an equivariant map commutes with the translations** of the `𝔤`-valued
`ℓ²` functions (`Representation.funLeft_comp_translation`). -/
theorem funLeftL2_comp_translationL2 (hf : ∀ (g : H) x, f (g +ᵥ x) = g +ᵥ f x)
    (g : Multiplicative H) :
    funLeftL2 hG f ∘ₗ translationL2 ℝ (LieSpace hG) H ι g =
      translationL2 ℝ (LieSpace hG) H κ g ∘ₗ funLeftL2 hG f :=
  LinearMap.ext fun F ↦ WithLp.ofLp_injective 2 <|
    LinearMap.congr_fun (funLeft_comp_translation (k := ℝ) (V := LieSpace hG) hf g) F.ofLp

/-- **The extension by zero along an injective equivariant map commutes with the translations**
of the `𝔤`-valued `ℓ²` functions (`Representation.extendByZero_comp_translation`). -/
theorem extendL2_comp_translationL2 (hfi : Injective f)
    (hf : ∀ (g : H) x, f (g +ᵥ x) = g +ᵥ f x) (g : Multiplicative H) :
    extendL2 hG f ∘ₗ translationL2 ℝ (LieSpace hG) H κ g =
      translationL2 ℝ (LieSpace hG) H ι g ∘ₗ extendL2 hG f :=
  LinearMap.ext fun F ↦ WithLp.ofLp_injective 2 <|
    LinearMap.congr_fun (extendByZero_comp_translation (k := ℝ) (V := LieSpace hG) hfi hf g) F.ofLp

end CoreLean.GaugeGroup.LieSpace
