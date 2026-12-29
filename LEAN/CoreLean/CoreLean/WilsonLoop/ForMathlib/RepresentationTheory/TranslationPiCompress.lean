module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Bloch

/-!
# The translations and the compressions to invariant subsets

Let an additive group `G` act on `X` and on `X'`, and let `f : X' → X` be an equivariant map,
`f (g +ᵥ x) = g +ᵥ f x`: the inclusion of a subset of bonds invariant under the translations, with
the translations it inherits.  The restriction along `f` (`LinearMap.funLeft`) and, for an
injective `f`, the extension by zero along `f` (`Function.ExtendByZero.linearMap`) commute with the
translations (`Representation.translation`).  So the compression
`T ↦ (T (ext_f ·)) ∘ f` (`LinearMap.piCompress`) of an operator which commutes with the
translation by `g` commutes with the translation by `g` (`Commute.piCompress_translation`, and
`Representation.piCompress_comp_translation` for operators between two spaces of functions): the
operators of a step on a set of bonds commute with the translations which fix the set when the
operators on all the bonds do.

## Main statements

* `Representation.funLeft_comp_translation`: `(F ∘ (g +ᵥ ·)) ∘ f = (F ∘ f) ∘ (g +ᵥ ·)`.
* `Representation.extendByZero_comp_translation`: the extension by zero commutes with the
  translations.
* `Representation.piCompress_comp_translation`, `Commute.piCompress_translation`: the
  compressions of the operators which intertwine, or commute with, a translation intertwine, or
  commute with, it.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Function

namespace Representation

variable {k V G X X' : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommGroup G]
  [AddAction G X] [AddAction G X'] {f : X' → X}

/-- **The restriction along an equivariant map commutes with the translations.** -/
theorem funLeft_comp_translation (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x)
    (g : Multiplicative G) :
    LinearMap.funLeft k V f ∘ₗ translation k V G X g =
      translation k V G X' g ∘ₗ LinearMap.funLeft k V f :=
  LinearMap.ext fun F ↦ funext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, translation_apply, hf]

/-- **The extension by zero along an injective equivariant map commutes with the translations**:
`ext_f (F ∘ (g +ᵥ ·)) = (ext_f F) ∘ (g +ᵥ ·)`, the points off the image of `f` being moved off
it. -/
theorem extendByZero_comp_translation (hfi : Injective f)
    (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x) (g : Multiplicative G) :
    ExtendByZero.linearMap k V f ∘ₗ translation k V G X' g =
      translation k V G X g ∘ₗ ExtendByZero.linearMap k V f := by
  refine LinearMap.ext fun F ↦ funext fun x ↦ ?_
  simp only [LinearMap.comp_apply, ExtendByZero.linearMap_apply, translation_apply]
  by_cases hx : ∃ x', f x' = x
  · obtain ⟨x', rfl⟩ := hx
    rw [hfi.extend_apply, ← hf, hfi.extend_apply, translation_apply]
  · have hx' : ¬∃ x', f x' = Multiplicative.toAdd g +ᵥ x := fun ⟨x', h⟩ ↦
      hx ⟨-Multiplicative.toAdd g +ᵥ x', by rw [hf, h, neg_vadd_vadd]⟩
    rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', Pi.zero_apply, Pi.zero_apply]

/-- **The compression of an operator which intertwines a translation intertwines it**: for an
injective equivariant `f : X' → X` and an equivariant `f' : Y' → Y`, if `T` maps the translation by
`g` of the functions on `X` to that of the functions on `Y`, its compression `(T (ext_f ·)) ∘ f'`
(`LinearMap.piCompress`) maps the translation by `g` of the functions on `X'` to that of the
functions on `Y'` (`funLeft_comp_translation`, `extendByZero_comp_translation`). -/
theorem piCompress_comp_translation {W Y Y' : Type*} [AddCommMonoid W] [Module k W] [AddAction G Y]
    [AddAction G Y'] {f' : Y' → Y} (hfi : Injective f) (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x)
    (hf' : ∀ (g : G) y, f' (g +ᵥ y) = g +ᵥ f' y) {T : (X → V) →ₗ[k] (Y → W)}
    {g : Multiplicative G} (hT : T ∘ₗ translation k V G X g = translation k W G Y g ∘ₗ T) :
    LinearMap.piCompress k V W f f' T ∘ₗ translation k V G X' g =
      translation k W G Y' g ∘ₗ LinearMap.piCompress k V W f f' T := by
  refine LinearMap.ext fun F ↦ ?_
  have h1 := LinearMap.congr_fun (extendByZero_comp_translation (k := k) (V := V) hfi hf g) F
  have h2 := LinearMap.congr_fun hT (ExtendByZero.linearMap k V f F)
  have h3 := LinearMap.congr_fun (funLeft_comp_translation (k := k) (V := W) hf' g)
    (T (ExtendByZero.linearMap k V f F))
  simp only [LinearMap.comp_apply] at h1 h2 h3
  simp only [LinearMap.piCompress_apply, LinearMap.comp_apply, h1, h2, h3]

end Representation

/-- **The compression of an operator which commutes with a translation commutes with it**: for
an injective equivariant `f : X' → X`, if `T` commutes with the translation by `g` of the functions
on `X`, its compression `(T (ext_f ·)) ∘ f` (`LinearMap.piCompress`) commutes with the translation
by `g` of the functions on `X'` (`Representation.piCompress_comp_translation`). -/
theorem Commute.piCompress_translation {k V G X X' : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] [AddCommGroup G] [AddAction G X] [AddAction G X'] {f : X' → X}
    (hfi : Injective f) (hf : ∀ (g : G) x, f (g +ᵥ x) = g +ᵥ f x) {T : Module.End k (X → V)}
    {g : Multiplicative G} (hT : Commute T (Representation.translation k V G X g)) :
    Commute (LinearMap.piCompress k V V f f T) (Representation.translation k V G X' g) :=
  Representation.piCompress_comp_translation hfi hf hf hT.eq
