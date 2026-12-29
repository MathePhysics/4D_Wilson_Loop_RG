module

public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.ReQuadForm
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiCompress
public import CoreLean.WilsonLoop.GaugeGroup.LieL2

/-!
# The functions on a set of bonds as forms, through their extensions by zero

A function `B̃` on a finite set `T` of bonds with values in `𝔤` is read as a form by its extension
by zero (`lieForm`).  This is the extension by zero of `B̃` to all the bonds, read as a form
(`valForm1L2`): `lieForm T = valForm1L2 ∘ ext_T` (`lieForm_eq_valForm1L2_comp_extendByZero`).  So
for `T' ⊆ T` the form of a function on `T'` is that of its extension by zero to `T`
(`lieForm_comp_extendByZero`, the extensions by zero composing), and the real quadratic forms
`B̃ ↦ Re β(P B̃, P B̃)` of the forms of the Core (`lieQuadForm`, an instance of
`LinearMap.BilinForm.reQuadForm`) restrict along the extensions by zero
(`lieQuadForm_comp_extendByZero`).

## Main statements

* `CoreLean.WilsonLoop.lieForm_eq_valForm1L2_comp_extendByZero`: `lieForm T = valForm1L2 ∘ ext_T`.
* `CoreLean.WilsonLoop.lieForm_comp_extendByZero`: `lieForm T ∘ ext_{T' → T} = lieForm T'`.
* `CoreLean.WilsonLoop.lieQuadForm_eq_reQuadForm`: `lieQuadForm` is a `reQuadForm`.
* `CoreLean.WilsonLoop.lieQuadForm_comp_extendByZero`: the form on `T'` is the restriction of
  the form on `T ⊇ T'`.

## References

* Core (`BALABAN_CORE.tex`) `def:unit-form`(iii).
-/

@[expose] public section

open Function

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}

/-- **A function on a set of bonds with values in `𝔤`, as a form, is its extension by zero to all
the bonds, as a form** (`valForm1L2`). -/
theorem lieForm_eq_valForm1L2_comp_extendByZero (T : Finset (Fin 4 × Site n)) :
    lieForm hG T = valForm1L2 hG n ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).symm.toLinearMap ∘ₗ
        ExtendByZero.linearMap ℝ (LieSpace hG) (Subtype.val : T → Fin 4 × Site n) := by
  refine LinearMap.ext fun B ↦ funext fun μ ↦ funext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, valForm1L2_apply]
  change _ = val (ExtendByZero.linearMap ℝ (LieSpace hG) Subtype.val B (μ, x))
  rw [ExtendByZero.linearMap_apply]
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem B h,
      Subtype.val_injective.extend_apply B 0 (⟨(μ, x), h⟩ : T)]
  · rw [lieForm_apply_of_notMem B h, extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ h (hb ▸ b.2),
      Pi.zero_apply, map_zero]

/-- **The form of a function on `T'` is the form of its extension by zero to `T`**, along a map
`f : T' → T` of the bonds which keeps the bonds (the inclusion of `T' ⊆ T`). -/
theorem lieForm_comp_extendByZero {T T' : Finset (Fin 4 × Site n)} {f : T' → T}
    (hf : ∀ b, (f b : Fin 4 × Site n) = b) :
    lieForm hG T ∘ₗ ExtendByZero.linearMap ℝ (LieSpace hG) f = lieForm hG T' := by
  have hf' : Subtype.val ∘ f = Subtype.val := funext hf
  have hinj : Injective f := .of_comp (f := Subtype.val) (hf' ▸ Subtype.val_injective)
  rw [lieForm_eq_valForm1L2_comp_extendByZero, lieForm_eq_valForm1L2_comp_extendByZero,
    LinearMap.comp_assoc, LinearMap.comp_assoc,
    ExtendByZero.linearMap_comp Subtype.val_injective hinj, hf']

/-- **`lieQuadForm` is the real quadratic form of `β` along `P ∘ lieForm`.** -/
theorem lieQuadForm_eq_reQuadForm (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) :
    lieQuadForm hG β P T = β.reQuadForm (P.restrictScalars ℝ ∘ₗ lieForm hG T) :=
  rfl

/-- **The quadratic form of a bilinear form on `T'` is the restriction of the form on `T ⊇ T'`**:
`Re β(P B̃, P B̃)` reads the function `B̃` extended by zero, along a map `f : T' → T` of the bonds
which keeps the bonds. -/
theorem lieQuadForm_comp_extendByZero (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) {T T' : Finset (Fin 4 × Site n)} {f : T' → T}
    (hf : ∀ b, (f b : Fin 4 × Site n) = b) :
    (lieQuadForm hG β P T).comp (ExtendByZero.linearMap ℝ (LieSpace hG) f) =
      lieQuadForm hG β P T' := by
  rw [lieQuadForm_eq_reQuadForm, LinearMap.BilinForm.reQuadForm_comp, LinearMap.comp_assoc,
    lieForm_comp_extendByZero hf, lieQuadForm_eq_reQuadForm]

end CoreLean.WilsonLoop
