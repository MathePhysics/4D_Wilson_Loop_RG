module

public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification

@[expose] public section

/-!
# The complex fields of a torus and their translations

The `𝔤`-valued `ℓ²` `0`- and `1`-forms of a torus (`LieSpace.L2`) are a real form of the
`𝔤^c`-valued forms (`RealForm.piLp` of `LieSpace.realForm`, `𝔤^c = 𝔤 ⊕ i𝔤`), and the translations
of the complex forms complexify those of the real forms (`siteTranslationRep`,
`bondTranslationRep`).  On the complex forms the translations have the Bloch waves as isotypic
components (`Representation.mem_isotypic_translation_iff`), and the traces of the real Bloch blocks
of an operator are sums of the traces of its complex Bloch fibres
(`Representation.IsKerIntertwining.ofReal_sum_trace_blochBlockMap`; Supplement `S-sec:symbols`,
"Symbols": the symbols are read on the complex fields `X(x) = e^{ip·x} X(0)`).

## Main definitions

* `complexSiteTranslationRep φ hG`, `complexBondTranslationRep φ hG`: the translations through
  `φ` of the `𝔤^c`-valued `0`- and `1`-forms.

## Main statements

* `isComplexification_siteTranslationRep`, `isComplexification_bondTranslationRep`: they
  complexify the translations of the `𝔤`-valued `ℓ²` forms.
* `extendHom_compressL2_eq`, `extendHom_compressForm1L2_eq`, `extendHom_compressForm01L2_eq`: the
  complex extension of the compression of a complex linear map which preserves the `𝔤`-valued
  functions is the map itself on the `𝔤^c`-valued functions.
-/

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

variable {n : ℕ} {H : Type*} [AddCommGroup H] (φ : H →+ Site n) {G : GaugeGroup N}
  (hG : G.LieInput)

/-- **The translations on the `𝔤^c`-valued `0`-forms** (`Representation.translation`):
`(g · λ)(x) = λ(φ g + x)`. -/
def complexSiteTranslationRep :
    Representation ℂ (Multiplicative H) (Site n → G.lieCSubmodule hG) :=
  letI := siteAddAction φ
  Representation.translation ℂ (G.lieCSubmodule hG) H (Site n)

/-- **The translations on the `𝔤^c`-valued `1`-forms** (`Representation.translation`):
`(g · B)(μ, x) = B(μ, φ g + x)`. -/
def complexBondTranslationRep :
    Representation ℂ (Multiplicative H) (Fin 4 × Site n → G.lieCSubmodule hG) :=
  letI := bondAddAction φ
  Representation.translation ℂ (G.lieCSubmodule hG) H (Fin 4 × Site n)

variable {φ hG}

@[simp]
theorem complexSiteTranslationRep_apply (g : Multiplicative H) (f : Site n → G.lieCSubmodule hG)
    (x : Site n) : complexSiteTranslationRep φ hG g f x = f (φ g.toAdd + x) :=
  rfl

@[simp]
theorem complexBondTranslationRep_apply (g : Multiplicative H)
    (f : Fin 4 × Site n → G.lieCSubmodule hG) (b : Fin 4 × Site n) :
    complexBondTranslationRep φ hG g f b = f (b.1, φ g.toAdd + b.2) :=
  rfl

variable (φ hG)

/-- **The translations of the `𝔤^c`-valued `0`-forms complexify those of the `𝔤`-valued `ℓ²`
`0`-forms**, along the real form `RealForm.piLp` of `LieSpace.realForm`
(`RealForm.isComplexification_translationL2`). -/
theorem isComplexification_siteTranslationRep :
    (RealForm.piLp (fun _ : Site n ↦ LieSpace.realForm hG) 2).IsComplexification
      (siteTranslationRep φ hG) (complexSiteTranslationRep φ hG) :=
  letI := siteAddAction φ
  RealForm.isComplexification_translationL2 H (Site n) (LieSpace.realForm hG)

/-- **The translations of the `𝔤^c`-valued `1`-forms complexify those of the `𝔤`-valued `ℓ²`
`1`-forms**, along the real form `RealForm.piLp` of `LieSpace.realForm`
(`RealForm.isComplexification_translationL2`). -/
theorem isComplexification_bondTranslationRep :
    (RealForm.piLp (fun _ : Fin 4 × Site n ↦ LieSpace.realForm hG) 2).IsComplexification
      (bondTranslationRep φ hG) (complexBondTranslationRep φ hG) :=
  letI := bondAddAction φ
  RealForm.isComplexification_translationL2 H (Fin 4 × Site n) (LieSpace.realForm hG)

/-! ### The complex extensions of the compressions -/

section Compress

variable {ι κ : Type*} {n' : ℕ}

/-- **The complex extension of the compression of a complex linear map** which preserves the
`𝔤`-valued functions is the map itself on the `𝔤^c`-valued functions: if `T'` acts on the
`𝔤^c`-valued functions as `T` does on their values, it is the complex extension (along
`RealForm.piLp` of `LieSpace.realForm`) of the compression `proj ∘ T ∘ val`
(`LieSpace.compressL2`). -/
theorem extendHom_compressL2_eq {T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      (κ → Matrix (Fin N) (Fin N) ℂ)}
    (hT : ∀ f k, T (LieSpace.valL2 hG ι f) k ∈ G.lie)
    {T' : (ι → G.lieCSubmodule hG) →ₗ[ℂ] (κ → G.lieCSubmodule hG)}
    (hT' : ∀ F k, (T' F k : Matrix (Fin N) (Fin N) ℂ) = T (fun i ↦ F i) k) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
      (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
      (LieSpace.compressL2 hG (T.restrictScalars ℝ)) = T' := by
  refine (RealForm.eq_extendHom_of_incl _ _ fun a ↦ funext fun k ↦ Subtype.ext ?_).symm
  have h := congrFun (LieSpace.valL2_compressL2_of_mapsTo (T := T.restrictScalars ℝ) hT a) k
  rw [LieSpace.valL2_apply] at h
  rw [hT', RealForm.piLp_incl_apply, LieSpace.coe_realForm_incl_apply, h]
  simp only [RealForm.piLp_incl_apply, LieSpace.coe_realForm_incl_apply]
  rfl

/-- **The complex extension of the compression of a complex linear map of `1`-forms** which
preserves the `𝔤`-valued forms is the map itself on the `𝔤^c`-valued forms
(`extendHom_compressL2_eq`, read through the currying of upstream's `Form1`). -/
theorem extendHom_compressForm1L2_eq {S : Form1 N n →ₗ[ℂ] Form1 N n'}
    (hS : ∀ f μ x, S (LieSpace.valForm1L2 hG n f) μ x ∈ G.lie)
    {T' : (Fin 4 × Site n → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Site n' → G.lieCSubmodule hG)}
    (hT' : ∀ F μ x, (T' F (μ, x) : Matrix (Fin N) (Fin N) ℂ) = S (fun μ x ↦ F (μ, x)) μ x) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
      (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
      (LieSpace.compressForm1L2 hG (S.restrictScalars ℝ)) = T' :=
  extendHom_compressL2_eq hG
    (T := (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n')).symm.toLinearMap ∘ₗ
      S ∘ₗ (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)).toLinearMap)
    (fun f k ↦ hS f k.1 k.2) fun F k ↦ hT' F k.1 k.2

/-- **The complex extension of the compression of a complex linear map from `0`-forms to
`1`-forms** which preserves the `𝔤`-valued forms is the map itself on the `𝔤^c`-valued forms
(`extendHom_compressL2_eq`, read through the currying of upstream's `Form1`). -/
theorem extendHom_compressForm01L2_eq {S : Form0 N n →ₗ[ℂ] Form1 N n'}
    (hS : ∀ f μ x, S (LieSpace.valL2 hG (Site n) f) μ x ∈ G.lie)
    {T' : (Site n → G.lieCSubmodule hG) →ₗ[ℂ] (Fin 4 × Site n' → G.lieCSubmodule hG)}
    (hT' : ∀ F μ x, (T' F (μ, x) : Matrix (Fin N) (Fin N) ℂ) = S (fun x ↦ F x) μ x) :
    (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2).extendHom
      (RealForm.piLp (fun _ ↦ LieSpace.realForm hG) 2)
      (LieSpace.compressForm01L2 hG (S.restrictScalars ℝ)) = T' :=
  extendHom_compressL2_eq hG
    (T := (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n')).symm.toLinearMap ∘ₗ S)
    (fun f k ↦ hS f k.1 k.2) fun F k ↦ hT' F k.1 k.2

end Compress

end WilsonLoop

end CoreLean
