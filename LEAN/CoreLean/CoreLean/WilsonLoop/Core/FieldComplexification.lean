import CoreLean.WilsonLoop.Core.LevelOperators
import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Complexification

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

end WilsonLoop

end CoreLean
