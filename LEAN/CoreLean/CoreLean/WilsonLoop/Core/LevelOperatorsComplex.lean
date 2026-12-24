module

public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations

@[expose] public section

/-!
# The operators of the levels at `U = 1` on the complex fields

At `U = 1` the operators of the levels, `h(1)`, `Q̃_j(1)` and `D̄_j(1)`, commute with all the
translations `ψ_j ∘ θ` of the top lattice read on the levels, not only with the translations `T_p`
which fix a background (`isIntertwiningMap_chainLevelStep_one`,
`isIntertwiningMap_chainLevelGaugeAction_one`, `isIntertwiningMap_chainGaugeInvariantHessian_one`).
Their complex linear extensions to the `𝔤^c`-valued fields (`RealForm.extendHom` along
`RealForm.piLp` of `LieSpace.realForm`) then commute with the translations of the complex fields
(`isIntertwiningMap_extendHom_chainLevelStep_one`, …), so that they act on the Bloch waves of each
quasi-momentum through their Bloch fibres (`Representation.IsIntertwiningMap.apply_blochWave`), the
fibre of a composite is the composite of the fibres
(`Representation.IsIntertwiningMap.blochFibre_comp`), and the fibre traces are the traces of the
fibres (`Representation.IsIntertwiningMap.fibreTrace_translation`).

This is Supplement `S-sec:symbols`, "Symbols": "At `U = 1` every operator commutes with the
translations of the coarse lattice, and its Bloch fibre at quasi-momentum `q` is its *symbol*".

## Main definitions

* `ZeroCouplingSetting.complexChainLevelStep`, `ZeroCouplingSetting.complexChainLevelGaugeAction`,
  `ZeroCouplingSetting.complexChainGaugeInvariantHessian`: the complex linear extensions of
  `Q̃_j(U)`, `D̄_j(U)` and `h(U)` to the `𝔤^c`-valued fields.

## Main statements

* `ZeroCouplingSetting.isTopTranslationInvariant_one`: `U = 1` is invariant under every
  translation of the top lattice.
* `ZeroCouplingSetting.isIntertwiningMap_chainLevelStep_one`, `…GaugeAction_one`,
  `…GaugeInvariantHessian_one`: the operators of the levels at `U = 1` commute with the
  translations `ψ_j ∘ θ`.
* `ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelStep_one`, `…GaugeAction_one`,
  `…GaugeInvariantHessian_one`: so do their complex linear extensions, on the complex fields.
-/

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **`U = 1` is invariant under every translation of the top lattice.** -/
theorem isTopTranslationInvariant_one (n m : ℕ) (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    P.IsTopTranslationInvariant n m 1 a :=
  P.isTopTranslationInvariant_iff_translate.2 (by rw [towerConfig, Config.cast_one]; rfl)

/-! ### The complex extensions of the operators of the levels -/

/-- **The complex extension of the step `Q̃_j(U)`** to the `𝔤^c`-valued `1`-forms of the levels:
the complex linear map which is `Q̃_j(U)` on the `𝔤`-valued forms (`RealForm.extendHom` along
`RealForm.piLp` of `LieSpace.realForm`). -/
noncomputable abbrev complexChainLevelStep (n m : ℕ)
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    (Fin 4 × Site (P.levelSize n m j) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
      (Fin 4 × Site (P.levelSize n m (j + 1)) → G.lieCSubmodule G.lieInput_of_compactSpace) :=
  (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).extendHom
    (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2)
    (P.chainLevelStep n m U j)

/-- **The complex extension of the coarse gauge action `D̄_j(U)`**, from the `𝔤^c`-valued
`0`-forms to the `𝔤^c`-valued `1`-forms of the level `j`. -/
noncomputable abbrev complexChainLevelGaugeAction (n m : ℕ)
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    (Site (P.levelSize n m j) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
      (Fin 4 × Site (P.levelSize n m j) → G.lieCSubmodule G.lieInput_of_compactSpace) :=
  (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).extendHom
    (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2)
    (P.chainLevelGaugeAction n m U j)

/-- **The complex extension of the gauge invariant Hessian `h(U)`** on the `𝔤^c`-valued `1`-forms
of the fine lattice (`RealForm.extend`). -/
noncomputable abbrev complexChainGaugeInvariantHessian (n m : ℕ)
    (U : Config N (P.chainScales n m).size) :
    Module.End ℂ (Fin 4 × Site (P.levelSize n m 0) → G.lieCSubmodule G.lieInput_of_compactSpace) :=
  (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).extend
    (P.chainGaugeInvariantHessian n m U)

variable {n m : ℕ} {H : Type*} [AddCommGroup H]
  (θ : H →+ Site ((P.chainScales n m).cellNum (n + 1)))

/-! ### The operators of the levels at `U = 1` commute with the translations -/

/-- **`Q̃_j(1)` commutes with the translations** (Supplement `S-sec:symbols`, "Symbols"): at `U = 1`
the step `Q̃_j`, `j + 1 ≤ n + 1`, intertwines the translations `ψ_j ∘ θ` and `ψ_{j+1} ∘ θ` of the
levels (`isIntertwiningMap_chainLevelStep`). -/
theorem isIntertwiningMap_chainLevelStep_one {j : ℕ} (hj : j ≤ n) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ) G.lieInput_of_compactSpace)
      (P.chainLevelStep n m 1 j) :=
  P.isIntertwiningMap_chainLevelStep (fun _ ↦ P.isTopTranslationInvariant_one n m _) hj

/-- **`D̄_j(1)` commutes with the translations** (Supplement `S-sec:symbols`, "Symbols"), at every
level `j ≤ n + 1` (`isIntertwiningMap_chainLevelGaugeAction`). -/
theorem isIntertwiningMap_chainLevelGaugeAction_one {j : ℕ} (hj : j ≤ n + 1) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace)
      (P.chainLevelGaugeAction n m 1 j) :=
  P.isIntertwiningMap_chainLevelGaugeAction (fun _ ↦ P.isTopTranslationInvariant_one n m _) hj

/-- **`h(1)` commutes with the translations** (Supplement `S-sec:symbols`, "Symbols";
`isIntertwiningMap_chainGaugeInvariantHessian`). -/
theorem isIntertwiningMap_chainGaugeInvariantHessian_one :
    (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (bondTranslationRep ((P.towerTranslationHom n m 0).comp θ) G.lieInput_of_compactSpace)
      (P.chainGaugeInvariantHessian n m 1) :=
  P.isIntertwiningMap_chainGaugeInvariantHessian fun _ ↦ P.isTopTranslationInvariant_one n m _

/-! ### Their complex extensions commute with the translations of the complex fields -/

/-- **The complex extension of `Q̃_j(1)` commutes with the translations of the complex fields**
(Supplement `S-sec:symbols`, "Symbols": the symbols are read on the complex fields): the complex
linear extension of `Q̃_j(1)` to the `𝔤^c`-valued `1`-forms intertwines the translations
`ψ_j ∘ θ` and `ψ_{j+1} ∘ θ` of the complex fields of the levels. -/
theorem isIntertwiningMap_extendHom_chainLevelStep_one {j : ℕ} (hj : j ≤ n) :
    (complexBondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (complexBondTranslationRep ((P.towerTranslationHom n m (j + 1)).comp θ)
        G.lieInput_of_compactSpace)
      (P.complexChainLevelStep n m 1 j) :=
  (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep _ _) (P.isIntertwiningMap_chainLevelStep_one θ hj)

/-- **The complex extension of `D̄_j(1)` commutes with the translations of the complex fields**
(Supplement `S-sec:symbols`, "Symbols"), at every level `j ≤ n + 1`. -/
theorem isIntertwiningMap_extendHom_chainLevelGaugeAction_one {j : ℕ} (hj : j ≤ n + 1) :
    (complexSiteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (complexBondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace)
      (P.complexChainLevelGaugeAction n m 1 j) :=
  (isComplexification_siteTranslationRep _ _).isIntertwiningMap_extendHom
    (isComplexification_bondTranslationRep _ _)
    (P.isIntertwiningMap_chainLevelGaugeAction_one θ hj)

/-- **The complex extension of `h(1)` commutes with the translations of the complex fields**
(Supplement `S-sec:symbols`, "Symbols"). -/
theorem isIntertwiningMap_extend_chainGaugeInvariantHessian_one :
    (complexBondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace).IsIntertwiningMap
      (complexBondTranslationRep ((P.towerTranslationHom n m 0).comp θ)
        G.lieInput_of_compactSpace)
      (P.complexChainGaugeInvariantHessian n m 1) :=
  (isComplexification_bondTranslationRep _ _).isIntertwiningMap_extend
    (P.isIntertwiningMap_chainGaugeInvariantHessian_one θ)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
