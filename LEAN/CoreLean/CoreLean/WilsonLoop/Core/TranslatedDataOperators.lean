module

public import CoreLean.WilsonLoop.Core.LevelFormOperators
public import CoreLean.WilsonLoop.Core.LevelNormalisationCovariance
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Translation

/-!
# The maps and forms of translated data

Supplement `S-sec:symbols` ("Cosets": "every operator above is a translation-covariant function of
the background"), for the map `C` of the star bonds (Core `def:unit-walks`(iii)), the projection
`C` of the data restricted to the `𝔤`-valued functions on the star bonds (`lieFormProj`), and for
the operators `M_β` of the real parts of the forms of the data (`reFormL2Operator`).

The extension by zero along an equivariant injection commutes with the translations
(`GaugeGroup.LieSpace.extendL2_comp_translationL2`), and the compression of a projection which
commutes with a translation commutes with it (`compressForm1L2_comp_bondTranslationRep`).  So if
the projections `C, C'` of two data satisfy `C' (B(·, L t + ·)) = (C B)(·, L t + ·)`, the maps of
the star bonds satisfy `C' ∘ ρ(g) = σ(g) ∘ C`, `ρ` the translations of the star bonds by `L t`
and `σ` those of the bonds (`lieFormProj_comp_starRep`).  This holds for the data `d'` translated
from `d` by `t` (`UnitFormData.IsTranslate.proj_translateForm`, in `UnitDataTranslate`).  In the
same way, if `β'(B(·, s + ·), B'(·, s + ·)) = β(B, B')` then `M_β' ∘ σ(g) = σ(g) ∘ M_β`
(`reFormL2Operator_comp_bondTranslationRep`, in `UnitBondGammaTranslation`).

On the torus, the translate of a fine configuration by the reading `ψ_0 g` of a translation of
`T^{(n+1)}` is the lift of the translation by `ψ_{j+1} g` of the lattice of the step `j + 1`
(`ZeroCouplingSetting.levelUnitDataAt_translate`), and the data of the step there are the
translate of the data by `ψ_{j+1} g` (`ZeroCouplingSetting.isTranslate_levelUnitDataAt_translate`).

## Main statements

* `lieFormProj_comp_starRep`: the maps of the star bonds of two projections commuting with a
  translation are intertwined by it.
* `ZeroCouplingSetting.levelUnitDataAt_translate`,
  `ZeroCouplingSetting.isTranslate_levelUnitDataAt_translate`: the data of a step at a translated
  fine configuration.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
* Core `def:unit-walks`(iii), `def:unit-average`(iii), `lem:permuted-grid-maps`.
-/

@[expose] public section

open Function Representation

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **The maps of the star bonds of two projections commuting with a translation are intertwined
by it** (Core `def:unit-walks`(iii); Supplement `S-sec:symbols`, "Cosets"): if
`C' (B(·, L φ g + ·)) = (C B)(·, L φ g + ·)` for all the `1`-forms `B`, then the maps of the star
bonds `C̃ = C ∘ ext` (`lieFormProj`) satisfy `C̃' ∘ ρ(g) = σ(g) ∘ C̃`, `ρ` the translations of the
star bonds by `L φ g` (`CoordinateSets.starRep`) and `σ` those of the bonds
(`bondTranslationRep`): the extension by zero commutes with the translations
(`GaugeGroup.LieSpace.extendL2_comp_translationL2`), and so do the compressions
(`compressForm1L2_comp_bondTranslationRep`). -/
theorem lieFormProj_comp_starRep {L m : ℕ} [NeZero m] [NeZero (L * m)] (S : CoordinateSets L m)
    (hS : S.IsTranslationInvariant) {H : Type*} [AddCommGroup H] (φ : H →+ Site m)
    {C C' : Form1 N (L * m) →ₗ[ℂ] Form1 N (L * m)} (g : Multiplicative H)
    (hC : ∀ B, C' (fun μ x ↦ B μ (scaleSite L (φ g.toAdd) + x)) =
      fun μ x ↦ C B μ (scaleSite L (φ g.toAdd) + x)) :
    lieFormProj hG C' S.starBonds ∘ₗ S.starRep hS φ (LieSpace hG) g =
      bondTranslationRep ((scaleSiteHom L).comp φ) hG g ∘ₗ lieFormProj hG C S.starBonds := by
  let := S.starAddAction hS φ
  let := bondAddAction ((scaleSiteHom L).comp φ)
  have he := LieSpace.extendL2_comp_translationL2 hG
    (f := ((↑) : S.starBonds → Fin 4 × Site (L * m))) Subtype.val_injective
    (fun g b ↦ Prod.ext rfl (add_comm _ _)) g
  have hc := compressForm1L2_comp_bondTranslationRep (hG := hG) (T := C.restrictScalars ℝ)
    (T' := C'.restrictScalars ℝ) ((scaleSiteHom L).comp φ) ((scaleSiteHom L).comp φ) g hC
  simp only [lieFormProj]
  rw [LinearMap.comp_assoc, show S.starRep hS φ (LieSpace hG) g =
    translationL2 ℝ (LieSpace hG) H S.starBonds g from rfl, he, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ _) hc

namespace ZeroCouplingSetting

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The data of a step at a translated fine configuration are the data at the lift of the
translation** (Supplement `S-sec:symbols`, "Cosets"): for a fine configuration `V`, read on the
lattice `T^{(0)}` of the tower, and a translation `g` of `T^{(n+1)}`, the translate `θ_{-ψ_0 g} V`
is the lift to the fine lattice of the translation by `ψ_{j+1} g` of the lattice of the step
`j + 1` (`towerConfig_translate_fineTranslationHom`, `translate_neg_fineTranslationHom_eq_act`). -/
theorem levelUnitDataAt_translate (n m j : ℕ) (hj : j ≤ n)
    (g : Site ((P.chainScales n m).cellNum (n + 1))) (V : Config N (P.levelSize n m 0)) :
    P.levelUnitDataAt n m j hj (StraightExtension.translate V (-P.towerTranslationHom n m 0 g)) =
      P.levelUnitData n m j hj (AverageHolo.act (((P.chainScales n m).cells (j + 1)
        (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)).liftSymm
          (LatticeSymm.translation (P.levelTranslationHom n m j g))).bond
        (V.cast (P.chainScales n m).size_eq_nn.symm)) := by
  set U := V.cast (P.chainScales n m).size_eq_nn.symm
  have hVU : V = P.towerConfig n m U := by
    rw [towerConfig, Config.cast_cast, Config.cast_rfl]
  rw [hVU, ← map_neg, ← towerConfig_translate_fineTranslationHom, map_neg,
    levelUnitDataAt_towerConfig, P.translate_neg_fineTranslationHom_eq_act n m ⟨j, by omega⟩]

/-- **The data of a step at a translated fine configuration are the translate of the data**
(Supplement `S-sec:symbols`, "Cosets"): for a fine configuration `V` with values in `G`, read on
the lattice `T^{(0)}` of the tower, and a translation `g` of `T^{(n+1)}`, the data of the step
`j + 1` at `θ_{-ψ_0 g} V` are the translate by `ψ_{j+1} g` of the data at `V`: the translate is
the lift of the translation by `ψ_{j+1} g` (`towerConfig_translate_fineTranslationHom`,
`translate_neg_fineTranslationHom_eq_act`), at which the data are translated
(`isTranslate_torusUnitData_liftTranslation`). -/
theorem isTranslate_levelUnitDataAt_translate (n m j : ℕ) (hj : j ≤ n)
    (g : Site ((P.chainScales n m).cellNum (n + 1))) {V : Config N (P.levelSize n m 0)}
    (hV : LatticeKappa.IsGField G V) :
    (P.levelUnitDataAt n m j hj V).IsTranslate G.lieInput_of_compactSpace
      (P.levelUnitDataAt n m j hj (StraightExtension.translate V (-P.towerTranslationHom n m 0 g)))
      (P.levelTranslationHom n m j g) := by
  rw [levelUnitDataAt_translate]
  exact isTranslate_torusUnitData_liftTranslation G.lieInput_of_compactSpace P.isLogRadius
    ((LatticeKappa.isGField_cast _).2 hV) _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
