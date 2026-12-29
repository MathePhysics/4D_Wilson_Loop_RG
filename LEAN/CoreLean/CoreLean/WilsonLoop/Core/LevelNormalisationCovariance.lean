module

public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.LevelCosetCovariance
public import CoreLean.WilsonLoop.Core.UnitDataTranslate

/-!
# The operators of the normalisation of a step are covariant

Supplement `S-sec:symbols` ("Cosets": "every operator above is a translation-covariant function of
the background and so commutes with `T_p`"), for the normalisation `Z^{(j)}` of the step `j + 1`
in the form `-log det (L q) - ½ log det Γ + const` of [WL] `eq:gaussian-normalisation`.

Along the configuration `U(B)` in the Landau gauge of the top level of the chain
(`chainLandauConfig`), near `B = 0`, the configuration of the translated field is the lift of the
translation of `U(B)` (`eventually_chainLandauConfig_translation`), so the data of the step at
`U(τ_g B)` are the translate of those at `U(B)` by the reading `ψ g` of `g` on `T^{(j+1)}`
(`eventually_isTranslate_levelUnitData`; `isTranslate_torusUnitData_liftTranslation`).  The map of
the central bonds and the form `Γ` of translated data are conjugate by the translations of the
bonds (`UnitFormData.IsTranslate.centralMap_lieFormPullbackL2`,
`UnitFormData.IsTranslate.starGamma_lieFormPullbackL2`), which are the translations of the `ℓ²`
functions on the bonds (`CoordinateSets.coarseRep_eq_lieFormPullbackL2`,
`CoordinateSets.starRep_eq_lieFormPullbackL2`): the families `B ↦ L q(U(B))` and `B ↦ Γ(U(B))`
are covariant near `0` (`eventually_isCovariantNear_levelCentralOperator`,
`eventually_isCovariantNear_levelGammaOperator`).

## Main statements

* `ZeroCouplingSetting.translate_neg_fineTranslationHom_eq_act`: the translate of a configuration
  by `-ψ_0 g` is its pull-back along the lift of the translation by `ψ_{j+1} g`.
* `ZeroCouplingSetting.eventually_isTranslate_levelUnitData`: the data of the step at `U(τ_g B)`
  are the translate of those at `U(B)`.
* `ZeroCouplingSetting.eventually_isCovariantNear_levelCentralOperator`,
  `ZeroCouplingSetting.eventually_isCovariantNear_levelGammaOperator`: **the map of the central
  bonds and the form `Γ` of a step are covariant near `B = 0`**.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 2).
* [WL] `eq:gaussian-normalisation`; Core `def:unit-form`, `lem:permuted-grid-maps`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup StraightExtension

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The translate by `-ψ_0 g` is the pull-back along the lift of the translation by
`ψ_{j+1} g`**: the cells of `T^{(j+1)}` at the readings `ψ_{j+1} g` of the translations of
`T^{(n+1)}` have the centres of the cells of `T^{(n+1)}` (`centre_levelTranslationHom`), so the
translate of a fine configuration by the reading `ψ_0 (-g)` on the fine lattice
(`liftTranslate_eq_translate_fineTranslationHom`) is the lift of the translation by `ψ_{j+1} g`
(`liftTranslate_eq_translate`, `CubeGrid.liftSymm_inv`, `LatticeSymm.translation_inv`). -/
theorem translate_neg_fineTranslationHom_eq_act (n m : ℕ) (j : Fin (n + 1))
    (g : Site ((P.chainScales n m).cellNum (n + 1))) (U : Config N (P.chainScales n m).size) :
    translate U (-P.fineTranslationHom n m g) =
      AverageHolo.act (((P.chainScales n m).cells (j + 1) (P.succ_le_chainScales_k m j)).liftSymm
        (LatticeSymm.translation (P.levelTranslationHom n m j g))).bond U := by
  rw [← map_neg, ← P.liftTranslate_eq_translate_fineTranslationHom (P.chainScales_k n m).ge,
    liftTranslate_eq_translate,
    ← P.centre_levelTranslationHom m j, ← liftTranslate_eq_translate, liftTranslate,
    ← CubeGrid.liftSymm_inv]
  exact congrArg (fun h ↦ AverageHolo.act (CubeGrid.liftSymm _ h).bond U)
    ((LatticeSymm.translation_inv _).trans (congrArg LatticeSymm.translation
      (show -P.levelTranslationHom n m j (-g) = P.levelTranslationHom n m j g by
        rw [map_neg, neg_neg])))

/-- **The data of a step at the translated field are the translate of the data** (Supplement
`S-sec:symbols`, "Cosets"): in the regime, on the tori of the chain, for every
level `j ≤ n` and every translation `g` of the top lattice, near `B = 0` the data of the step at
`U(τ_g B)` are the translate by `ψ_{j+1} g` (`levelTranslationHom`) of the data at `U(B)`
(`UnitFormData.IsTranslate`): `U(τ_g B)` is the lift of the translation of `U(B)`
(`eventually_chainLandauConfig_translation`, `translate_neg_fineTranslationHom_eq_act`), a gauge
field with values in `G` (`eventually_isGField_levelLandauConfig`), at which the data are
translated (`isTranslate_torusUnitData_liftTranslation`). -/
theorem eventually_isTranslate_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1)) (g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))),
        ∀ᶠ B in 𝓝 0, (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m B)).IsTranslate
          G.lieInput_of_compactSpace
          (P.levelUnitData n m j j.is_le (P.chainLandauConfig n m
            (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
              (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B)))
          (P.levelTranslationHom n m j g.toAdd) := by
  filter_upwards [eventually_chainLandauConfig_translation] with P hτ n m j g
  filter_upwards [hτ n m g, P.eventually_isGField_chainLandauConfig n m] with B hB hBG
  rw [hB, P.translate_neg_fineTranslationHom_eq_act n m j]
  exact isTranslate_torusUnitData_liftTranslation G.lieInput_of_compactSpace P.isLogRadius hBG _

/-- **The map of the central bonds is covariant near `B = 0`** (Supplement `S-sec:symbols`,
"Cosets": "every operator above is a translation-covariant function of the background"): in the
regime, on the tori of the chain, for every level `j ≤ n`,
`L q(U(τ_g B)) = ρ(g) L q(U(B)) ρ(g)⁻¹` for `B` near `0`, `τ` the translations of the fields of the
top lattice and `ρ` those of the bonds `𝖼(𝕋)` (`levelCoarseRep`): the data at `U(τ_g B)` are the
translate of those at `U(B)` (`eventually_isTranslate_levelUnitData`), whose maps of the central
bonds are conjugate by the translation of the bonds
(`UnitFormData.IsTranslate.centralMap_lieFormPullbackL2`,
`CoordinateSets.coarseRep_eq_lieFormPullbackL2`). -/
theorem eventually_isCovariantNear_levelCentralOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        (translation ℝ (LieSpace G.lieInput_of_compactSpace)
          (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear
          (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelCentralOperator n m j) 0 := by
  filter_upwards [eventually_isTranslate_levelUnitData] with P hT n m j g
  filter_upwards [hT n m j g, P.eventually_isGField_chainLandauConfig n m] with B hd hBG
  have hV := isGField_config_torusUnitData G.lieInput_of_compactSpace P.isLogRadius hBG
    (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (n := j)
    (hn := Nat.succ_le_succ j.is_le)
  refine eq_linHom_apply_iff.2 (LinearMap.ext fun f ↦ ?_)
  rw [levelCoarseRep, CoordinateSets.coarseRep_eq_lieFormPullbackL2 _ _ _ _
    (hV.blockAverage G.lieInput_of_compactSpace P.isLogRadius)]
  exact hd.centralMap_lieFormPullbackL2 (P.isTranslationInvariant_levelSets n m j j.is_le)
    P.isLogRadius (P.chainScales n m).odd_L hV f

/-- **The form `Γ` of a step is covariant near `B = 0`** (Supplement `S-sec:symbols`, "Cosets"): in
the regime, on the tori of the chain, for every level `j ≤ n`,
`Γ(U(τ_g B)) = ρ(g) Γ(U(B)) ρ(g)⁻¹` for `B` near `0`, `ρ` the translations of the star bonds
(`levelStarRep`): the data at `U(τ_g B)` are the translate of those at `U(B)`
(`eventually_isTranslate_levelUnitData`), whose forms `Γ` are conjugate by the translation of the
star bonds (`UnitFormData.IsTranslate.starGamma_lieFormPullbackL2`,
`CoordinateSets.starRep_eq_lieFormPullbackL2`). -/
theorem eventually_isCovariantNear_levelGammaOperator [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        (translation ℝ (LieSpace G.lieInput_of_compactSpace)
          (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear
          (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j))
          (P.levelGammaOperator n m j) 0 := by
  filter_upwards [eventually_isTranslate_levelUnitData] with P hT n m j g
  filter_upwards [hT n m j g, P.eventually_isGField_chainLandauConfig n m] with B hd hBG
  have hV := isGField_config_torusUnitData G.lieInput_of_compactSpace P.isLogRadius hBG
    (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R) (n := j)
    (hn := Nat.succ_le_succ j.is_le)
  refine eq_linHom_apply_iff.2 (LinearMap.ext fun f ↦ ?_)
  rw [levelStarRep, CoordinateSets.starRep_eq_lieFormPullbackL2 _ _ _ _ hV]
  exact hd.starGamma_lieFormPullbackL2 (P.isTranslationInvariant_levelSets n m j j.is_le)
    (P.chainScales n m).odd_L hV f

end ZeroCouplingSetting

end CoreLean.WilsonLoop
