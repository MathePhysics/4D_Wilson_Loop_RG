module

public import CoreLean.WilsonLoop.Core.LevelBlochPlainSetting
public import CoreLean.WilsonLoop.Core.LevelStepTranslation
public import CoreLean.WilsonLoop.Core.UnitBondGammaTranslation
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.GraphParametrisation

/-!
# The parametrisation covers the kernel of the plain constraint on a Bloch block

Supplement `S-prop:current-terms`(b) solves the plain constraint `M = L Q^{pl}` of the step
`j + 1` by the parametrisation `𝒫` of Core `def:unit-average`(iii) over the star bonds, on the
Bloch blocks of the cosets `𝒪 ≠ ℤp` (`S-sec:symbols`, "Cosets").  This file proves that on a block
`𝒫_O` covers the solutions, `range 𝒫_O = ker M_O`, at a gauge field invariant under the
translations `T_p` whose average at the level is real (`range_levelBlochPlainParametrisation`).

The parametrisation is `C B̃ = B̃ - h L Q̃ B̃`, the projection `C` of the data of the level after
the inclusion of the star bonds; at a gauge field invariant under the translations, the data of the
level are invariant (`IsTopTranslationInvariant.isInvariant_levelUnitData`) and `C` commutes with
them (`UnitFormData.bondProj_commute_bondTranslationRep`), so that `𝒫` commutes with `T_p`
(`isKerIntertwining_levelPlainParametrisation`).  The block of `M 𝒫 = 0`
(`levelPlainStep_comp_levelPlainParametrisation`) is then `M_O 𝒫_O = 0`
(`levelBlochPlainStep_comp_levelBlochPlainParametrisation`).  The rest is linear algebra on the
block (`LinearMap.range_eq_ker_of_injective_comp`): `ι_Oᵀ 𝒫_O = 1`, the kernel of `ι_Oᵀ` is the
range of `k_O` by the splitting `ι_O ι_Oᵀ + k_O k_Oᵀ = 1`, and `M_O k_O = L e_O (L q)_O` is
injective, the block `(L q)_O` being invertible where `L q` is (`isUnit_levelBlochCentralMap`).

## Main statements

* `ZeroCouplingSetting.isKerIntertwining_levelPlainParametrisation`: `𝒫` commutes with `T_p`.
* `ZeroCouplingSetting.levelBlochPlainStep_comp_levelBlochPlainParametrisation`: `M_O 𝒫_O = 0`.
* `ZeroCouplingSetting.isUnit_levelBlochCentralMap`: `(L q)_O` is invertible.
* `ZeroCouplingSetting.range_levelBlochPlainParametrisation`: `range 𝒫_O = ker M_O`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("Cosets").
* Core `def:unit-average`(ii), (iii), `lem:permuted-grid-maps`.
-/

@[expose] public section

open Finset Function Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}
  {ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}

/-- **The parametrisation `𝒫` commutes with the translations `T_p`** (Supplement `S-sec:symbols`,
"Cosets"; Core `lem:permuted-grid-maps`) at a gauge field with values in `G` invariant under them:
the data of the level are invariant (`IsTopTranslationInvariant.isInvariant_levelUnitData`), so
that the projection `C` of the data commutes with the translations of the fine lattice
(`UnitFormData.bondProj_commute_bondTranslationRep`); the inclusion of the star bonds and the
transport to `T^{(j)}` commute with them as for `ι` (`isIntertwiningMap_levelStarInclusion`). -/
theorem isKerIntertwining_levelPlainParametrisation {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U) (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y) :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
      (P.levelPlainParametrisation n m j hj U) := by
  have hC : (P.levelFineBondRep n m j).IsKerIntertwining (P.levelFineBondRep n m j) ψ₀
      ((P.levelUnitData n m j hj U).bondProj G.lieInput_of_compactSpace) :=
    isKerIntertwining_iff_commute.2 fun y hy ↦
      UnitFormData.bondProj_commute_bondTranslationRep (P.isTranslationInvariant_levelSets n m j hj)
        (P.chainScales n m).odd_L ((hU y hy).isInvariant_levelUnitData hj hUG) _ rfl
  refine IsIntertwiningMap.comp ((isIntertwiningMap_castForm1L2 _ _ fun a ↦ ?_).comp_monoidHom _)
    (IsIntertwiningMap.comp hC ((isIntertwiningMap_iff_comp.2 fun g ↦ ?_).comp_monoidHom _))
  · rw [← P.cast_towerTranslationHom hj a, Site.cast_cast, Site.cast_rfl]
  · let := (P.levelSets n m j hj).starAddAction (P.isTranslationInvariant_levelSets n m j hj)
      (P.levelTranslationHom n m j)
    let := bondAddAction (P.levelFineSiteHom n m j)
    exact LieSpace.extendL2_comp_translationL2 _ Subtype.val_injective
      (fun _ _ ↦ Prod.ext rfl (add_comm _ _)) g

variable (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
  AddSubgroup.zmultiples ψ₀))

/-- **`M_O 𝒫_O = 0`: the parametrisation solves the plain constraint on the block** (Core
`def:unit-average`(iii); Supplement `S-prop:current-terms`(b), on the blocks of `S-sec:symbols`,
"Cosets"): at a gauge field with values in `G` invariant under the translations `T_p`, whose
average at the level is real and invertible.  `𝒫` commutes with `T_p`
(`isKerIntertwining_levelPlainParametrisation`), so that the block of `M 𝒫 = 0`
(`levelPlainStep_comp_levelPlainParametrisation`) is the composite of the blocks. -/
theorem levelBlochPlainStep_comp_levelBlochPlainParametrisation
    {U : Config N (P.chainScales n m).size} (hUG : LatticeKappa.IsGField G U)
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse) :
    P.levelBlochPlainStep n m j hj ψ₀ O U ∘ₗ P.levelBlochPlainParametrisation n m j hj ψ₀ O U =
      0 := by
  rw [levelBlochPlainStep, levelBlochPlainParametrisation,
    ← (isKerIntertwining_levelPlainParametrisation hUG hU).blochBlockMap_comp,
    levelPlainStep_comp_levelPlainParametrisation _ _ _ _ _ hV, blochBlockMap_zero]

/-- **The block `(L q)_O` of the map of the central bonds is invertible** at a gauge field with
values in `G` invariant under the translations `T_p`, whose average at the level is real and
invertible: `L q` is invertible (`IsRealUnitAverage.isUnit_centralMap`) and commutes with `T_p`
(`UnitFormData.isKerIntertwining_centralMap`), so its blocks are invertible
(`Representation.IsKerIntertwining.isUnit_blochBlockMap`). -/
theorem isUnit_levelBlochCentralMap {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U) (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse) :
    IsUnit (blochBlockMap (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j))
      (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)) ψ₀
      ((P.levelUnitData n m j hj U).centralMap G.lieInput_of_compactSpace) O) :=
  (UnitFormData.isKerIntertwining_centralMap (hS := P.isTranslationInvariant_levelSets n m j hj)
    (φ := P.levelTranslationHom n m j) P.isLogRadius
    (isGField_config_torusUnitData _ P.isLogRadius hUG) (P.chainScales n m).odd_L
    fun y hy ↦ (hU y hy).isInvariant_levelUnitData hj hUG).isUnit_blochBlockMap
      (hV.isUnit_centralMap _) O

/-- **The parametrisation covers the kernel of the plain constraint on the block** (Core
`def:unit-average`(iii): `C` maps the functions on the star bonds onto the solutions of the linear
constraint; Supplement `S-prop:current-terms`(b), on the blocks of `S-sec:symbols`, "Cosets"): at a
gauge field with values in `G` invariant under the translations `T_p`, whose average at the level
is real and invertible, `range 𝒫_O = ker M_O`.

`M_O 𝒫_O = 0` (`levelBlochPlainStep_comp_levelBlochPlainParametrisation`) and `ι_Oᵀ 𝒫_O = 1`
(`adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation`); the kernel of `ι_Oᵀ` is the
range of `k_O` (`ι_O ι_Oᵀ + k_O k_Oᵀ = 1`,
`levelBlochStarInclusion_comp_adjoint_add_levelBlochCentralInclusion_comp_adjoint`), on which
`M_O k_O = L e_O (L q)_O` (`levelBlochPlainStep_comp_levelBlochCentralInclusion`) is injective
(`isUnit_levelBlochCentralMap`; `LinearMap.range_eq_ker_of_injective_comp`). -/
theorem range_levelBlochPlainParametrisation {U : Config N (P.chainScales n m).size}
    (hUG : LatticeKappa.IsGField G U) (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse) :
    LinearMap.range (P.levelBlochPlainParametrisation n m j hj ψ₀ O U) =
      LinearMap.ker (P.levelBlochPlainStep n m j hj ψ₀ O U) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.chainScales n m).odd_L.pos.ne'
  refine LinearMap.range_eq_ker_of_injective_comp
    (P.adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation n m j hj ψ₀ O U)
    (levelBlochPlainStep_comp_levelBlochPlainParametrisation O hUG hU hV)
    (LinearMap.ker_le_range_of_add_comp_eq_id
      (P.levelBlochStarInclusion_comp_adjoint_add_levelBlochCentralInclusion_comp_adjoint
        n m j hj ψ₀ O)) ?_
  rw [P.levelBlochPlainStep_comp_levelBlochCentralInclusion n m j hj ψ₀ O U, LinearMap.coe_smul,
    LinearMap.coe_comp]
  exact (smul_right_injective _ hL).comp
    ((P.levelBlochCoarseBondsEquiv n m j hj ψ₀ O).injective.comp
      ((Module.End.isUnit_iff _).1 (isUnit_levelBlochCentralMap O hUG hU hV)).1)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
