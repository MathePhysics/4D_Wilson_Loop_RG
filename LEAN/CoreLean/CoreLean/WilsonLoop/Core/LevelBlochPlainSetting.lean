module

public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.LevelPlainSetting
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockIsometry

/-!
# The plain setting of the step `j + 1` on a Bloch block

Supplement `S-prop:current-terms`(b) works on the Bloch blocks of the cosets `𝒪 ≠ ℤp`
(`S-sec:symbols`, "Cosets").  This file takes the blocks on a coset `O` of the maps of the plain
setting of the step `j + 1` (`LevelPlainSetting`): the plain constraint `M_O`, the restriction
`P'_O`, the inclusions `ι_O`, `k_O` of the star and of the central bonds, the parametrisation `𝒫_O`,
the relabelling `e_O` of the central bonds (an isometry of the blocks, `blochBlockIsometry`) and
the axial gauge fixing `A_O`, with values in the residual gauge parameters `ker P'_O`.

The maps which do not depend on the field commute with the translations of the top lattice
(`isIntertwiningMap_levelStarInclusion`, …), so that the blocks of their composites are the
composites of their blocks (`Representation.IsKerIntertwining.blochBlockMap_comp`,
`Representation.IsKerIntertwining.blochBlockMap_comp_left`), and the identities of the whole torus
hold on the blocks: `ι_O ⊕ k_O` is an orthogonal splitting
(`adjoint_levelBlochStarInclusion_comp_levelBlochStarInclusion`, …), `𝒫_O` is a graph over `ι_O`
(`adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation`),
`P'_O P'_Oᵀ = 1` (`levelBlochRestriction_comp_adjoint`), and the solved block `M_O k_O` is `L` times
the block `(L q)_O` of the map of the central bonds, relabelled by `e_O`
(`levelBlochPlainStep_comp_levelBlochCentralInclusion`).  Where the axial gauge fixing commutes
with the translations, the projection onto `ker P'_O` does not change the values of its block
(`coe_levelBlochAxialGaugeFixing_apply`), and at a configuration whose data of the level are
block-regular, `|A_O D̄_{j,O} ω| = L^{-j} |ω|` on `ker P'_O`
(`norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction`).

## Main definitions

* `ZeroCouplingSetting.levelBlochPlainStep`, `ZeroCouplingSetting.levelBlochRestriction`,
  `ZeroCouplingSetting.levelBlochStarInclusion`, `ZeroCouplingSetting.levelBlochCentralInclusion`,
  `ZeroCouplingSetting.levelBlochPlainParametrisation`,
  `ZeroCouplingSetting.levelBlochCoarseBondsEquiv`,
  `ZeroCouplingSetting.levelBlochAxialGaugeFixing`: `M_O`, `P'_O`, `ι_O`, `k_O`, `𝒫_O`, `e_O`,
  `A_O`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Finset Function Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)
  (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
  (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
    AddSubgroup.zmultiples ψ₀))

/-! ### The translations `T_p` -/

/-- `ι` commutes with the translations `T_p` (`isIntertwiningMap_levelStarInclusion`). -/
theorem isKerIntertwining_levelStarInclusion :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
      (P.levelStarInclusion n m j hj) :=
  (P.isIntertwiningMap_levelStarInclusion n m j hj).comp_monoidHom _

/-- `k` commutes with the translations `T_p` (`isIntertwiningMap_levelCentralInclusion`). -/
theorem isKerIntertwining_levelCentralInclusion :
    (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
      (P.levelCentralInclusion n m j hj) :=
  (P.isIntertwiningMap_levelCentralInclusion n m j hj).comp_monoidHom _

/-- `e` commutes with the translations `T_p` (`isIntertwiningMap_levelCoarseBondsEquiv`). -/
theorem isKerIntertwining_levelCoarseBondsEquiv :
    (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)).IsKerIntertwining
      (bondTranslationRep (P.towerTranslationHom n m (j + 1)) G.lieInput_of_compactSpace) ψ₀
      (P.levelCoarseBondsEquiv n m j hj).toLinearEquiv.toLinearMap :=
  (P.isIntertwiningMap_levelCoarseBondsEquiv n m j hj).comp_monoidHom _

/-- `P'` commutes with the translations `T_p` (`isIntertwiningMap_levelRestriction`). -/
theorem isKerIntertwining_levelRestriction :
    (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace).IsKerIntertwining
      (siteTranslationRep (P.towerTranslationHom n m (j + 1)) G.lieInput_of_compactSpace) ψ₀
      (P.levelRestriction n m j hj) :=
  (P.isIntertwiningMap_levelRestriction n m j hj).comp_monoidHom _

/-! ### The blocks of the maps -/

/-- **The block `M_O` of the plain constraint of the step `j + 1`** at `U` (`levelPlainStep`). -/
abbrev levelBlochPlainStep (U : Config N (P.chainScales n m).size) :
    (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace).blochBlock ψ₀ O
      →ₗ[ℝ] (bondTranslationRep (P.towerTranslationHom n m (j + 1))
        G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap _ _ ψ₀ (P.levelPlainStep n m j hj U) O

/-- **The block `P'_O` of the restriction** of the gauge parameters to the sites of `T^{(j+1)}`
(`levelRestriction`). -/
abbrev levelBlochRestriction :
    (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace).blochBlock ψ₀ O
      →ₗ[ℝ] (siteTranslationRep (P.towerTranslationHom n m (j + 1))
        G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap _ _ ψ₀ (P.levelRestriction n m j hj) O

/-- **The block `ι_O` of the inclusion of the star bonds** (`levelStarInclusion`). -/
abbrev levelBlochStarInclusion :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap _ _ ψ₀ (P.levelStarInclusion n m j hj) O

/-- **The block `k_O` of the inclusion of the central bonds** (`levelCentralInclusion`). -/
abbrev levelBlochCentralInclusion :
    (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap _ _ ψ₀ (P.levelCentralInclusion n m j hj) O

/-- **The block `𝒫_O` of the parametrisation of the plain constraint by the star bonds** at `U`
(`levelPlainParametrisation`). -/
abbrev levelBlochPlainParametrisation (U : Config N (P.chainScales n m).size) :
    (P.levelStarRep n m j hj (P.levelTranslationHom n m j)).blochBlock ψ₀ O →ₗ[ℝ]
      (bondTranslationRep (P.towerTranslationHom n m j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockMap _ _ ψ₀ (P.levelPlainParametrisation n m j hj U) O

/-- **The block `e_O` of the relabelling of the central bonds** as the bonds of `T^{(j+1)}`
(`levelCoarseBondsEquiv`), a linear isometry of the blocks (`blochBlockIsometry`). -/
def levelBlochCoarseBondsEquiv :
    (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)).blochBlock ψ₀ O ≃ₗᵢ[ℝ]
      (bondTranslationRep (P.towerTranslationHom n m (j + 1))
        G.lieInput_of_compactSpace).blochBlock ψ₀ O :=
  blochBlockIsometry (P.levelCoarseBondsEquiv n m j hj)
    (P.isKerIntertwining_levelCoarseBondsEquiv n m j hj ψ₀) O

/-- **The block `A_O` of the axial gauge fixing** at `U` (`levelAxialGaugeFixing`), followed by
the orthogonal projection onto the residual gauge parameters `ker P'_O` of the block
(`Submodule.orthogonalProjectionOnto`).  The values
of the axial gauge fixing vanish at the sites of `T^{(j+1)}`, so that where it commutes with the
translations `T_p` the projection does not change them. -/
abbrev levelBlochAxialGaugeFixing (U : Config N (P.chainScales n m).size) :
    (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace).blochBlock ψ₀ O
      →ₗ[ℝ] LinearMap.ker (P.levelBlochRestriction n m j hj ψ₀ O) :=
  (LinearMap.ker (P.levelBlochRestriction n m j hj ψ₀ O)).orthogonalProjectionOnto.toLinearMap ∘ₗ
    blochBlockMap _ (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      ψ₀ (P.levelAxialGaugeFixing n m j hj U) O

variable {P n m j hj ψ₀ O} in
/-- **Where the axial gauge fixing commutes with the translations `T_p`, the projection onto
`ker P'_O` does not change the values of its block**: at a configuration invariant under `T_p`, the
block of `A` maps into `ker P'_O` (`levelRestriction_comp_levelAxialGaugeFixing`), and `A_O` is the
block of `A`, the restriction of `A` (`Representation.IsKerIntertwining.coe_blochBlockMap_apply`,
`isKerIntertwining_levelAxialGaugeFixing`). -/
theorem coe_levelBlochAxialGaugeFixing_apply {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (x : (bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).blochBlock ψ₀ O) :
    (P.levelBlochAxialGaugeFixing n m j hj ψ₀ O U x : (siteTranslationRep
        (P.towerTranslationHom n m j) G.lieInput_of_compactSpace).blochBlock ψ₀ O) =
      blochBlockMap _ (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
        ψ₀ (P.levelAxialGaugeFixing n m j hj U) O x := by
  have hA : (bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).IsKerIntertwining
        (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.levelAxialGaugeFixing n m j hj U) :=
    P.isKerIntertwining_levelAxialGaugeFixing n m j hj (θ := AddMonoidHom.id _) hU
  have hmem : blochBlockMap _ (siteTranslationRep (P.towerTranslationHom n m j) _) ψ₀
      (P.levelAxialGaugeFixing n m j hj U) O x ∈
        LinearMap.ker (P.levelBlochRestriction n m j hj ψ₀ O) := by
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    rw [(P.isKerIntertwining_levelRestriction n m j hj ψ₀).coe_blochBlockMap_apply,
      hA.coe_blochBlockMap_apply, ← LinearMap.comp_apply,
      levelRestriction_comp_levelAxialGaugeFixing, LinearMap.zero_apply]
    rfl
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)

variable {P n m j hj ψ₀ O} in
/-- **The axial gauge fixing is `L^{-j}` times an isometry on the residual gauge parameters of a
block** (Supplement `S-prop:current-terms`(b), on the blocks of `S-sec:symbols`, "Cosets"): at a
configuration invariant under the translations `T_p` of the kernel of `ψ₀` whose data of the level
`j` are block-regular, `|A_O D̄_{j,O} ω| = L^{-j} |ω|` for `ω ∈ ker P'_O`.  The maps commute with
`T_p` (`isKerIntertwining_chainLevelGaugeAction`, `isKerIntertwining_levelRestriction`), so that
their blocks are their restrictions, and the projection onto `ker P'_O` does not change the block
of `A` (`coe_levelBlochAxialGaugeFixing_apply`); on the whole torus
`|A D̄_j ω| = L^{-j} |ω|` for `P' ω = 0` (`norm_levelAxialGaugeFixing_chainLevelGaugeAction`). -/
theorem norm_levelBlochAxialGaugeFixing_levelBlochGaugeAction
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U y)
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    {ω : (siteTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).blochBlock ψ₀ O}
    (hω : ω ∈ LinearMap.ker (P.levelBlochRestriction n m j hj ψ₀ O)) :
    ‖P.levelBlochAxialGaugeFixing n m j hj ψ₀ O U
        (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) ψ₀ U j O ω)‖ =
      ((L : ℝ) ^ j)⁻¹ * ‖ω‖ := by
  have hD : (siteTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).IsKerIntertwining
        (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.chainLevelGaugeAction n m U j) :=
    P.isKerIntertwining_chainLevelGaugeAction (θ := AddMonoidHom.id _) hU (by omega)
  have hA : (bondTranslationRep (P.towerTranslationHom n m j)
      G.lieInput_of_compactSpace).IsKerIntertwining
        (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace) ψ₀
        (P.levelAxialGaugeFixing n m j hj U) :=
    P.isKerIntertwining_levelAxialGaugeFixing n m j hj (θ := AddMonoidHom.id _) hU
  have hR := P.isKerIntertwining_levelRestriction n m j hj ψ₀
  have hω' : P.levelRestriction n m j hj ω = 0 := by
    rw [← hR.coe_blochBlockMap_apply, LinearMap.mem_ker.1 hω]
    rfl
  calc _ = ‖((P.levelBlochAxialGaugeFixing n m j hj ψ₀ O U
          (P.levelBlochGaugeAction n m (P.towerTranslationHom n m) ψ₀ U j O ω) :
        (siteTranslationRep (P.towerTranslationHom n m j)
          G.lieInput_of_compactSpace).blochBlock ψ₀ O) :
        LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)))‖ := rfl
    _ = ‖P.levelAxialGaugeFixing n m j hj U (P.chainLevelGaugeAction n m U j ω)‖ := by
      rw [coe_levelBlochAxialGaugeFixing_apply hU, hA.coe_blochBlockMap_apply,
        hD.coe_blochBlockMap_apply]
    _ = _ := P.norm_levelAxialGaugeFixing_chainLevelGaugeAction n m j hj hV hω'

/-! ### The identities on the block -/

/-- **`ι_Oᵀ ι_O = 1`** (`adjoint_levelStarInclusion_comp_levelStarInclusion`). -/
theorem adjoint_levelBlochStarInclusion_comp_levelBlochStarInclusion :
    (P.levelBlochStarInclusion n m j hj ψ₀ O).adjoint ∘ₗ P.levelBlochStarInclusion n m j hj ψ₀ O =
      LinearMap.id := by
  rw [adjoint_blochBlockMap,
    ← (P.isKerIntertwining_levelStarInclusion n m j hj ψ₀).blochBlockMap_comp,
    adjoint_levelStarInclusion_comp_levelStarInclusion, blochBlockMap_id]

/-- **`k_Oᵀ k_O = 1`** (`adjoint_levelCentralInclusion_comp_levelCentralInclusion`). -/
theorem adjoint_levelBlochCentralInclusion_comp_levelBlochCentralInclusion :
    (P.levelBlochCentralInclusion n m j hj ψ₀ O).adjoint ∘ₗ
        P.levelBlochCentralInclusion n m j hj ψ₀ O = LinearMap.id := by
  rw [adjoint_blochBlockMap,
    ← (P.isKerIntertwining_levelCentralInclusion n m j hj ψ₀).blochBlockMap_comp,
    adjoint_levelCentralInclusion_comp_levelCentralInclusion, blochBlockMap_id]

/-- **`ι_O ι_Oᵀ + k_O k_Oᵀ = 1`**: the star and the central bonds split the block of the bonds of
`T^{(j)}` orthogonally
(`levelStarInclusion_comp_adjoint_add_levelCentralInclusion_comp_adjoint`). -/
theorem levelBlochStarInclusion_comp_adjoint_add_levelBlochCentralInclusion_comp_adjoint :
    P.levelBlochStarInclusion n m j hj ψ₀ O ∘ₗ (P.levelBlochStarInclusion n m j hj ψ₀ O).adjoint +
        P.levelBlochCentralInclusion n m j hj ψ₀ O ∘ₗ
          (P.levelBlochCentralInclusion n m j hj ψ₀ O).adjoint = LinearMap.id := by
  have hb := isUnitary_bondTranslationRep (φ := P.towerTranslationHom n m j)
    (hG := G.lieInput_of_compactSpace)
  rw [adjoint_blochBlockMap, adjoint_blochBlockMap,
    ← (P.isKerIntertwining_levelStarInclusion n m j hj ψ₀).blochBlockMap_comp_left
      (CoordinateSets.isUnitary_starRep _ _) hb,
    ← (P.isKerIntertwining_levelCentralInclusion n m j hj ψ₀).blochBlockMap_comp_left
      (CoordinateSets.isUnitary_coarseRep _ _) hb,
    ← blochBlockMap_add, levelStarInclusion_comp_adjoint_add_levelCentralInclusion_comp_adjoint,
    blochBlockMap_id]

/-- **`ι_Oᵀ 𝒫_O = 1`**: the parametrisation is a graph over the star bonds on the block
(`adjoint_levelStarInclusion_comp_levelPlainParametrisation`). -/
theorem adjoint_levelBlochStarInclusion_comp_levelBlochPlainParametrisation
    (U : Config N (P.chainScales n m).size) :
    (P.levelBlochStarInclusion n m j hj ψ₀ O).adjoint ∘ₗ
        P.levelBlochPlainParametrisation n m j hj ψ₀ O U = LinearMap.id := by
  rw [adjoint_blochBlockMap, ← ((P.isKerIntertwining_levelStarInclusion n m j hj ψ₀).adjoint
    (CoordinateSets.isUnitary_starRep _ _) isUnitary_bondTranslationRep).blochBlockMap_comp_left
      isUnitary_bondTranslationRep (CoordinateSets.isUnitary_starRep _ _),
    adjoint_levelStarInclusion_comp_levelPlainParametrisation, blochBlockMap_id]

/-- **`P'_O P'_Oᵀ = 1`** (`levelRestriction_comp_adjoint`). -/
theorem levelBlochRestriction_comp_adjoint :
    P.levelBlochRestriction n m j hj ψ₀ O ∘ₗ (P.levelBlochRestriction n m j hj ψ₀ O).adjoint =
      LinearMap.id := by
  rw [adjoint_blochBlockMap, ← (P.isKerIntertwining_levelRestriction n m j hj
    ψ₀).blochBlockMap_comp_left isUnitary_siteTranslationRep isUnitary_siteTranslationRep,
    levelRestriction_comp_adjoint, blochBlockMap_id]

/-- **The solved block of the plain constraint on the block is `L (L q)_O`**, relabelled by `e_O`
(`levelPlainStep_comp_levelCentralInclusion`): `M_O k_O = L • e_O (L q)_O`, `(L q)_O` the block of
the map of the central bonds (`UnitFormData.centralMap`). -/
theorem levelBlochPlainStep_comp_levelBlochCentralInclusion
    (U : Config N (P.chainScales n m).size) :
    P.levelBlochPlainStep n m j hj ψ₀ O U ∘ₗ P.levelBlochCentralInclusion n m j hj ψ₀ O =
      (L : ℝ) •
        ((P.levelBlochCoarseBondsEquiv n m j hj ψ₀ O).toLinearEquiv.toLinearMap ∘ₗ
          blochBlockMap (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j))
            (P.levelCoarseRep n m j hj (P.levelTranslationHom n m j)) ψ₀
            ((P.levelUnitData n m j hj U).centralMap G.lieInput_of_compactSpace) O) := by
  rw [← (P.isKerIntertwining_levelCentralInclusion n m j hj ψ₀).blochBlockMap_comp,
    levelPlainStep_comp_levelCentralInclusion]
  exact (blochBlockMap_smul _ _ _).trans (congrArg _
    ((P.isKerIntertwining_levelCoarseBondsEquiv n m j hj ψ₀).blochBlockMap_comp_left
      (CoordinateSets.isUnitary_coarseRep _ _) isUnitary_bondTranslationRep _ _))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
