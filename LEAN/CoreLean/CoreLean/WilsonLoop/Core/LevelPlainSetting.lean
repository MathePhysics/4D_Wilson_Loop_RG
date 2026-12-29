module

public import CoreLean.WilsonLoop.Core.LevelBlochParametrisation
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.LevelFaddeevPopov
public import CoreLean.WilsonLoop.Core.LevelOperatorsCast
public import CoreLean.WilsonLoop.Core.UnitPlainSetting
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TranslationL2Congr
public import CoreLean.WilsonLoop.GaugeGroup.LieL2Translation

/-!
# The plain setting of the step `j + 1` on the levels of the chain

Supplement `S-prop:current-terms`(b) proves the constancy of the Jacobian of the constraint of the
step `j + 1` in the plain setting `(D̄_j, Δ_j, L Q^{pl}, restriction, D̄_{j+1})`, in which the
constraint is solved by the parametrisation `𝒫` of Core `def:unit-average`(iii) over the star
bonds, a graph over them whose central bonds are solved by `L q`, and the residual gauge
directions are the axial ones, fixed by the gauge-fixing map of the unit lattice.  On the torus
`𝕋_m` of the chain for the step `n + 1`, this file reads the maps of this setting on the `ℓ²` forms
of the levels `T^{(j)}` and `T^{(j+1)}` of upstream's tower, on which the operators of the levels
(`chainLevelGaugeAction`, `chainLevelStep`) live, through the transports of the unit lattice of the
level (`levelUnitForm1L2`, `levelUnitL2`) and of its block lattice (`levelCoarseForm1L2`,
`levelCoarseL2`):

* the plain constraint `M = L Q^{pl}` of the step (`levelPlainStep`), `L` times the constraint
  `L Q̃` of the unit lattice (`UnitFormData.unitConstraintL2`), in the normalisation `L² Q` of the
  steps `Q̃_j` (`levelStepAt`);
* the restriction `P'` of the gauge parameters to the sites of `T^{(j+1)}` (`levelRestriction`);
* the inclusions `ι`, `k` of the star bonds and of the central bonds (`levelStarInclusion`,
  `levelCentralInclusion`), the relabelling `e` of the central bonds as the bonds of `T^{(j+1)}`
  (`levelCoarseBondsEquiv`), and the parametrisation `𝒫` (`levelPlainParametrisation`);
* the axial gauge fixing `A` (`levelAxialGaugeFixing`): the gauge-fixing map of the level
  (`levelGaugeFixingMap`), with its values on the pairs `(y, x)` read as a gauge parameter which
  vanishes at the centres (`axialExtendL2`).

The algebraic identities of the setting hold on the whole torus: `ι ⊕ k` is an orthogonal
splitting (`adjoint_levelStarInclusion_comp_levelStarInclusion`,
`adjoint_levelCentralInclusion_comp_levelCentralInclusion`,
`levelStarInclusion_comp_adjoint_add_levelCentralInclusion_comp_adjoint`), `𝒫` is a graph over
`ι` (`adjoint_levelStarInclusion_comp_levelPlainParametrisation`), `P' P'ᵀ = 1`
(`levelRestriction_comp_adjoint`), the solved block of the constraint is `L q`
(`levelPlainStep_comp_levelCentralInclusion`), and the values of the axial gauge fixing vanish at
the sites of `T^{(j+1)}` (`levelRestriction_comp_levelAxialGaugeFixing`).  At a configuration
whose data of the level are block-regular, the axial gauge fixing is `L^{-j}` times an isometry on
the gauge parameters which vanish at the sites of `T^{(j+1)}`, `|A D̄_j ω| = L^{-j} |ω|`
(`norm_levelAxialGaugeFixing_chainLevelGaugeAction`; "the axial slice has the Faddeev–Popov
determinant one").  The maps which do not
depend on the field commute with the translations of the top lattice
(`isIntertwiningMap_levelStarInclusion`, …), and the axial gauge fixing does at a configuration
invariant under them (`isKerIntertwining_levelAxialGaugeFixing`).

## Main definitions

* `ZeroCouplingSetting.levelCoarseForm1L2`, `ZeroCouplingSetting.levelCoarseL2`: the transports of
  the forms of the block lattice of the level `j` to the lattice `T^{(j+1)}` of the tower.
* `ZeroCouplingSetting.levelCoarseBondsEquiv`: the relabelling `e` of the bonds `𝖼(𝕋)`.
* `ZeroCouplingSetting.levelPlainStep`, `ZeroCouplingSetting.levelRestriction`,
  `ZeroCouplingSetting.levelStarInclusion`, `ZeroCouplingSetting.levelCentralInclusion`,
  `ZeroCouplingSetting.levelPlainParametrisation`, `ZeroCouplingSetting.levelAxialGaugeFixing`:
  `M`, `P'`, `ι`, `k`, `𝒫`, `A`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:linear-setting`, `S-sec:symbols`
  ("Cosets").
* Core `def:unit-average`, `prop:relative-average`, `def:coordinate-setting`,
  `eq:unit-gauge-fixing`.
-/

@[expose] public section

open Finset Function Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) (n m j : ℕ) (hj : j ≤ n)

/-! ### The transports of the block lattice of a level -/

/-- **The `𝔤`-valued `ℓ²` `1`-forms of the block lattice of the level `j` as those of `T^{(j+1)}`**:
the linear isometry `LieSpace.castForm1L2` along `levelSize_eq_cellNum`. -/
abbrev levelCoarseForm1L2 :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)))
      ≃ₗᵢ[ℝ] LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  LieSpace.castForm1L2 _ (P.levelSize_eq_cellNum (Nat.succ_le_succ hj)).symm

/-- **The `𝔤`-valued `ℓ²` `0`-forms of the block lattice of the level `j` as those of `T^{(j+1)}`**:
the linear isometry `LieSpace.castL2` along `levelSize_eq_cellNum`. -/
abbrev levelCoarseL2 :
    LieSpace.L2 G.lieInput_of_compactSpace (Site ((P.chainScales n m).cellNum (j + 1))) ≃ₗᵢ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m (j + 1))) :=
  LieSpace.castL2 _ (P.levelSize_eq_cellNum (Nat.succ_le_succ hj)).symm

/-- **The relabelling `e` of the bonds `𝖼(𝕋)` of the step as the bonds of `T^{(j+1)}`**
(Supplement `S-prop:current-terms`(b)): the bonds `𝖼(𝕋)` are all the bonds of the block lattice
(`coarse_levelSets`), which is `T^{(j+1)}` (`levelCoarseForm1L2`); a linear isometry. -/
def levelCoarseBondsEquiv :
    LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).coarse ≃ₗᵢ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ (LieSpace G.lieInput_of_compactSpace)
    (Equiv.subtypeUnivEquiv fun c ↦ by
      rw [coarse_levelSets]
      exact mem_univ c)).trans (P.levelCoarseForm1L2 n m j hj)

/-! ### The maps of the plain setting -/

/-- **The plain constraint `M = L Q^{pl}` of the step `j + 1`** at `U` (Supplement
`S-prop:current-terms`(b), §2.1: the plain linear setting; Core `def:unit-average`(i),
`def:relative-average`(iii)): `L` times the constraint `L Q̃ = L Q^{pl}(V^{(j)})` of the unit
lattice of the level (`UnitFormData.unitConstraintL2`), the bonds `𝖼(𝕋)` read as those of
`T^{(j+1)}` (`levelCoarseBondsEquiv`).  The factor `L` puts it in the normalisation `L² Q` of the
steps `Q̃_j` of the levels (`levelStepAt`), so that `Q̃_j - M` is a coarse gauge direction
(Core `prop:relative-average`(iii), `Q^{pl} = Q - D̄ Λ`). -/
def levelPlainStep (U : Config N (P.chainScales n m).size) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m (j + 1))) :=
  (L : ℝ) •
    ((P.levelCoarseBondsEquiv n m j hj).toLinearEquiv.toLinearMap ∘ₗ
      (P.levelUnitData n m j hj U).unitConstraintL2 G.lieInput_of_compactSpace ∘ₗ
        (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap)

/-- **The restriction `P'` of the gauge parameters of `T^{(j)}` to the sites of `T^{(j+1)}`**
(Supplement `S-eq:linear-setting`: "`P` the restriction to the sites of the level `k`, which are
fine sites because the lattices are nested"): on the unit lattice of the level, the value at the
centre `L y` of the block of `y` (`LieSpace.funLeftL2` along `scaleSite`). -/
def levelRestriction :
    LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m (j + 1))) :=
  (P.levelCoarseL2 n m j hj).toLinearEquiv.toLinearMap ∘ₗ
    LieSpace.funLeftL2 _ (scaleSite (P.chainScales n m).L) ∘ₗ
      (P.levelUnitL2 n m j hj).symm.toLinearEquiv.toLinearMap

/-- **The inclusion `ι` of the star bonds `𝖻^*(𝕋)`** into the `1`-forms of `T^{(j)}` (Supplement
`S-prop:current-terms`(b)): the extension by zero (`LieSpace.extendL2`), read on `T^{(j)}`. -/
def levelStarInclusion :
    LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap ∘ₗ
    LieSpace.extendL2 _ ((↑) : (P.levelSets n m j hj).starBonds → _)

/-- **The inclusion `k` of the central bonds** into the `1`-forms of `T^{(j)}` (Core
`def:coordinate-setting`; Supplement `S-prop:current-terms`(b)): a function on the bonds `𝖼(𝕋)`
put at their central bonds `b_0(c)` (`unitCentralBond`), extended by zero, read on `T^{(j)}`. -/
def levelCentralInclusion :
    LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).coarse →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap ∘ₗ
    LieSpace.extendL2 _ fun c : (P.levelSets n m j hj).coarse ↦
      unitCentralBond (P.chainScales n m).L c.1

/-- **The parametrisation `𝒫` of the constraint by the star bonds** at `U` (Core
`def:unit-average`(iii); Supplement `S-prop:current-terms`(b)): the map `C B̃ = B̃ - h L Q̃ B̃` of
the data of the level (`lieFormProj`), read on `T^{(j)}`. -/
def levelPlainParametrisation (U : Config N (P.chainScales n m).size) :
    LieSpace.L2 G.lieInput_of_compactSpace (P.levelSets n m j hj).starBonds →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) :=
  (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap ∘ₗ
    lieFormProj G.lieInput_of_compactSpace (P.levelUnitData n m j hj U).proj
      (P.levelSets n m j hj).starBonds

/-- **The axial gauge fixing `A` of the level `j`** at `U` (Supplement `S-prop:current-terms`(b):
"the gauge directions of `Δ_k` are the `ω` which vanish at the sites of `T^{(k+1)}` … the axial
slice"; Core `eq:unit-gauge-fixing`): the gauge-fixing map of the level (`levelGaugeFixingMap`),
whose values on the pairs `(y, x)`, `x ≠ 0` a point of the block of `y`, are read as the gauge
parameter of `T^{(j)}` with these values at `L y + x` and `0` at the centres (`axialExtendL2`).
Its values are the gauge parameters which vanish at the sites of `T^{(j+1)}`, the kernel of the
restriction `levelRestriction`. -/
def levelAxialGaugeFixing (U : Config N (P.chainScales n m).size) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  (P.levelUnitL2 n m j hj).toLinearEquiv.toLinearMap ∘ₗ
    axialExtendL2 G.lieInput_of_compactSpace (P.chainScales n m).L univ ∘ₗ
      P.levelGaugeFixingMap hj U

/-! ### The algebraic identities of the plain setting -/

/-- The central bonds of different bonds of the block lattice are different
(`unitCentralBond_injective`). -/
theorem injective_unitCentralBond_levelSets :
    Injective fun c : (P.levelSets n m j hj).coarse ↦ unitCentralBond (P.chainScales n m).L c.1 :=
  fun _ _ h ↦ Subtype.ext (unitCentralBond_injective (P.chainScales n m).odd_L h)

/-- The centres of the blocks of different sites are different (`scaleSite_injective`). -/
theorem injective_scaleSite_levelFineSize :
    Injective (scaleSite (P.chainScales n m).L :
      Site ((P.chainScales n m).cellNum (j + 1)) → Site (P.levelFineSize n m j)) :=
  scaleSite_injective (P.chainScales n m).odd_L.pos

/-- **`ιᵀ` is the restriction to the star bonds** (`LieSpace.adjoint_extendL2`). -/
theorem adjoint_levelStarInclusion :
    (P.levelStarInclusion n m j hj).adjoint =
      LieSpace.funLeftL2 _ ((↑) : (P.levelSets n m j hj).starBonds → _) ∘ₗ
        (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap := by
  rw [levelStarInclusion, LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    LieSpace.adjoint_extendL2 Subtype.val_injective]

/-- **`kᵀ` is the restriction to the central bonds** (`LieSpace.adjoint_extendL2`). -/
theorem adjoint_levelCentralInclusion :
    (P.levelCentralInclusion n m j hj).adjoint =
      LieSpace.funLeftL2 _ (fun c : (P.levelSets n m j hj).coarse ↦
          unitCentralBond (P.chainScales n m).L c.1) ∘ₗ
        (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap := by
  rw [levelCentralInclusion, LinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    LieSpace.adjoint_extendL2 (P.injective_unitCentralBond_levelSets n m j hj)]

/-- **`P'ᵀ` is the extension by zero from the sites of `T^{(j+1)}`** (Supplement
`S-sec:symbols`, "Cosets": "`Pᵀ` is extension by zero"; `LieSpace.adjoint_extendL2`). -/
theorem adjoint_levelRestriction :
    (P.levelRestriction n m j hj).adjoint =
      (P.levelUnitL2 n m j hj).toLinearEquiv.toLinearMap ∘ₗ
        LieSpace.extendL2 _ (scaleSite (P.chainScales n m).L) ∘ₗ
          (P.levelCoarseL2 n m j hj).symm.toLinearEquiv.toLinearMap := by
  rw [levelRestriction, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm,
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, LinearIsometryEquiv.symm_symm,
    ← LieSpace.adjoint_extendL2 (P.injective_scaleSite_levelFineSize n m j),
    LinearMap.adjoint_adjoint, LinearMap.comp_assoc]

/-- **`ιᵀ ι = 1`**: the inclusion of the star bonds is an isometric embedding
(`LieSpace.funLeftL2_comp_extendL2`). -/
theorem adjoint_levelStarInclusion_comp_levelStarInclusion :
    (P.levelStarInclusion n m j hj).adjoint ∘ₗ P.levelStarInclusion n m j hj = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rw [adjoint_levelStarInclusion]
    exact (congrArg (LieSpace.funLeftL2 _ _)
      ((P.levelUnitForm1L2 n m j hj).symm_apply_apply _)).trans
      (LinearMap.congr_fun (LieSpace.funLeftL2_comp_extendL2 G.lieInput_of_compactSpace
        Subtype.val_injective) x)

/-- **`kᵀ k = 1`**: the inclusion of the central bonds is an isometric embedding. -/
theorem adjoint_levelCentralInclusion_comp_levelCentralInclusion :
    (P.levelCentralInclusion n m j hj).adjoint ∘ₗ P.levelCentralInclusion n m j hj =
      LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rw [adjoint_levelCentralInclusion]
    exact (congrArg (LieSpace.funLeftL2 _ _)
      ((P.levelUnitForm1L2 n m j hj).symm_apply_apply _)).trans
      (LinearMap.congr_fun (LieSpace.funLeftL2_comp_extendL2 G.lieInput_of_compactSpace
        (P.injective_unitCentralBond_levelSets n m j hj)) x)

/-- **`ιιᵀ + kkᵀ = 1`**: the star bonds and the central bonds split the `1`-forms of `T^{(j)}`
orthogonally, `𝖻(𝕋)` being all the bonds (`CoordinateSets.isCompl_range_starBonds_unitCentralBond`,
`LieSpace.extendL2_comp_funLeftL2_add_extendL2_comp_funLeftL2`). -/
theorem levelStarInclusion_comp_adjoint_add_levelCentralInclusion_comp_adjoint :
    P.levelStarInclusion n m j hj ∘ₗ (P.levelStarInclusion n m j hj).adjoint +
        P.levelCentralInclusion n m j hj ∘ₗ (P.levelCentralInclusion n m j hj).adjoint =
      LinearMap.id := by
  have hf : (P.levelSets n m j hj).fine = univ :=
    fine_torusUnitData G.lieInput_of_compactSpace (S := P.chainScales n m) (e := P.e)
      (he := Scales.le_mT_torusChain) (R := P.R) (r := P.r) (n := j) (hn := Nat.succ_le_succ hj) 1
  have h := LieSpace.extendL2_comp_funLeftL2_add_extendL2_comp_funLeftL2
    G.lieInput_of_compactSpace (CoordinateSets.isCompl_range_starBonds_unitCentralBond hf)
  refine LinearMap.ext fun x ↦ ?_
  rw [adjoint_levelStarInclusion, adjoint_levelCentralInclusion]
  have hx := LinearMap.congr_fun h ((P.levelUnitForm1L2 n m j hj).symm x)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hx
  exact ((map_add (P.levelUnitForm1L2 n m j hj) _ _).symm.trans
    (congrArg (P.levelUnitForm1L2 n m j hj) hx)).trans
    ((P.levelUnitForm1L2 n m j hj).apply_symm_apply x)

/-- **`ιᵀ 𝒫 = 1`**: the parametrisation is a graph over the star bonds (Core
`def:unit-average`(iii), `UnitFormData.funLeftL2_starBonds_comp_lieFormProj`). -/
theorem adjoint_levelStarInclusion_comp_levelPlainParametrisation
    (U : Config N (P.chainScales n m).size) :
    (P.levelStarInclusion n m j hj).adjoint ∘ₗ P.levelPlainParametrisation n m j hj U =
      LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rw [adjoint_levelStarInclusion]
    exact (congrArg (LieSpace.funLeftL2 _ _)
      ((P.levelUnitForm1L2 n m j hj).symm_apply_apply _)).trans
      (LinearMap.congr_fun (P.levelUnitData n m j hj U).funLeftL2_starBonds_comp_lieFormProj x)

/-- **`P' P'ᵀ = 1`** (Supplement `S-sec:symbols`, "Cosets": "`Pᵀ` is extension by zero … and
`P Pᵀ = 1`"; `LieSpace.funLeftL2_comp_extendL2`). -/
theorem levelRestriction_comp_adjoint :
    P.levelRestriction n m j hj ∘ₗ (P.levelRestriction n m j hj).adjoint = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    have h := LinearMap.congr_fun (LieSpace.funLeftL2_comp_extendL2 G.lieInput_of_compactSpace
      (P.injective_scaleSite_levelFineSize n m j)) ((P.levelCoarseL2 n m j hj).symm x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [adjoint_levelRestriction]
    exact (congrArg (P.levelCoarseL2 n m j hj) ((congrArg (LieSpace.funLeftL2 _ _)
      ((P.levelUnitL2 n m j hj).symm_apply_apply _)).trans h)).trans
      ((P.levelCoarseL2 n m j hj).apply_symm_apply x)

/-- **The values of the axial gauge fixing vanish at the sites of `T^{(j+1)}`**: `P' A = 0`
(`funLeftL2_scaleSite_comp_axialExtendL2`). -/
theorem levelRestriction_comp_levelAxialGaugeFixing (U : Config N (P.chainScales n m).size) :
    P.levelRestriction n m j hj ∘ₗ P.levelAxialGaugeFixing n m j hj U = 0 := by
  refine LinearMap.ext fun B ↦ ?_
  change P.levelCoarseL2 n m j hj (LieSpace.funLeftL2 _ (scaleSite (P.chainScales n m).L)
    ((P.levelUnitL2 n m j hj).symm (P.levelUnitL2 n m j hj (axialExtendL2 _ _ univ
      (P.levelGaugeFixingMap hj U B))))) = 0
  rw [LinearIsometryEquiv.symm_apply_apply, ← LinearMap.comp_apply (LieSpace.funLeftL2 _ _),
    funLeftL2_scaleSite_comp_axialExtendL2 _ (P.chainScales n m).odd_L, LinearMap.zero_apply,
    map_zero]

/-- **The kernel of the restriction**: `P' ω = 0` iff `ω`, read on the unit lattice of the level,
vanishes at the centres `L y` of the blocks. -/
theorem levelRestriction_eq_zero_iff
    {ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))} :
    P.levelRestriction n m j hj ω = 0 ↔
      LieSpace.funLeftL2 _ (scaleSite (P.chainScales n m).L)
        ((P.levelUnitL2 n m j hj).symm ω) = 0 :=
  (P.levelCoarseL2 n m j hj).map_eq_zero_iff

/-- **The axial gauge fixing is `L^{-j}` times an isometry on the residual gauge parameters**
(Supplement `S-prop:current-terms`(b): "the axial slice has the Faddeev–Popov determinant one"):
at a configuration whose data of the level `j` are block-regular, `|A D̄_j ω| = L^{-j} |ω|` for
the gauge parameters `ω` of `T^{(j)}` which vanish at the sites of `T^{(j+1)}`, `L^j` the
spacing of the level (`levelGaugeFixingMap_chainLevelGaugeAction`,
`norm_axialExtendL2_unitGaugeFixingMap_covariantDerivative`). -/
theorem norm_levelAxialGaugeFixing_chainLevelGaugeAction {U : Config N (P.chainScales n m).size}
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    {ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))}
    (hω : P.levelRestriction n m j hj ω = 0) :
    ‖P.levelAxialGaugeFixing n m j hj U (P.chainLevelGaugeAction n m U j ω)‖ =
      ((L : ℝ) ^ j)⁻¹ * ‖ω‖ := by
  change ‖P.levelUnitL2 n m j hj (axialExtendL2 _ _ univ
    (P.levelGaugeFixingMap hj U (P.chainLevelGaugeAction n m U j ω)))‖ = _
  rw [LinearIsometryEquiv.norm_map, levelGaugeFixingMap_chainLevelGaugeAction,
    norm_axialExtendL2_unitGaugeFixingMap_covariantDerivative _ (P.chainScales n m).odd_L hV _
      ((P.levelRestriction_eq_zero_iff n m j hj).1 hω),
    LinearIsometryEquiv.norm_map, abs_of_nonneg (by positivity)]

/-- `M` at a `1`-form: `L` times the constraint of the unit lattice, relabelled. -/
theorem levelPlainStep_apply (U : Config N (P.chainScales n m).size)
    (x : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j))) :
    P.levelPlainStep n m j hj U x = (L : ℝ) •
      P.levelCoarseBondsEquiv n m j hj ((P.levelUnitData n m j hj U).unitConstraintL2
        G.lieInput_of_compactSpace ((P.levelUnitForm1L2 n m j hj).symm x)) :=
  rfl

/-- **The solved block of the plain constraint is `L q`** (Core `def:unit-average`(ii); Supplement
`S-prop:current-terms`(b)): `M k = L • e (L q)`, the central bond of `c` entering the average of
`c` alone (`UnitFormData.unitConstraintL2_extendL2_unitCentralBond`). -/
theorem levelPlainStep_comp_levelCentralInclusion (U : Config N (P.chainScales n m).size) :
    P.levelPlainStep n m j hj U ∘ₗ P.levelCentralInclusion n m j hj =
      (L : ℝ) • ((P.levelCoarseBondsEquiv n m j hj).toLinearEquiv.toLinearMap ∘ₗ
        (P.levelUnitData n m j hj U).centralMap G.lieInput_of_compactSpace) :=
  LinearMap.ext fun ν ↦ by
    rw [LinearMap.comp_apply, levelPlainStep_apply, levelCentralInclusion, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply]
    exact congrArg _ (congrArg _
      ((P.levelUnitData n m j hj U).unitConstraintL2_extendL2_unitCentralBond
        (P.chainScales n m).odd_L
        ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)) ν))

/-- **`M 𝒫 = 0`**: the parametrisation solves the plain constraint (Core `def:unit-average`(iii),
`UnitFormData.unitConstraintL2_lieFormProj`), at a configuration whose average at the level is
real and invertible. -/
theorem levelPlainStep_comp_levelPlainParametrisation {U : Config N (P.chainScales n m).size}
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse) :
    P.levelPlainStep n m j hj U ∘ₗ P.levelPlainParametrisation n m j hj U = 0 :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, levelPlainStep_apply, levelPlainParametrisation,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply, LinearMap.zero_apply]
    have h := (P.levelUnitData n m j hj U).unitConstraintL2_lieFormProj
      (hG := G.lieInput_of_compactSpace) (P.chainScales n m).odd_L
      ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)) hV x
    exact (congrArg _ (congrArg _ h)).trans (smul_eq_zero_of_right _ (map_zero _))

/-! ### The translations of the top lattice -/

/-- **`ι` commutes with the translations of the top lattice**: from the translations of the star
bonds by `L ψ_{j+1}` to those of the bonds of `T^{(j)}` by `ψ_j`
(`LieSpace.extendL2_comp_translationL2`, `cast_towerTranslationHom`). -/
theorem isIntertwiningMap_levelStarInclusion :
    ((P.levelSets n m j hj).starRep (P.isTranslationInvariant_levelSets n m j hj)
        (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).IsIntertwiningMap
      (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (P.levelStarInclusion n m j hj) := by
  refine IsIntertwiningMap.comp (σ := P.levelFineBondRep n m j)
    (isIntertwiningMap_castForm1L2 _ _ fun a ↦ ?_)
    (isIntertwiningMap_iff_comp.2 fun g ↦ ?_)
  · rw [← P.cast_towerTranslationHom hj a, Site.cast_cast, Site.cast_rfl]
  · let := (P.levelSets n m j hj).starAddAction (P.isTranslationInvariant_levelSets n m j hj)
      (P.levelTranslationHom n m j)
    let := bondAddAction (P.levelFineSiteHom n m j)
    exact LieSpace.extendL2_comp_translationL2 _ Subtype.val_injective
      (fun _ _ ↦ Prod.ext rfl (add_comm _ _)) g

/-- **`k` commutes with the translations of the top lattice**: the central bond of the translate
of a bond by `ψ_{j+1}` is the translate of its central bond by `L ψ_{j+1}`
(`unitCentralBond_translate`). -/
theorem isIntertwiningMap_levelCentralInclusion :
    ((P.levelSets n m j hj).coarseRep (P.isTranslationInvariant_levelSets n m j hj)
        (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).IsIntertwiningMap
      (bondTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace)
      (P.levelCentralInclusion n m j hj) := by
  refine IsIntertwiningMap.comp (σ := P.levelFineBondRep n m j)
    (isIntertwiningMap_castForm1L2 _ _ fun a ↦ ?_)
    (isIntertwiningMap_iff_comp.2 fun g ↦ ?_)
  · rw [← P.cast_towerTranslationHom hj a, Site.cast_cast, Site.cast_rfl]
  · let := (P.levelSets n m j hj).coarseAddAction (P.isTranslationInvariant_levelSets n m j hj)
      (P.levelTranslationHom n m j)
    let := bondAddAction (P.levelFineSiteHom n m j)
    have hf (h : Site ((P.chainScales n m).cellNum (n + 1)))
        (c : (P.levelSets n m j hj).coarse) :
        unitCentralBond (P.chainScales n m).L (h +ᵥ c).1 =
          h +ᵥ unitCentralBond (P.chainScales n m).L c.1 :=
      (unitCentralBond_translate c.1 (P.levelTranslationHom n m j h)).trans
        (Prod.ext rfl (add_comm _ _))
    exact LieSpace.extendL2_comp_translationL2 _
      (P.injective_unitCentralBond_levelSets n m j hj) hf g

/-- **`e` commutes with the translations of the top lattice**: from the translations of the
bonds `𝖼(𝕋)` by `ψ_{j+1}` to those of the bonds of `T^{(j+1)}`
(`Representation.isIntertwiningMap_translationL2_piLpCongr`, `cast_towerTranslationHom_succ`). -/
theorem isIntertwiningMap_levelCoarseBondsEquiv :
    ((P.levelSets n m j hj).coarseRep (P.isTranslationInvariant_levelSets n m j hj)
        (P.levelTranslationHom n m j) (LieSpace G.lieInput_of_compactSpace)).IsIntertwiningMap
      (bondTranslationRep (P.towerTranslationHom n m (j + 1)) G.lieInput_of_compactSpace)
      (P.levelCoarseBondsEquiv n m j hj).toLinearEquiv.toLinearMap := by
  refine IsIntertwiningMap.comp
    (σ := bondTranslationRep (P.levelTranslationHom n m j) G.lieInput_of_compactSpace)
    (isIntertwiningMap_castForm1L2 _ _ fun a ↦ ?_) ?_
  · rw [← P.cast_towerTranslationHom_succ hj a, Site.cast_cast, Site.cast_rfl]
  · let := (P.levelSets n m j hj).coarseAddAction (P.isTranslationInvariant_levelSets n m j hj)
      (P.levelTranslationHom n m j)
    let := bondAddAction (P.levelTranslationHom n m j)
    refine ⟨fun g f ↦ PiLp.ext fun b ↦ ?_⟩
    exact congrArg f.ofLp (Subtype.ext (Prod.ext rfl (add_comm _ _)))

/-- **`P'` commutes with the translations of the top lattice**: the centres `L y` of the blocks
are moved by `L ψ_{j+1} = ψ_j` (`LieSpace.funLeftL2_comp_translationL2`,
`cast_towerTranslationHom`, `cast_towerTranslationHom_succ`). -/
theorem isIntertwiningMap_levelRestriction :
    (siteTranslationRep (P.towerTranslationHom n m j) G.lieInput_of_compactSpace).IsIntertwiningMap
      (siteTranslationRep (P.towerTranslationHom n m (j + 1)) G.lieInput_of_compactSpace)
      (P.levelRestriction n m j hj) := by
  refine IsIntertwiningMap.comp
    (σ := siteTranslationRep (P.levelTranslationHom n m j) G.lieInput_of_compactSpace)
    (isIntertwiningMap_castL2 _ _ fun a ↦ ?_)
    (IsIntertwiningMap.comp
      (σ := siteTranslationRep (P.levelFineSiteHom n m j) G.lieInput_of_compactSpace)
      (isIntertwiningMap_iff_comp.2 fun g ↦ ?_) ?_)
  · rw [← P.cast_towerTranslationHom_succ hj a, Site.cast_cast, Site.cast_rfl]
  · let := siteAddAction (P.levelTranslationHom n m j)
    let := siteAddAction (P.levelFineSiteHom n m j)
    exact LieSpace.funLeftL2_comp_translationL2 _ (f := scaleSite (P.chainScales n m).L)
      (fun g y ↦ scaleSite_add _ _ _) g
  · rw [LieSpace.castL2_symm]
    exact isIntertwiningMap_castL2 _ _ fun a ↦ (P.cast_towerTranslationHom hj a).symm

/-- **The axial gauge fixing commutes with the translations `T_p`** (Supplement `S-sec:symbols`,
"Cosets") at a configuration invariant under them: the gauge fixing `A` does
(`isKerIntertwining_levelGaugeFixingMap`), the axial parametrisation carries the translations of
the pairs to those of the unit lattice (`isIntertwiningMap_axialExtendL2`), and the transport
`levelUnitL2` carries these to the translations of the level (`isIntertwiningMap_castL2`). -/
theorem isKerIntertwining_levelAxialGaugeFixing {H : Type*} [AddCommGroup H]
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.levelAxialGaugeFixing n m j hj U) := by
  set φ := (P.levelTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype)
  have e (a : Site ((P.chainScales n m).cellNum (n + 1))) := P.cast_towerTranslationHom hj a
  simp only [levelFineSiteHom, AddMonoidHom.comp_apply, scaleSiteHom_apply] at e
  have h₁ := P.isKerIntertwining_levelGaugeFixingMap hU hj
  have h₂ := isIntertwiningMap_axialExtendL2 G.lieInput_of_compactSpace (P.chainScales n m).odd_L
    φ (ys := univ) fun _ _ _ ↦ mem_univ _
  have h₃ := isIntertwiningMap_castL2 G.lieInput_of_compactSpace
    (P.levelSize_eq_L_mul_cellNum n m j hj).symm (φ := (scaleSiteHom _).comp φ)
    (φ' := (P.towerTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype)) fun a ↦ by
      simp only [φ, AddMonoidHom.comp_apply, scaleSiteHom_apply, ← e, Site.cast_symm_cast]
  have h := h₃.comp (h₂.comp h₁)
  rw [← AddMonoidHom.comp_assoc, siteTranslationRep_comp] at h
  exact h

end ZeroCouplingSetting

end CoreLean.WilsonLoop
