module

public import CoreLean.WilsonLoop.Core.BlockRotation
public import CoreLean.WilsonLoop.Core.GaugeFixedParametrisation
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelUnitGaugeAverage
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingMapTranslation
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockKer

/-!
# The Faddeev–Popov determinant of a level does not depend on the field

Supplement `S-prop:current-terms`(b): "the gauge directions of `Δ_k` … shift the linear part
`B̃'(y, x)` … by `-i Ad(V^{(k)}(y, x)) ω(x)`, which is orthogonal at real `V^{(k)}`; so the
Gaussian integral over these directions against `e^{-½ 𝐆^{(2)}}` is a constant, the axial slice
has the Faddeev–Popov determinant one".  (The factor `-i` is a slip of the source, see
`Core/BlockRotation.lean`.)

On the Bloch block `X_𝒪` of a coset `𝒪` of the momentum of the plane wave `ψ₀`, the gauge
fixing `A` of the residual gauge directions `D̄_{j,𝒪} ω`, `ω ∈ ker P̃_{j,𝒪}`, of the level `j` is
the gauge-fixing map of the unit lattice of the level at its configuration `V^{(j)}`
(`unitGaugeFixingMap`), read on the fields of the level (`levelGaugeFixingMap`).  Its
Faddeev–Popov operator `(A D̄_{j,𝒪})ᵀ (A D̄_{j,𝒪})` on `ker P̃_{j,𝒪}` (`faddeevPopovOperator`) has
a determinant which does not depend on the configuration: for two configurations `U`, `U'`
invariant under the translations `T_p = ker ψ₀` whose configurations `V^{(j)}` are regular on the
blocks, the determinants of all the gauge fixings with the norms of `A` on the residual gauge
directions are equal (`det_faddeevPopovOperator_levelBloch_eq`).  So the Faddeev–Popov determinant
of the level (`levelBlochFaddeevPopovDet`) does not depend on the configuration
(`levelBlochFaddeevPopovDet_eq`), and at the fields `U(B)` of the cosets near `B = 0` it is its
value at `B = 0` (`eventually_levelBlochFaddeevPopovDet_windowConfig`).

The block rotation `R_V` of the unit lattice (`blockRotation`), read on the level
(`levelBlockRotation`), commutes with `T_p` (`isKerIntertwining_levelBlockRotation`), so
`R_{V'}⁻¹ R_V` acts on the block; it maps `ker P̃_{j,𝒪}(U)` onto `ker P̃_{j,𝒪}(U')`
(`mem_ker_chainLevelGaugeAverage_iff`, `blockAvg_blockRotation_symm`), isometrically, and carries
the Gram form of the gauge fixing at `U` to that at `U'`
(`norm_unitGaugeFixingMap_covariantDerivative_blockRotation_symm`), so that the Gram determinants
are equal (`LinearMap.det_adjoint_comp_self_eq_of_norm_eq`).

**Status: library content, off the path of `boundAndLimit`.**  The residual gauge directions here
are those of the relative setting, `ker P̃_{j,𝒪}`, on which the gauge fixing of the Core is not an
isometry up to a constant (`norm_unitGaugeFixingMap_covariantDerivative_sq_eq_sum`), whence the
block rotations.  The proof of the open step (b)
(`ZeroCouplingSetting.eventuallyConst_levelBlochConstraintJacobian_windowConfig`) follows the
source in the plain setting instead, whose residual gauge directions are the axial ones, the `ω`
which vanish at the sites of `T^{(j+1)}`, on which `|A D_a ω|² = a⁻² |ω|²`
(`norm_unitGaugeFixingMap_covariantDerivative_sq_of_centre_eq_zero`): its Faddeev–Popov
determinant is a constant without this file.  The first definitions and statements below
(`levelGaugeFixingMap`, `isKerIntertwining_levelGaugeFixingMap`,
`IsTopTranslationInvariant.translate_levelUnitData_config`,
`eventually_isTopTranslationInvariant_windowConfig`) are on the path.

## Main definitions

* `ZeroCouplingSetting.levelGaugeFixingMap`: the gauge-fixing map `A` of the level `j` at `U`, on
  the `1`-forms of the level.
* `ZeroCouplingSetting.levelBlockRotation`: the block rotation `R_V` of the level `j`.
* `ZeroCouplingSetting.levelBlochFaddeevPopovDet`: the Faddeev–Popov determinant of the gauge
  fixing of the level `j` on a block.

## Main statements

* `ZeroCouplingSetting.IsTopTranslationInvariant.translate_levelUnitData_config`: the
  configuration `V^{(j)}` of an invariant configuration is invariant under the translations of
  the block lattice by the translations of the top lattice.
* `ZeroCouplingSetting.isKerIntertwining_levelBlockRotation`: `R_V` commutes with `T_p`.
* `ZeroCouplingSetting.levelBlockRotation_symm_apply_mem_ker`,
  `ZeroCouplingSetting.norm_levelGaugeFixingMap_levelBlockRotation_symm`: `R_{V'}⁻¹ R_V` maps
  `ker P̃_j(U)` into `ker P̃_j(U')` and carries the norms of the gauge fixing at `U` to those at
  `U'`.
* `ZeroCouplingSetting.det_faddeevPopovOperator_levelBloch_eq`: **the Faddeev–Popov determinants
  of the gauge fixing at two invariant regular configurations are equal**, on every block.
* `ZeroCouplingSetting.levelBlochFaddeevPopovDet_eq`: the Faddeev–Popov determinant of a level does
  not depend on the configuration.
* `eventually_isTopTranslationInvariant_windowConfig`: the fields `U(B)` are invariant under
  `T_p` near `B = 0`.
* `eventually_levelBlochFaddeevPopovDet_windowConfig`: at the fields `U(B)` of the
  cosets of `q` near `B = 0` it is its value at `B = 0`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("Cosets").
* Core `eq:block-average`, `eq:unit-gauge-fixing`, `def:unit-form`.
-/

@[expose] public section

open Filter Finset Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}

/-! ### The gauge fixing and the block rotation of a level -/

/-- **The gauge-fixing map `A` of the level `j` at `U`, on the fields of the level** (Core
`eq:unit-gauge-fixing`; Supplement `S-prop:current-terms`(b)): the gauge-fixing map of the unit
lattice of the level at its configuration `V^{(j)}`, at all the sites of the block lattice
(`unitGaugeFixingMap`), read on the `1`-forms of `T^{(j)}` through `levelUnitForm1L2`. -/
abbrev levelGaugeFixingMap (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m j)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace
        (↥(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
          ↥(blockPtsNonCentre (P.chainScales n m).L)) :=
  unitGaugeFixingMap G.lieInput_of_compactSpace (P.chainScales n m).L
      (P.levelUnitData n m j hj U).config univ ∘ₗ
    (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap

/-- **The gauge fixing of the gauge directions of the level** is that of the unit lattice:
`A D̄_j ω` is `A_V D_{L^j, V}` of `ω` read on the unit lattice, `V = V^{(j)}`
(`levelUnitForm1L2_symm_chainLevelGaugeAction`). -/
theorem levelGaugeFixingMap_chainLevelGaugeAction (hj : j ≤ n)
    (U : Config N (P.chainScales n m).size)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    P.levelGaugeFixingMap hj U (P.chainLevelGaugeAction n m U j ω) =
      unitGaugeFixingMap G.lieInput_of_compactSpace (P.chainScales n m).L
        (P.levelUnitData n m j hj U).config univ
        (covariantDerivative G.lieInput_of_compactSpace (((L : ℝ) ^ j : ℝ) : ℂ)
          (P.levelUnitData n m j hj U).config ((P.levelUnitL2 n m j hj).symm ω)) := by
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    levelUnitForm1L2_symm_chainLevelGaugeAction]
  push_cast
  rfl

variable {P} in
/-- **The configuration of the data of a level is invariant under the translations of its block
lattice by the translations of the top lattice which fix `U`**: `V^{(j)} = M^j(U)`, read on the
unit lattice (`levelUnitData_config`), is invariant under `ψ_j a`
(`translate_Mpow_towerTranslationHom`), which is `L` times the translation `ψ a` of `T^{(j+1)}`
(`cast_towerTranslationHom`). -/
theorem IsTopTranslationInvariant.translate_levelUnitData_config (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size} {a : Site ((P.chainScales n m).cellNum (n + 1))}
    (h : P.IsTopTranslationInvariant n m U a) :
    translate (P.levelUnitData n m j hj U).config
        (scaleSite (P.chainScales n m).L (P.levelTranslationHom n m j a)) =
      (P.levelUnitData n m j hj U).config := by
  have e := P.cast_towerTranslationHom hj a
  simp only [levelFineSiteHom, AddMonoidHom.comp_apply, scaleSiteHom_apply] at e
  rw [levelUnitData_config, ← e, ← Config.cast_translate,
    P.translate_Mpow_towerTranslationHom _ _ h (hj.trans n.le_succ)]

/-- **The block rotation `R_V` of the level `j`** (Supplement `S-prop:current-terms`(b)): the
block rotation of the unit lattice of the level at its configuration `V^{(j)}`
(`blockRotation`), read on the gauge parameters of `T^{(j)}` through `levelUnitL2`; a linear
isometry. -/
def levelBlockRotation (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hT : (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L univ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) ≃ₗᵢ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j)) :=
  (P.levelUnitL2 n m j hj).symm.trans
    ((blockRotation G.lieInput_of_compactSpace (P.chainScales n m).odd_L hT).trans
      (P.levelUnitL2 n m j hj))

/-- `R_V` of the level, read on the unit lattice, is `R_V` of the unit lattice. -/
theorem levelUnitL2_symm_levelBlockRotation (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hT : (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L univ)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    (P.levelUnitL2 n m j hj).symm (P.levelBlockRotation hj hT ω) =
      blockRotation G.lieInput_of_compactSpace (P.chainScales n m).odd_L hT
        ((P.levelUnitL2 n m j hj).symm ω) := by
  simp only [levelBlockRotation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- `R_V⁻¹` of the level, read on the unit lattice, is `R_V⁻¹` of the unit lattice. -/
theorem levelUnitL2_symm_levelBlockRotation_symm (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size}
    (hT : (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L univ)
    (ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
    (P.levelUnitL2 n m j hj).symm ((P.levelBlockRotation hj hT).symm ω) =
      (blockRotation G.lieInput_of_compactSpace (P.chainScales n m).odd_L hT).symm
        ((P.levelUnitL2 n m j hj).symm ω) := by
  simp only [levelBlockRotation, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

variable {P} in
/-- **`R_V` of a level commutes with the translations `T_p`** (Supplement `S-sec:symbols`,
"Cosets") at a configuration invariant under them: on the unit lattice the translations of the
level are those of the block lattice, by `L ψ a` (`cast_towerTranslationHom`), which fix `V^{(j)}`
(`IsTopTranslationInvariant.translate_levelUnitData_config`, `isIntertwiningMap_blockRotation`),
and the transports `levelUnitL2` intertwine them (`isIntertwiningMap_castL2`). -/
theorem isKerIntertwining_levelBlockRotation {H : Type*} [AddCommGroup H]
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) (hj : j ≤ n)
    (hT : (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L univ) :
    (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      (P.levelBlockRotation hj hT).toLinearEquiv.toLinearMap := by
  set φ := (P.levelTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype)
  have e (a : Site ((P.chainScales n m).cellNum (n + 1))) := P.cast_towerTranslationHom hj a
  simp only [levelFineSiteHom, AddMonoidHom.comp_apply, scaleSiteHom_apply] at e
  have h₀ := isIntertwiningMap_castL2 G.lieInput_of_compactSpace
    (P.levelSize_eq_L_mul_cellNum n m j hj)
    (φ := (P.towerTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype))
    (φ' := (scaleSiteHom _).comp φ) fun a ↦ (e _).symm
  have h₁ := isIntertwiningMap_blockRotation (hG := G.lieInput_of_compactSpace) φ
    (P.chainScales n m).odd_L hT
    fun g ↦ (hU _ g.2).translate_levelUnitData_config hj
  have h₂ := isIntertwiningMap_castL2 G.lieInput_of_compactSpace
    (P.levelSize_eq_L_mul_cellNum n m j hj).symm (φ := (scaleSiteHom _).comp φ)
    (φ' := (P.towerTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype)) fun a ↦ by
      simp only [φ, AddMonoidHom.comp_apply, scaleSiteHom_apply, ← e, Site.cast_symm_cast]
  have h := h₂.comp (h₁.comp h₀)
  rw [← AddMonoidHom.comp_assoc, siteTranslationRep_comp] at h
  rw [levelBlockRotation, levelUnitL2, LieSpace.castL2_symm]
  exact h

variable {P} in
/-- **The gauge-fixing map `A` of a level commutes with the translations `T_p`** (Supplement
`S-sec:symbols`, "Cosets") at a configuration invariant under them, the translations of the pairs
`(y, x)` being those of their centres through the translations of the block lattice of the level
(`pairTranslationRep`): on the unit lattice the translations of the level are those of the block
lattice, by `L ψ a` (`cast_towerTranslationHom`), which fix `V^{(j)}`
(`IsTopTranslationInvariant.translate_levelUnitData_config`,
`isIntertwiningMap_unitGaugeFixingMap`), and the transports `levelUnitForm1L2` intertwine them
(`isIntertwiningMap_castForm1L2`). -/
theorem isKerIntertwining_levelGaugeFixingMap {H : Type*} [AddCommGroup H]
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y)) (hj : j ≤ n) :
    (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
        G.lieInput_of_compactSpace).IsKerIntertwining
      (pairTranslationRep ((P.levelTranslationHom n m j).comp θ) (fun _ _ _ ↦ mem_univ _)
        G.lieInput_of_compactSpace) ψ₀
      (P.levelGaugeFixingMap hj U) := by
  set φ := (P.levelTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype)
  have e (a : Site ((P.chainScales n m).cellNum (n + 1))) := P.cast_towerTranslationHom hj a
  simp only [levelFineSiteHom, AddMonoidHom.comp_apply, scaleSiteHom_apply] at e
  have h₀ := isIntertwiningMap_castForm1L2 G.lieInput_of_compactSpace
    (P.levelSize_eq_L_mul_cellNum n m j hj)
    (φ := (P.towerTranslationHom n m j).comp (θ.comp ψ₀.ker.subtype))
    (φ' := (scaleSiteHom _).comp φ) fun a ↦ (e _).symm
  have h₁ := isIntertwiningMap_unitGaugeFixingMap (hG := G.lieInput_of_compactSpace) (φ := φ)
    (fun _ _ _ ↦ mem_univ _) fun g ↦ (hU _ g.2).translate_levelUnitData_config hj
  have h := h₁.comp h₀
  rw [← AddMonoidHom.comp_assoc, bondTranslationRep_comp] at h
  rw [levelGaugeFixingMap, levelUnitForm1L2, LieSpace.castForm1L2_symm]
  exact h

/-- **`R_{V'}⁻¹ R_V` maps the kernel of `P̃_j(U)` into that of `P̃_j(U')`**: on the unit lattice
the kernels are those of the block averages `Q'(V)`, `Q'(V')`
(`mem_ker_chainLevelGaugeAverage_iff`), and `Q'(V') R_{V'}⁻¹ R_V = Q'(1) R_V = Q'(V)`
(`blockAvg_blockRotation_symm`, `blockAvg_oneC_blockRotation`). -/
theorem levelBlockRotation_symm_apply_mem_ker (hj : j ≤ n)
    {U U' : Config N (P.chainScales n m).size}
    (hT : (P.levelUnitData n m j hj U).config.HasBlockTransportsIn G (P.chainScales n m).L univ)
    (hT' : (P.levelUnitData n m j hj U').config.HasBlockTransportsIn G (P.chainScales n m).L univ)
    {x : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))}
    (hx : x ∈ LinearMap.ker (P.chainLevelGaugeAverage n m U j)) :
    (P.levelBlockRotation hj hT').symm (P.levelBlockRotation hj hT x) ∈
      LinearMap.ker (P.chainLevelGaugeAverage n m U' j) := by
  have hx' := (P.mem_ker_chainLevelGaugeAverage_iff hj hT x).1 hx
  refine (P.mem_ker_chainLevelGaugeAverage_iff hj hT' _).2 fun y ↦ ?_
  rw [levelUnitL2_symm_levelBlockRotation_symm, levelUnitL2_symm_levelBlockRotation,
    blockAvg_blockRotation_symm, blockAvg_oneC_blockRotation, hx' y]

/-- **`R_{V'}⁻¹ R_V` carries the gauge fixing of the gauge directions at `U` to that at `U'`**
(Supplement `S-prop:current-terms`(b)): on the kernel of `P̃_j(U)`,
`|A(U) D̄_j(U) ω| = |A(U') D̄_j(U') (R_{V'}⁻¹ R_V ω)|`, the norms of the unit lattice
(`levelGaugeFixingMap_chainLevelGaugeAction`,
`norm_unitGaugeFixingMap_covariantDerivative_blockRotation_symm`). -/
theorem norm_levelGaugeFixingMap_levelBlockRotation_symm (hj : j ≤ n)
    {U U' : Config N (P.chainScales n m).size}
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    (hV' : (P.levelUnitData n m j hj U').config.IsBlockRegular G (P.chainScales n m).L univ)
    {x : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))}
    (hx : x ∈ LinearMap.ker (P.chainLevelGaugeAverage n m U j)) :
    ‖P.levelGaugeFixingMap hj U (P.chainLevelGaugeAction n m U j x)‖ =
      ‖P.levelGaugeFixingMap hj U' (P.chainLevelGaugeAction n m U' j
        ((P.levelBlockRotation hj hV'.hasBlockTransportsIn).symm
          (P.levelBlockRotation hj hV.hasBlockTransportsIn x)))‖ := by
  rw [levelGaugeFixingMap_chainLevelGaugeAction, levelGaugeFixingMap_chainLevelGaugeAction,
    levelUnitL2_symm_levelBlockRotation_symm, levelUnitL2_symm_levelBlockRotation]
  exact norm_unitGaugeFixingMap_covariantDerivative_blockRotation_symm _ hV hV' _ _
    ((P.mem_ker_chainLevelGaugeAverage_iff hj hV.hasBlockTransportsIn x).1 hx)

/-! ### The Faddeev–Popov determinant -/

/-- **The Faddeev–Popov determinant of the gauge fixing of the level `j` at `U` on the block `O`**
(Supplement `S-prop:current-terms`(b)): `det((A D̄_{j,O})ᵀ (A D̄_{j,O}))` on `ker P̃_{j,O}`
(`faddeevPopovOperator`), `A` the gauge-fixing map of the level (`levelGaugeFixingMap`) on the
block.  Every gauge fixing with the same norms on the residual gauge directions has this
determinant (`det_faddeevPopovOperator_levelBloch_eq` at `U' = U`). -/
def levelBlochFaddeevPopovDet (hj : j ≤ n) {H : Type*} [AddCommGroup H] [Fintype H]
    (ψ : ∀ i, H →+ Site (P.levelSize n m i)) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) : ℝ :=
  LinearMap.det (faddeevPopovOperator (P.levelBlochGaugeAction n m ψ ψ₀ U j O)
    (P.levelBlochGaugeAverage n m ψ ψ₀ U j O)
    (P.levelGaugeFixingMap hj U ∘ₗ
      ((bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O).subtype))

variable {H : Type*} [AddCommGroup H] [Fintype H]
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}

/-- **The Faddeev–Popov determinants of the gauge fixing of a level at two configurations are
equal** (Supplement `S-prop:current-terms`(b): "the axial slice has the Faddeev–Popov determinant
one"): at two configurations `U`, `U'` invariant under the translations `T_p` whose configurations
`V^{(j)}` are regular on the blocks (`Config.IsBlockRegular`), on every block `O`, the
Faddeev–Popov operators `(A D̄_{j,O})ᵀ (A D̄_{j,O})` on `ker P̃_{j,O}` (`faddeevPopovOperator`) of
any gauge fixings `A`, `A'` of the residual gauge directions with the norms of the gauge-fixing
map of the level (`levelGaugeFixingMap`) have the same determinant.

`R_{V'}⁻¹ R_V` (`levelBlockRotation`) commutes with `T_p`
(`isKerIntertwining_levelBlockRotation`), so it acts on the block as an isometry
(`blochBlockIsometry`); it maps `ker P̃_{j,O}(U)` onto `ker P̃_{j,O}(U')`
(`mem_ker_chainLevelGaugeAverage_iff`, `blockAvg_blockRotation_symm`), and it carries
`|A D̄_j(U) ω|` to `|A D̄_j(U') (R_{V'}⁻¹ R_V ω)|`
(`norm_unitGaugeFixingMap_covariantDerivative_blockRotation_symm`), so that the Faddeev–Popov
determinants are equal (`det_faddeevPopovOperator_eq_of_linearIsometryEquiv`,
`map_ker_blochBlockMap_blochBlockIsometry`). -/
theorem det_faddeevPopovOperator_levelBloch_eq (hj : j ≤ n)
    {U U' : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    (hU' : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U' (θ y))
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    (hV' : (P.levelUnitData n m j hj U').config.IsBlockRegular G (P.chainScales n m).L univ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀))
    {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (A : (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ] W)
    (A' : (bondTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ] W')
    (hA : ∀ ω ∈ LinearMap.ker (P.levelBlochGaugeAverage n m
        (P.towerTranslationFamily n m θ) ψ₀ U j O),
      ‖A (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U j O
        ω)‖ = ‖P.levelGaugeFixingMap hj U (P.chainLevelGaugeAction n m U j ω)‖)
    (hA' : ∀ ω ∈ LinearMap.ker (P.levelBlochGaugeAverage n m
        (P.towerTranslationFamily n m θ) ψ₀ U' j O),
      ‖A' (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U' j O
        ω)‖ = ‖P.levelGaugeFixingMap hj U' (P.chainLevelGaugeAction n m U' j ω)‖) :
    LinearMap.det (faddeevPopovOperator
        (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U j O)
        (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ) ψ₀ U j O)
        A) =
      LinearMap.det (faddeevPopovOperator
        (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U' j O)
        (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ) ψ₀ U' j O)
        A') := by
  let R := P.levelBlockRotation hj hV.hasBlockTransportsIn
  let R' := P.levelBlockRotation hj hV'.hasBlockTransportsIn
  -- `F = R_{V'}⁻¹ R_V` commutes with `T_p`, and acts on the block
  have hF : (siteTranslationRep ((P.towerTranslationHom n m j).comp θ)
      G.lieInput_of_compactSpace).IsKerIntertwining
      (siteTranslationRep ((P.towerTranslationHom n m j).comp θ) G.lieInput_of_compactSpace) ψ₀
      ((R.trans R'.symm).toLinearEquiv : _ →ₗ[ℝ] _) :=
    (isKerIntertwining_levelBlockRotation hU' hj hV'.hasBlockTransportsIn).symm.comp
      (isKerIntertwining_levelBlockRotation hU hj hV.hasBlockTransportsIn)
  have hP := isKerIntertwining_chainLevelGaugeAverage hU hj
  have hP' := isKerIntertwining_chainLevelGaugeAverage hU' hj
  -- `F` maps `ker P̃_j(U)` onto `ker P̃_j(U')`
  have hKv (v : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))) :
      P.chainLevelGaugeAverage n m U' j ((R.trans R'.symm) v) = 0 ↔
        P.chainLevelGaugeAverage n m U j v = 0 := by
    rw [← LinearMap.mem_ker, ← LinearMap.mem_ker, LinearIsometryEquiv.trans_apply]
    refine ⟨fun h ↦ ?_, P.levelBlockRotation_symm_apply_mem_ker hj hV.hasBlockTransportsIn
      hV'.hasBlockTransportsIn⟩
    have h' := P.levelBlockRotation_symm_apply_mem_ker hj hV'.hasBlockTransportsIn
      hV.hasBlockTransportsIn h
    rwa [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply] at h'
  have hK := map_ker_blochBlockMap_blochBlockIsometry hF hP hP' hKv O
  refine det_faddeevPopovOperator_eq_of_linearIsometryEquiv (blochBlockIsometry _ hF O) hK
    fun ω hω ↦ ?_
  rw [hA ω hω, hA' _ (hK ▸ Submodule.mem_map_of_mem hω), coe_blochBlockIsometry_apply]
  exact P.norm_levelGaugeFixingMap_levelBlockRotation_symm hj hV hV'
    ((hP.mem_ker_blochBlockMap_iff ω).1 hω)

/-- **The Faddeev–Popov determinant of the gauge fixing of a level does not depend on the
configuration** (Supplement `S-prop:current-terms`(b)): at two configurations invariant under
`T_p` whose configurations `V^{(j)}` are regular on the blocks
(`det_faddeevPopovOperator_levelBloch_eq`; `D̄_j` commutes with `T_p`,
`isKerIntertwining_chainLevelGaugeAction`, so its block is its restriction). -/
theorem levelBlochFaddeevPopovDet_eq (hj : j ≤ n) {U U' : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    (hU' : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U' (θ y))
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    (hV' : (P.levelUnitData n m j hj U').config.IsBlockRegular G (P.chainScales n m).L univ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    P.levelBlochFaddeevPopovDet hj (P.towerTranslationFamily n m θ) ψ₀ U O =
      P.levelBlochFaddeevPopovDet hj (P.towerTranslationFamily n m θ) ψ₀ U' O := by
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU (hj.trans n.le_succ)
  have hD' := P.isKerIntertwining_chainLevelGaugeAction hU' (hj.trans n.le_succ)
  exact P.det_faddeevPopovOperator_levelBloch_eq hj hU hU' hV hV' O _ _
    (fun ω _ ↦ by rw [LinearMap.comp_apply, Submodule.subtype_apply, hD.coe_blochBlockMap_apply])
    fun ω _ ↦ by rw [LinearMap.comp_apply, Submodule.subtype_apply, hD'.coe_blochBlockMap_apply]

end ZeroCouplingSetting

/-- **The fields `U(B)` of the cosets of `q` are invariant under `T_p`** (Supplement
`S-sec:symbols`, "Cosets"): in the regime, on every torus of the chain, near `B = 0` the
configuration `U(B)` of the average of `B` over `T_p` (`windowConfig`) is invariant under the
lifts of the translations of `T_p` (`eventually_act_levelLandauConfig_eq_self`,
`fieldEquiv_translation_planeWaveAverage`). -/
theorem eventually_isTopTranslationInvariant_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0,
        ∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m (P.windowConfig n m q B) y := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self] with P hP n m q
  have ht : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [ht.eventually (hP n m n le_rfl)] with B hB y hy
  exact hB y (fieldEquiv_translation_planeWaveAverage hy B)

/-- **The Faddeev–Popov determinant of the gauge fixing of a level is constant near `B = 0`**
(Supplement `S-prop:current-terms`(b): "the axial slice has the Faddeev–Popov determinant one"):
in the regime, on every torus of the chain, at every level `j ≤ n`, every label `q` of
`T^{(n+1)}` and every block `O` of the cosets of `q`, the Faddeev–Popov determinant
`det((A D̄_{j,O})ᵀ (A D̄_{j,O}))` of the gauge-fixing map of the level
(`levelBlochFaddeevPopovDet`) at the fields `U(B)` of the cosets near `B = 0` is its value at
`B = 0`; so is that of every gauge fixing with the same norms on the residual gauge directions
(`ZeroCouplingSetting.det_faddeevPopovOperator_levelBloch_eq`).

The fields are invariant under `T_p` (`eventually_isTopTranslationInvariant_windowConfig`) and
their configurations `V^{(j)}` are regular on the blocks
(`eventually_isBlockRegular_levelUnitData_windowConfig`), near `B = 0`
(`ZeroCouplingSetting.levelBlochFaddeevPopovDet_eq`). -/
theorem eventually_levelBlochFaddeevPopovDet_windowConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ (hj : j ≤ n)
      (q : Site ((P.chainScales n m).cellNum (n + 1)))
      (O : Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
        AddSubgroup.zmultiples (planeWave q))), ∀ᶠ B in 𝓝 0,
        P.levelBlochFaddeevPopovDet hj (P.towerTranslationHom n m) (planeWave q)
            (P.windowConfig n m q B) O =
          P.levelBlochFaddeevPopovDet hj (P.towerTranslationHom n m) (planeWave q)
            (P.windowConfig n m q 0) O := by
  filter_upwards [eventually_isTopTranslationInvariant_windowConfig,
    eventually_isBlockRegular_levelUnitData_windowConfig] with P hinv hreg n m j hj q O
  have hev := (hinv n m q).and (hreg n m q)
  obtain ⟨hU₀, hV₀⟩ := hev.self_of_nhds
  filter_upwards [hev] with B ⟨hU, hV⟩
  exact P.levelBlochFaddeevPopovDet_eq (θ := AddMonoidHom.id _) hj hU hU₀ (hV j hj) (hV₀ j hj) O

end CoreLean.WilsonLoop
