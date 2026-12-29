module

public import CoreLean.WilsonLoop.Core.LevelFaddeevPopov
public import CoreLean.WilsonLoop.Core.SiteTranslationFinrank
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Ker

/-!
# The gauge fixing of a level on a Bloch block

Supplement `S-prop:current-terms`(b) fixes the residual gauge directions of the level `j` on the
kernel of the coarse gauge average `P̃_j` by the gauge-fixing map `A` of the unit lattice
(Core `eq:unit-gauge-fixing`, `levelGaugeFixingMap`), whose square `|A B'|²` is the gauge-fixing
form `𝐆^{(2)}(B')`.  On a Bloch block `O` of the translations `T_p` this gives a gauge fixing in the
sense of `IsGaugeFixedParametrisation`, with values in the residual gauge parameters
`ker P̃_{j,O}`:

* `A` commutes with `T_p` (`isKerIntertwining_levelGaugeFixingMap`), so its block
  `A_O` (`levelBlochGaugeFixingMap`) is its restriction, with values in the block of the pairs
  `(y, x)` of a centre and a point of its block;
* `A D̄_j` is injective on `ker P̃_j` at a configuration regular on the blocks
  (`levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff`,
  `unitGaugeFixingMap_covariantDerivative_eq_zero_iff`);
* the block of the pairs has the dimension of `ker P̃_{j,O}`: there are `|T^{(j)}| - |T^{(j+1)}|`
  pairs, `|B| - 1` for each of the `|T^{(j+1)}|` centres, and `P̃_{j,O}` maps the block of the
  `|T^{(j)}|` sites to that of the `|T^{(j+1)}|` sites
  (`finrank_blochBlock_levelPairRep_le_finrank_ker`, `finrank_blochBlock_translationL2_mul_card`).

So `A_O` followed by an isometry of the block of the pairs onto `ker P̃_{j,O}` is a gauge fixing
with `|A_O x| = |A x|`, which makes `A_O D̄_{j,O}` bijective on `ker P̃_{j,O}`
(`exists_levelBlochGaugeFixing`): the `A` of `HasBlochGaugeFixedParametrisation`.

## Main definitions

* `ZeroCouplingSetting.levelPairRep`: the translations of `T^{(n+1)}` on the pairs `(y, x)` of the
  unit lattice of the level `j`, through the centres `y`.
* `ZeroCouplingSetting.levelBlochGaugeFixingMap`: the block `A_O` of the gauge-fixing map of the
  level.

## Main statements

* `ZeroCouplingSetting.levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff`: `A D̄_j ω = 0` only
  for `ω = 0` on `ker P̃_j`.
* `ZeroCouplingSetting.finrank_blochBlock_levelPairRep_add`: the blocks of the pairs and of the
  sites of `T^{(j+1)}` together have the dimension of the block of the sites of `T^{(j)}`.
* `ZeroCouplingSetting.finrank_blochBlock_levelPairRep_le_finrank_ker`: the block of the pairs is
  no larger than `ker P̃_{j,O}`.
* `ZeroCouplingSetting.exists_levelBlochGaugeFixing`: **the gauge fixing of a level on a block**,
  with values in `ker P̃_{j,O}`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-sec:symbols` ("Cosets").
* Core `eq:unit-gauge-fixing`, `def:unit-form`, `eq:block-average`.
-/

@[expose] public section

open Finset Module Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}

/-! ### The gauge fixing detects the residual gauge directions -/

variable {P} in
/-- **The gauge fixing of a level detects the residual gauge directions** (Supplement
`S-prop:current-terms`(b): `A D_0` is bijective, in the place of "the axial slice has the
Faddeev–Popov determinant one"): at a configuration whose configuration
`V^{(j)}` of the level is regular on the blocks, `A D̄_j ω = 0` for `ω ∈ ker P̃_j` only for
`ω = 0` (`levelGaugeFixingMap_chainLevelGaugeAction`, `mem_ker_chainLevelGaugeAverage_iff`,
`unitGaugeFixingMap_covariantDerivative_eq_zero_iff`). -/
theorem levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size}
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    {ω : LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m j))}
    (hω : ω ∈ LinearMap.ker (P.chainLevelGaugeAverage n m U j)) :
    P.levelGaugeFixingMap hj U (P.chainLevelGaugeAction n m U j ω) = 0 ↔ ω = 0 := by
  rw [levelGaugeFixingMap_chainLevelGaugeAction, unitGaugeFixingMap_covariantDerivative_eq_zero_iff
    (P.chainScales n m).odd_L hV (pow_ne_zero _ (Nat.cast_ne_zero.2 P.odd_L.pos.ne'))
    ((P.mem_ker_chainLevelGaugeAverage_iff hj hV.hasBlockTransportsIn ω).1 hω),
    LinearIsometryEquiv.map_eq_zero_iff]

/-! ### The sites of a level and the pairs -/

/-- **The sites of `T^{(j)}` are the points of the blocks of the sites of `T^{(j+1)}`**:
`|T^{(j)}| = |T^{(j+1)}| |B|` (`blockEquiv`). -/
theorem card_site_levelSize (hj : j ≤ n) :
    Nat.card (Site (P.levelSize n m j)) =
      Nat.card (Site ((P.chainScales n m).cellNum (j + 1))) *
        Fintype.card (blockPts (P.chainScales n m).L) := by
  rw [congrArg (fun k ↦ Nat.card (Site k)) (P.levelSize_eq_L_mul_cellNum n m j hj),
    ← Nat.card_congr (blockEquiv (P.chainScales n m).odd_L), Nat.card_prod,
    Nat.card_eq_fintype_card (α := blockPts _)]

/-- **The sites of the level `j + 1` are those of the block lattice of the level `j`.** -/
theorem card_site_levelSize_succ (hj : j ≤ n) :
    Nat.card (Site (P.levelSize n m (j + 1))) =
      Nat.card (Site ((P.chainScales n m).cellNum (j + 1))) :=
  congrArg (fun k ↦ Nat.card (Site k))
    (Scales.cellNum_eq_nn (P.le_chainScales_k m (Nat.succ_le_succ hj))).symm

/-! ### The block of the gauge fixing -/

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- **The translations on the pairs of the unit lattice of the level `j`**
(`pairTranslationRep`): `a` moves the pair `(y, x)` of a site `y` of `T^{(j+1)}` and a point
`x ≠ y` of its block to `(φ a + y, x)`. -/
abbrev levelPairRep (n m j : ℕ) (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) :
    Representation ℝ (Multiplicative H) (LieSpace.L2 G.lieInput_of_compactSpace
      (↥(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre (P.chainScales n m).L))) :=
  pairTranslationRep φ (fun _ _ _ ↦ mem_univ _) G.lieInput_of_compactSpace

/-- **The block `A_O` of the gauge-fixing map of the level `j`** at `U` on the Bloch block `O`:
the compression of `levelGaugeFixingMap` from the block of the bonds of `T^{(j)}`, translated by
`ψ j`, to that of the pairs, translated by `φ` (`levelPairRep`); its restriction where `U` is
invariant under `T_p`, for `ψ = towerTranslationFamily θ` and `φ = φ_j ∘ θ`
(`isKerIntertwining_levelGaugeFixingMap`). -/
abbrev levelBlochGaugeFixingMap (hj : j ≤ n) (ψ : ∀ i, H →+ Site (P.levelSize n m i))
    (φ : H →+ Site ((P.chainScales n m).cellNum (j + 1))) (ψ₀ : AddChar H ℂ)
    (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (bondTranslationRep (ψ j) G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
      (P.levelPairRep n m j φ).blochBlock ψ₀ O :=
  blochBlockMap (bondTranslationRep (ψ j) G.lieInput_of_compactSpace) (P.levelPairRep n m j φ) ψ₀
    (P.levelGaugeFixingMap hj U) O

variable {P} in
/-- **The block of the gauge-fixing map is its restriction** at a configuration invariant under
`T_p` (`isKerIntertwining_levelGaugeFixingMap`). -/
theorem coe_levelBlochGaugeFixingMap_apply (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}
    {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (x : (bondTranslationRep (P.towerTranslationFamily n m θ j)
      G.lieInput_of_compactSpace).blochBlock ψ₀ O) :
    (P.levelBlochGaugeFixingMap hj (P.towerTranslationFamily n m θ)
        ((P.levelTranslationHom n m j).comp θ) ψ₀ U O x : LieSpace.L2 G.lieInput_of_compactSpace
      (↥(univ : Finset (Site ((P.chainScales n m).cellNum (j + 1)))) ×
        ↥(blockPtsNonCentre (P.chainScales n m).L))) = P.levelGaugeFixingMap hj U x :=
  (P.isKerIntertwining_levelGaugeFixingMap hU hj).coe_blochBlockMap_apply x

/-- **The blocks of the pairs and of the sites of `T^{(j+1)}` make up the block of the sites of
`T^{(j)}`**: for translations which act freely,
`dim (pairs)_O + dim (T^{(j+1)})_O = dim (T^{(j)})_O`.  There are `|T^{(j+1)}| (|B| - 1)` pairs
(`card_blockPtsNonCentre`) and `|T^{(j)}| = |T^{(j+1)}| |B|` sites (`card_site_levelSize`), and
the dimensions of the blocks are proportional to them
(`finrank_blochBlock_pairTranslationRep_mul_card`,
`finrank_blochBlock_siteTranslationRep_mul_card`). -/
theorem finrank_blochBlock_levelPairRep_add (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} (hθ : Function.Injective θ)
    (ψ₀ : AddChar H ℂ) (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((P.levelPairRep n m j ((P.levelTranslationHom n m j).comp θ)).blochBlock ψ₀ O) +
        finrank ℝ ((siteTranslationRep (P.towerTranslationFamily n m θ (j + 1))
          G.lieInput_of_compactSpace).blochBlock ψ₀ O) =
      finrank ℝ ((siteTranslationRep (P.towerTranslationFamily n m θ j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O) := by
  have h₀ := finrank_blochBlock_pairTranslationRep_mul_card (hG := G.lieInput_of_compactSpace)
    (L := (P.chainScales n m).L) (φ := (P.levelTranslationHom n m j).comp θ)
    (hys := fun _ _ _ ↦ mem_univ _) ((P.levelTranslationHom_injective hj).comp hθ) ψ₀ O
  have h₁ := finrank_blochBlock_siteTranslationRep_mul_card G.lieInput_of_compactSpace
    (φ := P.towerTranslationFamily n m θ j)
    ((P.towerTranslationHom_injective (hj.trans n.le_succ)).comp hθ) ψ₀ O
  have h₂ := finrank_blochBlock_siteTranslationRep_mul_card G.lieInput_of_compactSpace
    (φ := P.towerTranslationFamily n m θ (j + 1))
    ((P.towerTranslationHom_injective (Nat.succ_le_succ hj)).comp hθ) ψ₀ O
  rw [card_univ, ← Nat.card_eq_fintype_card, card_blockPtsNonCentre] at h₀
  rw [P.card_site_levelSize hj] at h₁
  rw [P.card_site_levelSize_succ hj] at h₂
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H)) ?_
  rw [add_mul, h₀, h₂, h₁]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := blockPts (P.chainScales n m).L))
  rw [hb, Nat.add_sub_cancel]
  ring

/-- **The block of the pairs is no larger than the residual gauge parameters of the block**
(Supplement `S-prop:current-terms`(b)): for translations which act freely, the block of the pairs
`(y, x)` has at most the dimension of `ker P̃_{j,O}`, as `P̃_{j,O}` maps the block of `T^{(j)}`
to that of `T^{(j+1)}` (`finrank_blochBlock_levelPairRep_add`,
`LinearMap.le_finrank_ker_of_add_le`). -/
theorem finrank_blochBlock_levelPairRep_le_finrank_ker (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} (hθ : Function.Injective θ)
    (ψ₀ : AddChar H ℂ) (U : Config N (P.chainScales n m).size)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((P.levelPairRep n m j ((P.levelTranslationHom n m j).comp θ)).blochBlock ψ₀ O) ≤
      finrank ℝ (LinearMap.ker (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ)
        ψ₀ U j O)) :=
  LinearMap.le_finrank_ker_of_add_le _ (P.finrank_blochBlock_levelPairRep_add hj hθ ψ₀ O).le

variable {P} in
/-- **The gauge fixing of a level on a Bloch block** (Supplement `S-prop:current-terms`(b): the
gauge fixing `A` of the residual gauge directions, with `𝐆^{(2)}(B') = |A B'|²`): at a
configuration invariant under `T_p = ker ψ₀`, for translations which act freely, whose
configuration `V^{(j)}` of the level is regular on the blocks, there is a linear map `A_O` from the
block of the bonds of `T^{(j)}` to the residual gauge parameters `ker P̃_{j,O}` of the block with
`|A_O x| = |A x|`, `A` the gauge-fixing map of the level (`levelGaugeFixingMap`), and with
`A_O D̄_{j,O}` bijective on `ker P̃_{j,O}`.  It is the block of `A`
(`levelBlochGaugeFixingMap`) followed by an isometry of the block of the pairs onto
`ker P̃_{j,O}`: `A D̄_j` is injective on `ker P̃_j`
(`levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff`), so the block of the pairs is no smaller
than `ker P̃_{j,O}`, and it is no larger (`finrank_blochBlock_levelPairRep_le_finrank_ker`). -/
theorem exists_levelBlochGaugeFixing (hj : j ≤ n)
    {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} (hθ : Function.Injective θ)
    {ψ₀ : AddChar H ℂ} {U : Config N (P.chainScales n m).size}
    (hU : ∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m U (θ y))
    (hV : (P.levelUnitData n m j hj U).config.IsBlockRegular G (P.chainScales n m).L univ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ∃ A : (bondTranslationRep (P.towerTranslationFamily n m θ j)
        G.lieInput_of_compactSpace).blochBlock ψ₀ O →ₗ[ℝ]
        LinearMap.ker (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ) ψ₀ U j O),
      (∀ x, ‖A x‖ = ‖P.levelGaugeFixingMap hj U x‖) ∧
      Function.Bijective (A ∘ₗ residualGauge
        (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U j O)
        (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ) ψ₀ U j O)) := by
  have hD := P.isKerIntertwining_chainLevelGaugeAction hU (hj.trans n.le_succ)
  have hP := isKerIntertwining_chainLevelGaugeAverage hU hj
  let F := P.levelBlochGaugeFixingMap hj (P.towerTranslationFamily n m θ)
    ((P.levelTranslationHom n m j).comp θ) ψ₀ U O
  have hF := coe_levelBlochGaugeFixingMap_apply hj hU (O := O)
  have hinj : Function.Injective (F ∘ₗ residualGauge
      (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U j O)
      (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ) ψ₀ U j O)) := by
    refine (injective_iff_map_eq_zero _).2 fun ω hω ↦ ?_
    have h0 := congrArg Subtype.val hω
    simp only [LinearMap.comp_apply, residualGauge_apply, Submodule.coe_zero] at h0
    rw [hF, hD.coe_blochBlockMap_apply, levelGaugeFixingMap_chainLevelGaugeAction_eq_zero_iff hj hV
      ((hP.mem_ker_blochBlockMap_iff _).1 ω.2)] at h0
    exact Subtype.ext (Subtype.ext h0)
  have heq := le_antisymm (P.finrank_blochBlock_levelPairRep_le_finrank_ker hj hθ ψ₀ U O)
    (LinearMap.finrank_le_finrank_of_injective hinj)
  let e := (stdOrthonormalBasis ℝ
    ((P.levelPairRep n m j ((P.levelTranslationHom n m j).comp θ)).blochBlock ψ₀ O)).equiv
    (stdOrthonormalBasis ℝ (LinearMap.ker (P.levelBlochGaugeAverage n m
      (P.towerTranslationFamily n m θ) ψ₀ U j O))) (finCongr heq)
  have he : Function.Injective ((e.toLinearMap ∘ₗ F) ∘ₗ residualGauge
      (P.levelBlochGaugeAction n m (P.towerTranslationFamily n m θ) ψ₀ U j O)
      (P.levelBlochGaugeAverage n m (P.towerTranslationFamily n m θ) ψ₀ U j O)) :=
    e.injective.comp hinj
  refine ⟨e.toLinearMap ∘ₗ F, fun x ↦ ?_, he, LinearMap.injective_iff_surjective.1 he⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    e.norm_map, ← hF]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
