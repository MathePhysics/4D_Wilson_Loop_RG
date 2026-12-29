module

public import CoreLean.WilsonLoop.Core.LandauCriticalityMap
public import CoreLean.WilsonLoop.Core.TowerChart
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Equivariant
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.LinHomStarProjection

/-!
# The maps of the Landau system commute with the translations of the top lattice

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Cosets": "every operator above is a
translation-covariant function of the background"); Core `lem:average`(iv), `def:operators`,
`def:relative-average-order`, `eq:current`.  On the torus `𝕋_m` of the chain for the step `n + 1`,
the translations `g` of the top lattice `T^{(n+1)}` act on the fields `X` of the fine lattice of the
tower through `ψ_0` (`towerTranslationHom`, the scope `TowerAction`), and on the `ℓ²` fields of the
level `j` through `ψ_j` (`levelBondRep`).  The maps of the Landau system commute with them, at every
field:

* the linearised average is covariant, `Q(τ_g X) = ψ_{n+1}(g) Q(X) ψ_0(g)⁻¹`
  (`chainAverageAt_translation`): the average of a sequence commutes with its translations at every
  configuration (`SequenceAverages.Qseq_translate_eq_rowsTranslate`), the translation by the centre
  of `g` is an isometry of the torus sequence (`isoData_chainFineShift`), and it moves the bonds of
  the single layer `T^{(n+1)}` by `g` (`DomainSeq.lbEquiv_idPerm_toLBond`,
  `chainTopRows_rowsTranslate`);
* the current is equivariant, `J(τ_g X) = ψ_0(g) J(X)` (`chainCurrentAt_translation`,
  `toConfig_expField_translation_hom`, `current_translate`, `LieSpace.projForm1L2_translateForm`);
* so is the projection `Π(X)` onto the kernel of `Q(X)`, the translations being unitary
  (`Representation.IsUnitary.starProjection_ker_linHom_apply`), and with it the criticality map
  `F₂(X) = Π(X)J(X)` (`chainCriticalityMap_translation`);
* the constraint map `F₁` is equivariant (`chainConstraintMap_translation`): the relative average
  at `1` commutes with the translations
  (`RetainedGauge.relativeAverage_translate_eq_rowsTranslate`).

As germs at every point these are `isEquivariantNear_chainConstraintMap`,
`isEquivariantNear_chainCriticalityMap`, `isEquivariantNear_chainCurrentAt`, the forms in which
the second derivatives at `0` commute with the translations (`isIntertwiningMap_complexFDeriv₂`).

## Main definitions

* `ZeroCouplingSetting.chainFineShift P n m`: the translations of the top lattice on the fine
  lattice of the torus sequence of the chain.

## Main statements

* `ZeroCouplingSetting.isoData_chainFineShift`, `chainFineForm_translation`,
  `chainConfigAt_translation`, `chainTopRows_rowsTranslate`.
* `ZeroCouplingSetting.chainAverageAt_translation`, `chainCurrentAt_translation`,
  `chainCriticalityMap_translation`, `chainConstraintMap_translation`.
* `ZeroCouplingSetting.isEquivariantNear_chainConstraintMap`,
  `ZeroCouplingSetting.isEquivariantNear_chainCriticalityMap`,
  `ZeroCouplingSetting.isEquivariantNear_chainCurrentAt`.

## Implementation notes

`chainFineShift` is the map `levelFineTranslationHom n m n le_rfl` of the levels, which is defined
downstream of this file; both are the centres of the cells of `T^{(n+1)}` read on a fine lattice.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Cosets").
* Core `lem:average`(iv), `def:operators`, `def:relative-average-order`, `eq:current`.
-/

@[expose] public section

open Filter Representation
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open scoped TowerAction
open _root_.CoreLean.GaugeGroup _root_.CoreLean.StraightExtension
  _root_.CoreLean.RetainedSmallField.SignedPerm
open scoped LieSpace

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option quotPrecheck false in
/-- The sites of the top lattice `T^{(n+1)}`, the group of the translations. -/
local notation "T⁽ⁿ⁺¹⁾" => Site ((P.chainScales n m).cellNum (n + 1))

set_option quotPrecheck false in
/-- The fields of the fine lattice of the tower. -/
local notation "𝐗" => Fin 4 × Site (P.levelSize n m 0) → LieSpace G.lieInput_of_compactSpace

set_option quotPrecheck false in
/-- The translations `τ_g X = X(·, ψ_0 g + ·)` of the fields of the fine lattice. -/
local notation "τ" => translation ℝ (LieSpace G.lieInput_of_compactSpace)
  (Site ((P.chainScales n m).cellNum (n + 1))) (Fin 4 × Site (P.levelSize n m 0))

set_option quotPrecheck false in
/-- The translations `ψ_j` of the top lattice on the `ℓ²` fields of the level `j`. -/
local notation "ψ[" j "]" =>
  levelBondRep P n m (AddMonoidHom.id (Site ((P.chainScales n m).cellNum (n + 1)))) j

/-! ### The translations of the top lattice on the fine lattice of the torus sequence -/

variable (n m) in
/-- **The translations of the top lattice on the fine lattice of the torus sequence of the chain**:
`ψ_0` (`towerTranslationHom`), read on the fine lattice of the torus sequence along
`N0_chainTorus_eq_levelSize`; the point `a` goes to the centre of its cell
(`chainFineShift_eq_centre`).  It is `levelFineTranslationHom n m n le_rfl` of the levels, which
is defined downstream of this file. -/
def chainFineShift : T⁽ⁿ⁺¹⁾ →+ Site (SequenceAverages.N0 (P.chainTorus n m).toSeqDom) :=
  (Site.castAddEquiv (P.N0_chainTorus_eq_levelSize n m).symm).toAddMonoidHom.comp
    (P.towerTranslationHom n m 0)

/-- `ψ_0 a`, read on the torus sequence. -/
@[simp]
theorem chainFineShift_apply (a : T⁽ⁿ⁺¹⁾) :
    P.chainFineShift n m a =
      (P.towerTranslationHom n m 0 a).cast (P.N0_chainTorus_eq_levelSize n m).symm :=
  rfl

/-- `ψ_0 a`, read on the torus sequence, is the centre of the cell of `a`
(`towerTranslationHom_zero`). -/
theorem chainFineShift_eq_centre (a : T⁽ⁿ⁺¹⁾) :
    P.chainFineShift n m a = (((P.chainScales n m).cells (n + 1)
      (P.succ_le_chainScales_k m (Fin.last n))).centre a).cast (P.chainTorus n m).size_eq_N0 := by
  rw [chainFineShift_apply, towerTranslationHom_zero, Site.cast_cast]

/-- **The translation by `ψ_0 a` is an isometry of the torus sequence of the chain** in upstream's
sense (`SignedPerm.IsoData` for `idPerm`; `DomainSeq.isoData_torus`). -/
theorem isoData_chainFineShift (a : T⁽ⁿ⁺¹⁾) :
    idPerm.IsoData (P.chainTorus n m).toSeqDom (n + 1) (P.chainFineShift n m a) := by
  rw [chainFineShift_eq_centre]
  exact DomainSeq.isoData_torus idPerm _ (DomainSeq.ef_cast_centre_mem_TL _ _ a)

/-- The translation by `ψ_0 a` acts on the top level `T^{(n+1)}` as the translation by `a`
(`DomainSeq.levelTrans_cast_centre`). -/
theorem levelTrans_chainFineShift (a : T⁽ⁿ⁺¹⁾) :
    levelTrans (P.chainTorus n m).toSeqDom (n + 1) (P.chainFineShift n m a) =
      a.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)) := by
  rw [chainFineShift_eq_centre]
  exact DomainSeq.levelTrans_cast_centre _ _ a

/-- **A translated field read on the torus sequence is the translated form**:
`(τ_g X)(μ, x) = X(μ, ψ_0 g + x)` is `θ_{-ψ_0 g}` of the form of `X`. -/
theorem chainFineForm_translation (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗) :
    P.chainFineForm n m (τ g X) =
      translateForm (P.chainFineShift n m (-g.toAdd)) (P.chainFineForm n m X) := by
  funext μ x
  rw [translateForm_apply, chainFineForm_apply, chainFineForm_apply, translation_apply, map_neg,
    sub_neg_eq_add, chainFineShift_apply, Site.cast_add, Site.cast_cast, Site.cast_rfl]
  exact congrArg (fun b ↦ LieSpace.val (X b)) (Prod.ext rfl (add_comm _ _))

/-- **The configuration of a translated field is the translated configuration** on the torus
sequence (`chainFineForm_translation`). -/
theorem chainConfigAt_translation (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗) :
    P.chainConfigAt n m (τ g X) =
      translate (P.chainConfigAt n m X) (P.chainFineShift n m (-g.toAdd)) := by
  rw [chainConfigAt_eq_cfgX, chainConfigAt_eq_cfgX, chainFineForm_translation]
  rfl

/-- **The rows of the translated rows are the translated field** on the level `n + 1`: the
translation by `ψ_0(-g)` moves the bond `(μ, y)` of the single layer `T^{(n+1)}` to `(μ, y - g)`
(`DomainSeq.lbEquiv_idPerm_toLBond`, `levelTrans_chainFineShift`), so that the rows moved along it
are read at `(μ, g + y)`. -/
theorem chainTopRows_rowsTranslate (g : Multiplicative T⁽ⁿ⁺¹⁾)
    (Y : SequenceIndex.LBond (P.chainTorus n m).toSeqDom → Mat) :
    P.chainTopRows n m (rowsTranslate (P.isoData_chainFineShift (-g.toAdd)) Y) =
      ψ[n + 1] g (P.chainTopRows n m Y) := by
  refine PiLp.ext fun b ↦ ?_
  rw [chainTopRows_apply, rowsTranslate_apply, Function.comp_apply, ofLp_bondTranslationRep_apply,
    chainTopRows_apply]
  congr 2
  rw [Equiv.symm_apply_eq, DomainSeq.lbEquiv_idPerm_toLBond (D := P.chainTorus n m) _ _ _ _
    (DomainSeq.mem_torus_layerBonds.2 rfl)]
  congr 2
  rw [levelTrans_chainFineShift, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    P.towerTranslationHom_apply le_rfl, Scales.cellCentreHom_self, AddMonoidHom.id_apply,
    Site.cast_cast, Site.cast_rfl, Site.cast_add, Site.cast_cast, Site.cast_rfl]
  dsimp only
  abel

/-! ### The maps of the Landau system -/

/-- **The linearised average is covariant under the translations of the top lattice** (Core
`lem:average`(iv), `def:operators`; Supplement `S-sec:symbols`, "Cosets"):
`Q(τ_g X)(ψ_0(g) A) = ψ_{n+1}(g) Q(X) A`, at every field
(`SequenceAverages.Qseq_translate_eq_rowsTranslate`, `chainConfigAt_translation`,
`chainTopRows_rowsTranslate`). -/
theorem chainAverageAt_translation_apply (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    P.chainAverageAt n m (τ g X) (ψ[0] g A) = ψ[n + 1] g (P.chainAverageAt n m X A) := by
  rw [chainAverageAt_apply, chainAverageAt_apply, chainConfigAt_translation,
    ofLp_bondTranslationRep, chainFineForm_translation,
    SequenceAverages.Qseq_translate_eq_rowsTranslate (P.isoData_chainFineShift (-g.toAdd)),
    chainTopRows_rowsTranslate]

/-- **The linearised average is covariant under the translations of the top lattice**:
`Q(τ_g X) = ψ_{n+1}(g) Q(X) ψ_0(g)⁻¹` (`chainAverageAt_translation_apply`). -/
theorem chainAverageAt_translation (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗) :
    P.chainAverageAt n m (τ g X) = (ψ[0]).linHom (ψ[n + 1]) g (P.chainAverageAt n m X) :=
  eq_linHom_apply_iff.2 (LinearMap.ext (P.chainAverageAt_translation_apply g X))

/-- **The current is equivariant under the translations of the top lattice** (Core `eq:current`):
`J(τ_g X) = ψ_0(g) J(X)`, at every field (`toConfig_expField_translation_hom`, `current_translate`,
`LieSpace.projForm1L2_translateForm`). -/
theorem chainCurrentAt_translation (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗) :
    P.chainCurrentAt n m (τ g X) = ψ[0] g (P.chainCurrentAt n m X) := by
  rw [chainCurrentAt, toConfig_expField_translation_hom _ (P.towerTranslationHom n m 0),
    current_translate, LieSpace.projForm1L2_translateForm]
  rfl

/-- **The criticality map is equivariant under the translations of the top lattice** (Supplement
`S-lem:top-taylor` (i), `S-sec:symbols`, "Cosets"): `F₂(τ_g X) = ψ_0(g) F₂(X)`, at every field.
The kernel of `Q(τ_g X) = ψ_{n+1}(g) Q(X) ψ_0(g)⁻¹` is the image under `ψ_0(g)` of that of `Q(X)`,
so that the projections are conjugate, the translations being unitary
(`chainAverageAt_translation`, `IsUnitary.starProjection_ker_linHom_apply`), and the current is
equivariant (`chainCurrentAt_translation`). -/
theorem chainCriticalityMap_translation (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗) :
    P.chainCriticalityMap n m (τ g X) = ψ[0] g (P.chainCriticalityMap n m X) := by
  simp only [chainCriticalityMap, chainAverageAt_translation, chainCurrentAt_translation]
  exact (P.isUnitary_levelBondRep n m _ 0).starProjection_ker_linHom_apply g _ _

/-- **The constraint map is equivariant under the translations of the top lattice** (Core
`def:relative-average-order`, `thm:landau-gauge`; Supplement `S-lem:top-taylor` (i)):
`F₁(τ_g X) = ψ_{n+1}(g) F₁(X)`, at every field: the relative average at `1` commutes with the
translations of the torus sequence (`RetainedGauge.relativeAverage_translate_eq_rowsTranslate`, the
trivial configuration being invariant), which move the rows of the single layer by `g`
(`chainTopRows_rowsTranslate`). -/
theorem chainConstraintMap_translation (g : Multiplicative T⁽ⁿ⁺¹⁾) (X : 𝐗) :
    P.chainConstraintMap n m (τ g X) = ψ[n + 1] g (P.chainConstraintMap n m X) := by
  have hd := P.isoData_chainFineShift (-g.toAdd)
  have hR := RetainedGauge.relativeAverage_translate_eq_rowsTranslate hd RelativeAverage.oneC
    ((PairConcrete.aC (P.chainTorus n m).toSeqDom)⁻¹ • P.chainFineForm n m X)
  rw [RelativeAverage.translate_oneC, map_smul, ← chainFineForm_translation] at hR
  rw [chainConstraintMap, chainConstraintMap, hR, ← map_smul (rowsTranslate hd),
    chainTopRows_rowsTranslate, map_smul (ψ[n + 1] g)]

/-- **The constraint map is equivariant near every field** (`chainConstraintMap_translation`). -/
theorem isEquivariantNear_chainConstraintMap (X₀ : 𝐗) :
    (τ).IsEquivariantNear (ψ[n + 1]) (P.chainConstraintMap n m) X₀ :=
  fun g ↦ .of_forall (P.chainConstraintMap_translation g)

/-- **The criticality map is equivariant near every field** (`chainCriticalityMap_translation`). -/
theorem isEquivariantNear_chainCriticalityMap (X₀ : 𝐗) :
    (τ).IsEquivariantNear (ψ[0]) (P.chainCriticalityMap n m) X₀ :=
  fun g ↦ .of_forall (P.chainCriticalityMap_translation g)

/-- **The current is equivariant near every field** (`chainCurrentAt_translation`). -/
theorem isEquivariantNear_chainCurrentAt (X₀ : 𝐗) :
    (τ).IsEquivariantNear (ψ[0]) (P.chainCurrentAt n m) X₀ :=
  fun g ↦ .of_forall (P.chainCurrentAt_translation g)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
