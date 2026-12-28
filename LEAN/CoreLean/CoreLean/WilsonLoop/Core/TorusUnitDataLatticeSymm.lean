module

public import CoreLean.UnitLatticeIVIsoPairs
public import CoreLean.WilsonLoop.Core.AverageLatticeSymm
public import CoreLean.WilsonLoop.Core.AxialTransport
public import CoreLean.WilsonLoop.Core.GaussianNormalisation
public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
public import CoreLean.WilsonLoop.Core.LayerBondTransport
public import CoreLean.WilsonLoop.Core.SignedPermPairTransport
public import CoreLean.WilsonLoop.Core.SignedPermSequenceAverages
public import CoreLean.WilsonLoop.Core.TorusSequenceIsoData
public import CoreLean.WilsonLoop.Core.UnitMapsLatticeSymm

/-!
# The data of the torus at a transformed configuration

For a symmetry `h` of the block lattice `T^{(n+1)}` of the torus, lifted to the fine lattice as
`ĥ = (S.cells (n + 1)).liftSymm h`, the form `Δ^{(n)}` of the data of the step at the pull-back
`ĥU` reads the operators of the pair `(ĥU, J(ĥU))` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`).  This file sets up the changes of
variables which carry the terms of the form at `U` to those at `ĥU` (`def:grid-maps`(iii), the
remark after it, `lem:permuted-grid-maps`), and states the covariance of the operators of the
pair under them:

* on the `1`-forms of the fine lattice, the pull-back `ĥ^*_U` (`torusFinePullback`);
* on the functions on the bonds of the layers of the old sequence, the pull-back along `ĥ` at the
  averages `M^j(U)` of the pair (`torusLayerPullback`), upstream's transport along the isometry
  `ĥ⁻¹ : x ↦ P x + t` (`SignedPerm.lbTransport`), which permutes the bonds of the layers
  (`isoData_torusFineSymm`);
* on the `0`-forms of the fine lattice and on the functions on `𝐁`, the pull-backs along `ĥ`
  (`torusForm0Pullback`, `torusBPtPullback`), upstream's `iso0` and `isoB`.

## Main definitions

* `CoreLean.WilsonLoop.torusOldSeq`: the old sequence of the step `n` of the torus sequence.
* `CoreLean.WilsonLoop.torusFineSymm`: the lifted symmetry on the fine lattice of the old sequence.
* `CoreLean.WilsonLoop.torusFinePullback`, `torusLayerPullback`, `torusForm0Pullback`,
  `torusBPtPullback`: the changes of variables.

## Main statements

* `CoreLean.WilsonLoop.config_torusUnitData_act`: `V^{(n)}(ĥU) = k V^{(n)}(U)`, `k = h.scale L`
  (`Scales.cast_refineSymm_cells`: `h` acts on `T^{(n)}`, read as the unit lattice of `T^{(n+1)}`,
  as `k`).
* `CoreLean.WilsonLoop.isoData_torusOldSeq`: an isometry with a translation in `T^{(n+1)}` is an
  isometry of the old sequence in upstream's sense.
* `CoreLean.WilsonLoop.isoData_torusFineSymm`, `shift_inv_scale_eq_levelTrans`: `ĥ⁻¹` is an isometry
  of the old sequence in upstream's sense, acting on the layer `n` as `k⁻¹`.
* `CoreLean.WilsonLoop.U_torusUnitData_act`, `gaugeSites_torusUnitData`: the configuration of the
  data at `ĥU` is `ĥ U`; the sites of `𝐆^{(2)}` are all the sites of `T^{(n+1)}`.
* `CoreLean.WilsonLoop.pairLB_torusLayerPullback`, `pairForm1_current_torusUnitData_act`: the
  pairings of the first and second terms of `eq:unit-form` are preserved.
* `CoreLean.WilsonLoop.embed_torusUnitData_act`, `unitC2H_torusUnitData_act`: the embedding
  `B ↦ a_n⁻¹ B` intertwines `k^*_V` and the pull-back of the layers, and so carries `h C̃^{(2)}`.
* `CoreLean.WilsonLoop.averagesTransport_torusUnitData_act`: the averages `Q'`, `Q`, `𝖢^{(2)}`
  of the pair at `ĥU` are the conjugates of those at `U`
  (`SignedPerm.averagesTransport_of_hasMeanTransports`).
* `CoreLean.WilsonLoop.transport_torusUnitData_act`: hence so are all the inputs of the operators
  of the pairs (`SignedPerm.dataTransport`), and
  `CoreLean.WilsonLoop.blockOperator_torusUnitData_act`, `H1_torusUnitData_act`: the operators
  `(Q G_1 Q^*)^{-1} - 𝖺` and `H_1` of the pair at `ĥU` are the conjugates of those at `U`
  (`PairConcrete.Data.Transport.blockOperator_eq`, `H1_eq`).

## Implementation notes

* **The direction.**  Upstream's transport along an isometry `r` is the push-forward,
  `r U = act r⁻¹ U` (`SignedPerm.config_eq_act`); the pull-back along `ĥ` is the push-forward along
  `ĥ⁻¹`, whence the inverse in `torusLayerPullback`.
* **The averages.**  The weights of `torusLayerPullback` are read at the averages `M^j(U)` of the
  pair of the data (on the ball of radius `r`, with the logarithm `logU`), not at upstream's
  holomorphic averages: these are the averages of which the operators of the pair are built, and
  at the scale `n` of the unit lattice the average is `V^{(n)}(U)`, the configuration of `k^*_V`.
* **The general lemmas.**  The lemmas on `LatticeSymm` here (`scale_inv`, `cast_inv`, the
  transports along equalities of sizes) belong with `LatticeSymm`; they are stated here, in their
  general form, to spare the rebuild of its many dependents.

## References

* Core, `def:unit-form`, `def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`,
  `def:landau-operators`(ii), `eq:pairing`, `thm:unit-lattice`(iv)(b), the proof of
  `prop:polarisation`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SequenceIndex SequenceAverages MultiscaleAverages ConcretePairing PairConcrete

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The symmetries of the lattice: transport along equalities of sizes, inverse -/

namespace LatticeSymm

variable {n : ℕ} (h : LatticeSymm n)

/-- The inverse commutes with the transport of the lattice along an equality of sizes. -/
theorem cast_inv {n' : ℕ} (e : n = n') : (h.cast e)⁻¹ = h⁻¹.cast e := by
  subst e
  rfl

/-- The shift of the inverse of a transported symmetry, transported back. -/
theorem cast_symm_inv_shift {n' : ℕ} (e : n = n') :
    ((h.cast e)⁻¹.shift).cast e.symm = h⁻¹.shift := by
  rw [cast_inv, cast_shift, Site.cast_symm_cast]

/-- The pull-back commutes with the transport of the lattice along an equality of sizes. -/
theorem formPullback_cast {n' : ℕ} (e : n = n') (V : Config N n) (A : Form1 N n) :
    Form1.cast e (h.formPullback V A) = (h.cast e).formPullback (V.cast e) (Form1.cast e A) := by
  subst e
  rfl

/-- **The inclusion in the finer lattice commutes with the inverse** (`LatticeSymm.scale_mul`). -/
theorem scale_inv [NeZero n] (r : ℕ) : (h.scale r)⁻¹ = h⁻¹.scale r :=
  (eq_inv_of_mul_eq_one_left (by rw [← scale_mul, inv_mul_cancel, scale_one])).symm

end LatticeSymm

/-- The pull-back of configurations commutes with the transport of the lattice along an equality
of sizes. -/
theorem _root_.CoreLean.Config.cast_act_bond {n n' : ℕ} (e : n = n') (h : LatticeSymm n)
    (U : Config N n) :
    (AverageHolo.act h.bond U).cast e = AverageHolo.act (h.cast e).bond (U.cast e) := by
  subst e
  rfl

/-! ### The symmetries of `T^{(n+1)}` on its unit lattice -/

/-- **A symmetry of `T^{(n+1)}` acts on `T^{(n)}`, read as the unit lattice of `T^{(n+1)}`, as
`x ↦ O x + L t`** (`LatticeSymm.scale`): its refinement to the grid of the cells of the order `n`
(`CubeGrid.refineSymm`) has the shift `L t`, the centre of the block of `t`
(`Scales.centreChild_eq_cast_scaleSite`). -/
theorem Scales.cast_refineSymm_cells {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h : LatticeSymm (S.cellNum (n + 1))) :
    (CubeGrid.refineSymm (S.cells n (by omega)) (S.cells (n + 1) hn) h).cast
      (S.L_mul_cellNum_succ (by omega)).symm = h.scale S.L := by
  ext μ
  · rfl
  · rfl
  · have e := Scales.centreChild_eq_cast_scaleSite (S := S) (n := n) hn h.shift
    change (S.centreChild n hn h.shift).cast (S.L_mul_cellNum_succ (by omega)).symm μ =
      scaleSite S.L h.shift μ
    rw [e, Site.cast_cast, Site.cast_rfl]

/-- **Upstream's coordinates at the scale `n` of the centre of a cube of `T^{(n+1)}`**: the centre
of the cube of `y` reads, on the lattice `T^{(n)}` of `L · cellNum (n + 1)` sites per side, as the
point `L y` (`scaleSite`). -/
theorem DomainSeq.crd_emb_centre_succ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) {n : ℕ} (hn : n + 1 ≤ S.k) (y : Site (S.cellNum (n + 1))) :
    crd D.toSeqDom n (S.emb ((S.cells (n + 1) hn).centre y)) =
      (scaleSite S.L y).cast (D.nn_toSeqDom_eq_L_mul_cellNum hn).symm := by
  have hv := Scales.val_centre_cells hn y
  generalize (S.cells (n + 1) hn).centre y = x at hv ⊢
  unfold scaleSite
  rw [D.crd_emb, Site.cast_natCast]
  funext ν
  rw [hv ν, pow_succ, mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos S.L_pos n)]
  rfl

namespace UnitFormData

variable {L m : ℕ} (d : UnitFormData N L m)

/-- The domain `Ω_D` of the pair of unit-form data is the whole fine lattice. -/
@[simp]
theorem pair_ΩD : d.pair.ΩD = Set.univ :=
  rfl

/-- The constant `𝖺` of the pair of unit-form data is that of the data. -/
@[simp]
theorem pair_aa : d.pair.aa = d.aa :=
  rfl

end UnitFormData

/-! ### The average of the torus data at a transformed configuration -/

section Average

variable {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- The constant `𝖺` of the torus data is `1` (`DomainSeq.stepData`). -/
@[simp]
theorem aa_torusUnitData (U : Config N S.size) : (torusUnitData hG S e he R r n hn U).aa = 1 :=
  rfl

/-- The radius of the logarithm of the torus data is `r`. -/
@[simp]
theorem r_torusUnitData (U : Config N S.size) : (torusUnitData hG S e he R r n hn U).r = r :=
  rfl

/-- The average `V^{(n)}` of the torus data at `U` is `M^n(U)` of the old sequence, read on the
unit lattice of `T^{(n+1)}` (`DomainSeq.config_stepData`). -/
theorem config_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).config =
      unitConfig (RetainedUnit.oldSeq (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n) r
        (U.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n)) n
        ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn) :=
  rfl

/-- The embedding of the torus data does not depend on the configuration
(`DomainSeq.embed_stepData`). -/
theorem embed_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).embed =
      layerEmbed (RetainedUnit.oldSeq (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n) n
        ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn) :=
  rfl

/-- The fine set of the torus data is the set of all the positive bonds of `T^{(n)}`. -/
@[simp]
theorem fine_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets.fine = univ := by
  refine eq_univ_of_forall fun b ↦ mem_union_left _ ?_
  rw [DomainSeq.torus_Ω_of_le le_rfl, Scales.bondsMeeting_univ, map_univ_equiv]
  exact mem_univ b

/-- The coarse set of the torus data is the set of all the positive bonds of `T^{(n+1)}`. -/
@[simp]
theorem coarse_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).sets.coarse = univ := by
  change S.bondsMeeting (n + 1) hn ((DomainSeq.torus S e he R (n + 1) hn).Ω (n + 1)) = univ
  rw [DomainSeq.torus_Ω_of_le le_rfl, Scales.bondsMeeting_univ]

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)

include hr in
/-- **The average `V^{(n)}` of a gauge field with values in `G` has its values in `G`** (Core
`lem:average`(i)). -/
theorem isGField_config_torusUnitData {U : Config N S.size} (hU : LatticeKappa.IsGField G U) :
    LatticeKappa.IsGField G (torusUnitData hG S e he R r n hn U).config := by
  rw [show U = (GField.ofConfig U hU).toConfig from rfl, torusUnitData,
    DomainSeq.config_stepData_toConfig hr]
  exact fun μ x ↦ (_ : G.carrier).2

include hr in
/-- **`V^{(n)}(ĥU) = k V^{(n)}(U)`** (Core `lem:average`(iv) for the averages of the order `n`): for
a symmetry `h` of `T^{(n+1)}`, lifted to the fine lattice as `ĥ`, the average of the order `n` of
the pull-back `ĥU` is the pull-back of that of `U` along `k = h.scale L`
(`fieldAverage_pullback_refineSymm`, `Scales.cast_refineSymm_cells`). -/
theorem config_torusUnitData_act {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (h : LatticeSymm (S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).config =
      AverageHolo.act (h.scale S.L).bond (torusUnitData hG S e he R r n hn U).config := by
  set W := GField.ofConfig U hU
  change ((DomainSeq.torus S e he R (n + 1) hn).stepData r n hn
      (((S.cells (n + 1) hn).liftSymm h).pullback W).toConfig _).config =
    AverageHolo.act (h.scale S.L).bond
      ((DomainSeq.torus S e he R (n + 1) hn).stepData r n hn W.toConfig _).config
  rw [DomainSeq.config_stepData_toConfig hr, DomainSeq.config_stepData_toConfig hr,
    fieldAverage_pullback_refineSymm S hr (Nat.le_succ n) hn h W]
  -- `rw` fails here: `h` is a symmetry of `(S.cells (n + 1) hn).num`, which is `S.cellNum (n + 1)`
  -- only up to unfolding
  erw [LatticeSymm.cast_pullback, Scales.cast_refineSymm_cells]
  rfl

end Average

/-! ### The changes of variables of the torus data -/

section Torus

variable (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (r : ℝ) (n : ℕ)
  (hn : n + 1 ≤ S.k)

/-- The old sequence of the step `n` of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`, the sequence
of the data `torusUnitData` (`DomainSeq.stepData_S`). -/
abbrev torusOldSeq : SeqDom :=
  RetainedUnit.oldSeq (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n

/-- **The lifted symmetry on the fine lattice of the old sequence**: the lift
`ĥ = (S.cells (n + 1)).liftSymm h` of a symmetry `h` of `T^{(n+1)}`, the isometry
`x ↦ O x + L^{n+1} t` of the torus, read on upstream's fine lattice of the old sequence of the step
`n` of the torus sequence. -/
def torusFineSymm (h : LatticeSymm (S.cellNum (n + 1))) :
    LatticeSymm (SequenceAverages.N0 (torusOldSeq S e he R n hn)) :=
  ((S.cells (n + 1) hn).liftSymm h).cast
    ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n)

/-- **The translation of `ĥ⁻¹` is the centre of the cube of the translation of `h⁻¹`**
(`CubeGrid.liftSymm_inv`), read on the fine lattice of the torus. -/
theorem cast_shift_inv_torusFineSymm (h : LatticeSymm (S.cellNum (n + 1))) :
    ((torusFineSymm S e he R n hn h)⁻¹.shift).cast
        (DomainSeq.torus S e he R (n + 1) hn).size_eq_N0.symm =
      (S.cells (n + 1) hn).centre h⁻¹.shift :=
  (LatticeSymm.cast_symm_inv_shift _ _).trans
    (congrArg LatticeSymm.shift (CubeGrid.liftSymm_inv (g := S.cells (n + 1) hn) h)).symm

/-- **An isometry with a translation in `T^{(n+1)}` is an isometry of the old sequence** of the
step `n` of the torus sequence in upstream's sense (`SignedPerm.IsoData`, Core
`thm:unit-lattice`(iv)(b)): the domains of the torus sequence, `𝕋` and `∅`, are invariant under
every isometry of the torus (upstream's `RetainedUnit.isoData_old`, `DomainSeq.torus_mem_Ω_iff`;
the old-sequence companion of `DomainSeq.isoData_torus`). -/
theorem isoData_torusOldSeq (P : RetainedSmallField.SignedPerm)
    {t : Site (SequenceAverages.N0 (torusOldSeq S e he R n hn))}
    (ht : (DomainSeq.torus S e he R (n + 1) hn).toSeqDom.ef t ∈
      (DomainSeq.torus S e he R (n + 1) hn).toSeqDom.TL (n + 1)) :
    P.IsoData (torusOldSeq S e he R n hn) n t :=
  RetainedUnit.isoData_old _ hn P ht fun _ _ ↦ by
    rw [DomainSeq.torus_mem_Ω_iff, DomainSeq.torus_mem_Ω_iff]

/-- **`ĥ⁻¹` is an isometry of the old sequence in upstream's sense** (`SignedPerm.IsoData`, Core
`thm:unit-lattice`(iv)(b)): its translation lies in `T^{(n+1)}` (`isoData_torusOldSeq`). -/
theorem isoData_torusFineSymm (h : LatticeSymm (S.cellNum (n + 1))) :
    (torusFineSymm S e he R n hn h)⁻¹.retainedPerm.IsoData
      (torusOldSeq S e he R n hn) n
      (torusFineSymm S e he R n hn h)⁻¹.shift :=
  isoData_torusOldSeq S e he R n hn _ <| by
    erw [DomainSeq.ef_eq_emb, cast_shift_inv_torusFineSymm]
    exact Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl _)

/-- **On the layer `n`, `ĥ⁻¹` translates by the translation of `k⁻¹`**, `k = h.scale L` the action
of `h` on the unit lattice `T^{(n)}`: upstream's translation of the level `n` (`levelTrans`) of the
translation of `ĥ⁻¹`, the centre of the cube of `h⁻¹(0)`, is the point `L h⁻¹(0)` of `T^{(n)}`
(`DomainSeq.crd_emb_centre_succ`). -/
theorem shift_inv_scale_eq_levelTrans (h : LatticeSymm (S.cellNum (n + 1))) :
    (h.scale S.L)⁻¹.shift = (RetainedSmallField.SignedPerm.levelTrans (torusOldSeq S e he R n hn) n
      (torusFineSymm S e he R n hn h)⁻¹.shift).cast
        ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn) := by
  rw [LatticeSymm.scale_inv]
  change scaleSite S.L h⁻¹.shift = (crd (DomainSeq.torus S e he R (n + 1) hn).toSeqDom n
    ((DomainSeq.torus S e he R (n + 1) hn).toSeqDom.ef _)).cast _
  -- `erw`: the fine lattice of the old sequence is that of the torus sequence up to unfolding
  erw [DomainSeq.ef_eq_emb, cast_shift_inv_torusFineSymm]
  rw [DomainSeq.crd_emb_centre_succ, Site.cast_cast, Site.cast_rfl]

/-- **The pull-back `ĥ^*_U` of the `1`-forms of the fine lattice** (Core `def:grid-maps`(iii)),
read on upstream's fine lattice of the old sequence, at the configuration `U`. -/
def torusFinePullback (h : LatticeSymm (S.cellNum (n + 1))) (U : Config N S.size) :
    Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)) ≃L[ℂ]
      Form1 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)) :=
  (torusFineSymm S e he R n hn h).formPullbackCLE
    (U.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n))

/-- **The pull-back along `ĥ` of the functions on the bonds of the layers of the old sequence**
(Core `def:grid-maps`(iii) on the layers, `lem:permuted-grid-maps`), at the averages `M^j(U)` of
the pair of the data of the step (on the ball of radius `r`, with the logarithm `logU`): upstream's
transport along the isometry `ĥ⁻¹` (`SignedPerm.lbTransport`).  At a bond `c` of the scale `j`
whose orientation `ĥ` reverses, the weight is `-Ad_{M^j(U)(ĥ_* c)}⁻¹`. -/
def torusLayerPullback (h : LatticeSymm (S.cellNum (n + 1))) (U : Config N S.size) :
    (LBond (torusOldSeq S e he R n hn) → Mat) ≃ₗ[ℂ]
      (LBond (torusOldSeq S e he R n hn) → Mat) :=
  (torusFineSymm S e he R n hn h)⁻¹.retainedPerm.lbTransport _
    (isoData_torusFineSymm S e he R n hn h)
    (Mpow (hS _) _ _ (Average.InBall r) Average.logU
      (U.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n)))

variable {S e he R r n hn}

/-- **The pull-back of the layers preserves the pairing** `Σ_c a_c⁴ tr μ(c) μ'(c)`
(`def:landau-operators`(ii); `SignedPerm.pairLB_lbTransport`). -/
theorem pairLB_torusLayerPullback (h : LatticeSymm (S.cellNum (n + 1))) (U : Config N S.size)
    (ν η : LBond (torusOldSeq S e he R n hn) → Mat) :
    pairLB _ N (torusLayerPullback S e he R r n hn h U ν)
      (torusLayerPullback S e he R r n hn h U η) = pairLB _ N ν η :=
  RetainedSmallField.SignedPerm.pairLB_lbTransport _ _ _ ν η

variable (S e he R n hn) in
/-- **The pull-back along `ĥ` of the `0`-forms of the fine lattice**, `λ ↦ λ ∘ ĥ`: upstream's
transport `iso0` along the isometry `ĥ⁻¹` (`SignedPerm.iso0LE`). -/
def torusForm0Pullback (h : LatticeSymm (S.cellNum (n + 1))) :
    Form0 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)) ≃ₗ[ℂ]
      Form0 N (SequenceAverages.N0 (torusOldSeq S e he R n hn)) :=
  (torusFineSymm S e he R n hn h)⁻¹.retainedPerm.iso0LE (torusFineSymm S e he R n hn h)⁻¹.shift

variable (S e he R n hn) in
/-- **The pull-back along `ĥ` of the functions on the points `𝐁` of the old sequence**: upstream's
transport `isoB` along the isometry `ĥ⁻¹`, which permutes the points (`SignedPerm.isoBLE`). -/
def torusBPtPullback (h : LatticeSymm (S.cellNum (n + 1))) :
    (BPt (torusOldSeq S e he R n hn) → Mat) ≃ₗ[ℂ] (BPt (torusOldSeq S e he R n hn) → Mat) :=
  (torusFineSymm S e he R n hn h)⁻¹.retainedPerm.isoBLE _ (isoData_torusFineSymm S e he R n hn h)

/-! ### The terms of the form at the transformed configuration -/

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- The sites of `𝐆^{(2)}` of the torus data are all the sites of `T^{(n+1)}`: the layer
`Γ_{n+1} = Ω_{n+1} \ Ω_{n+2}` of the torus sequence is `𝕋`. -/
@[simp]
theorem gaugeSites_torusUnitData (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn U).gaugeSites = univ := by
  change (DomainSeq.torus S e he R (n + 1) hn).layer (n + 1) hn = univ
  refine eq_univ_of_forall fun y ↦ ?_
  rw [DomainSeq.mem_layer, DomainSeq.torus_Ω_of_le le_rfl,
    DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)]
  simp

/-- **The pair of the data at `ĥU` is at the pulled-back configuration**: on upstream's fine
lattice of the old sequence, the configuration of the data at `ĥU` is `ĥ U`, the pull-back along
the lifted symmetry of the configuration of the data at `U`. -/
theorem U_torusUnitData_act (h : LatticeSymm (S.cellNum (n + 1))) (U : Config N S.size) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).U =
      AverageHolo.act (torusFineSymm S e he R n hn h).bond (torusUnitData hG S e he R r n hn U).U :=
  Config.cast_act_bond _ _ _

/-- **The current of the data at `ĥU` is the pull-back of that at `U`** (Core `eq:current`,
`def:grid-maps`(iii)): at a configuration `U` with values in `G`, `J(ĥU) = ĥ^*_U J(U)` on the fine
lattice of the old sequence (`LatticeSymm.current_act`). -/
theorem J_torusUnitData_act [NeZero N] {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    (h : LatticeSymm (S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).J =
      torusFinePullback S e he R n hn h U (torusUnitData hG S e he R r n hn U).J := by
  change Form1.cast _
      (current _ hG (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)) =
    (torusFineSymm S e he R n hn h).formPullback (U.cast _) (Form1.cast _ (current _ hG U))
  rw [LatticeSymm.current_act _ _ hG hU, LatticeSymm.formPullback_cast]
  rfl

/-- **The current pairing is preserved** (Core `eq:pairing`, `eq:current`, `def:grid-maps`(iii)):
at a configuration `U` with values in `G`, the current of `ĥU` is the pull-back `ĥ^*_U J(U)`
(`LatticeSymm.current_act`), so that `⟨ĥ^*_U A, J(ĥU)⟩ = ⟨A, J(U)⟩` for every `1`-form `A` of the
fine lattice (`LatticeSymm.pairForm1_formPullback`). -/
theorem pairForm1_current_torusUnitData_act [NeZero N] {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) (h : LatticeSymm (S.cellNum (n + 1)))
    (A : Form1 N (SequenceAverages.N0 (torusUnitData hG S e he R r n hn U).S)) :
    pairForm1 (aC (torusUnitData hG S e he R r n hn U).S) (torusFinePullback S e he R n hn h U A)
        (torusUnitData hG S e he R r n hn
          (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).J =
      pairForm1 (aC (torusUnitData hG S e he R r n hn U).S) A
        (torusUnitData hG S e he R r n hn U).J := by
  rw [J_torusUnitData_act hG hU h]
  exact LatticeSymm.pairForm1_formPullback _ _ _ _ _

/-- **The embedding intertwines the pull-backs** (Core `def:unit-form`, `def:grid-maps`(iii)): the
embedding `B ↦ a_n⁻¹ B` of the forms of the unit lattice `T^{(n)}` in the functions on the bonds of
the layers of the old sequence carries the pull-back `k^*_V B`, `k = h.scale L`,
`V = V^{(n)}(U)`, to the pull-back of the layers along `ĥ`: `a_n⁻¹ k^*_V B = ĥ^* (a_n⁻¹ B)`.  The
layers of the old sequence of the torus are the bonds of `T^{(n)}`, on which `ĥ` acts as `k`, and
the weights of both pull-backs are read at `V = M^n(U)`
(`LatticeSymm.layerEmbed_formPullback_unitConfig`, `shift_inv_scale_eq_levelTrans`). -/
theorem embed_torusUnitData_act (h : LatticeSymm (S.cellNum (n + 1))) (U : Config N S.size)
    (B : Form1 N (S.L * S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).embed
        ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config B) =
      torusLayerPullback S e he R r n hn h U ((torusUnitData hG S e he R r n hn U).embed B) :=
  LatticeSymm.layerEmbed_formPullback_unitConfig (h.scale S.L) (torusOldSeq S e he R n hn)
    (isoData_torusFineSymm S e he R n hn h)
    ((DomainSeq.torus S e he R (n + 1) hn).nn_toSeqDom_eq_L_mul_cellNum hn)
    (shift_inv_scale_eq_levelTrans S e he R n hn h) r
    (U.cast ((DomainSeq.torus S e he R (n + 1) hn).size_eq_N0_oldSeq n)) B

section Maps

variable [CompactSpace G.carrier] (hr : G.IsLogRadius r)

include hr in
/-- **`h C̃^{(2)}` is carried by the pull-backs** (Core `def:unit-form`, `def:unit-average`,
`lem:permuted-grid-maps`): the second argument of the current term of `eq:unit-form` at `ĥU`, at
the pulled-back forms `k^*_V B`, `k^*_V B'`, is the pull-back of the layers along `ĥ` of that at
`U` (`unitC2Bilin_pullback`, `unitH_pullback` at all the bonds of `T^{(n+1)}`,
`embed_torusUnitData_act`), wherever `h` carries the left side of `eq:unit-average` at
`V = V^{(n)}(U)` (`LatticeSymm.IsUnitAvgLogCovariant`: where the loops of `V` lie strictly inside
the ball, `unitAvgLog_pullback`, and for the translations at every `U`,
`isUnitAvgLogCovariant_translation`). -/
theorem unitC2H_torusUnitData_act {U : Config N S.size} (hU : LatticeKappa.IsGField G U)
    {h : LatticeSymm (S.cellNum (n + 1))}
    (hF : h.IsUnitAvgLogCovariant r S.L (torusUnitData hG S e he R r n hn U).config)
    (B B' : Form1 N (S.L * S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).embed
        (unitH r S.L (torusUnitData hG S e he R r n hn
            (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).config univ
          (unitC2Bilin r S.L (torusUnitData hG S e he R r n hn
              (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).config
            ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config B)
            ((h.scale S.L).formPullback (torusUnitData hG S e he R r n hn U).config B'))) =
      torusLayerPullback S e he R r n hn h U ((torusUnitData hG S e he R r n hn U).embed
        (unitH r S.L (torusUnitData hG S e he R r n hn U).config univ
          (unitC2Bilin r S.L (torusUnitData hG S e he R r n hn U).config B B'))) := by
  rw [config_torusUnitData_act hG hr hU h, unitC2Bilin_pullback hF,
    unitH_pullback S.odd_L hF (cs := univ) (cs' := univ) fun _ ↦ by simp only [mem_univ]]
  exact embed_torusUnitData_act hG h U _

end Maps

/-- **Every point of `𝐁` of the old sequence of the torus starts a bond of the layers in every
direction** (Core `def:sequence`, `eq:layers`, `def:weights`(i), `def:operators`, the old sequence
of `def:step-setting`): the domains `Ω_j` of the old sequence of the step `n` are the torus for
`j ≤ n` and empty above, so the points of the determining set `𝐁 = ⨆_j Γ_j` are those of the
layer `Γ_n`, and the bonds from them leave no domain `Ω_{n+1}`, so that they are bonds of the
layers (`𝐁_1`). -/
theorem isLayerBond_torusOldSeq_of_mem_detSet {y : ℕ × Tor (ellT S.L S.mT)}
    (hy : y ∈ (torusOldSeq S e he R n hn).detSet) (κ : Fin 4) :
    IsLayerBond (torusOldSeq S e he R n hn) (y.1, y.2, κ) := by
  obtain ⟨hk, ⟨hΩ, hT⟩, hΩ'⟩ := hy
  have hlt : n < y.1 + 1 := by
    by_contra hle
    refine hΩ' ?_
    rw [RetainedUnit.oldSeq_Ω_le _ (Nat.le_of_not_lt hle)]
    change y.2 ∈ S.toTorus ((DomainSeq.torus S e he R (n + 1) hn).Ω (y.1 + 1))
    rw [DomainSeq.torus_Ω_of_le (by omega), Scales.toTorus_univ]
    trivial
  refine ⟨hk, hT, Or.inl hΩ, hΩ', ?_⟩
  rw [RetainedUnit.oldSeq_Ω_gt _ hlt]
  exact fun h ↦ h

variable [NeZero N] [CompactSpace G.carrier]

omit [NeZero N] in
/-- **The averages of the pair at `ĥU` are the pull-backs of those at `U`** (Core
`def:operators`(ii), `def:landau-operators`(iii), `lem:average`(iv), `def:grid-maps`(iii) and the
remark after it, `lem:permuted-grid-maps`): in the regime of `unitForm_torusUnitData_act`, the
operators `Q'`, `Q` and `𝖢^{(2)}` of the pair at `ĥU` are those at `U` conjugated by the
pull-backs along `ĥ` of the `0`-forms, of the `1`-forms at `U`, of the functions on `𝐁` and of the
functions on the bonds of the layers at the averages `M^j(U)`
(`SignedPerm.averagesTransport_of_hasMeanTransports` at the isometry `ĥ⁻¹`).  The bound on the
loops of `V^{(n)}(U)` in the regime of `unitForm_torusUnitData_act` is not needed. -/
theorem averagesTransport_torusUnitData_act (hr : G.IsLogRadius r) {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (h : LatticeSymm (S.cellNum (n + 1)))
    (hd' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).HasMeanTransports) :
    -- `S` explicit: inferred from the pair at `U`, the kernel would check `d'.S ≡ d.S` by
    -- unifying `U` with `ĥU` (deterministic timeout); both unfold quickly to `torusOldSeq`.
    Data.AveragesTransport (S := torusOldSeq S e he R n hn)
      (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair
      (torusForm0Pullback S e he R n hn h) (torusFinePullback S e he R n hn h U).toLinearEquiv
      (torusBPtPullback S e he R n hn h) (torusLayerPullback S e he R r n hn h U) := by
  rw [torusFinePullback, LatticeSymm.formPullbackCLE_eq_isoFormCLE]
  exact RetainedSmallField.SignedPerm.averagesTransport_of_hasMeanTransports _ _
    (isoData_torusFineSymm S e he R n hn h) hr rfl rfl rfl rfl
    ((LatticeKappa.isGField_cast _).2 hU)
    ((U_torusUnitData_act (r := r) hG h U).trans (LatticeSymm.act_bond_eq_config _ _)) hd.pair
    hd'.pair

/-- **The inputs of the operators of the pairs are carried by the pull-backs along `ĥ`** (Core
`def:landau-operators`, `def:grid-maps`(iii), `lem:permuted-grid-maps`, the proof of
`thm:unit-lattice`(iv)(b)): in the regime of `unitForm_torusUnitData_act`, the pull-backs along
`ĥ` of the `0`-forms, of the `1`-forms at `U`, of the functions on `𝐁` and of the functions on the
bonds of the layers at the averages `M^j(U)` intertwine the inputs of the operators of the pairs
at `U` and at `ĥU` (`SignedPerm.dataTransport` at the isometry `ĥ⁻¹`,
`averagesTransport_torusUnitData_act`). -/
theorem transport_torusUnitData_act (hr : G.IsLogRadius r) {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (h : LatticeSymm (S.cellNum (n + 1)))
    (hd' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).HasMeanTransports) :
    -- `S` explicit, as in `averagesTransport_torusUnitData_act` (kernel timeout otherwise).
    Data.Transport (S := torusOldSeq S e he R n hn) hG (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair
      (torusForm0Pullback S e he R n hn h) (torusFinePullback S e he R n hn h U).toLinearEquiv
      (torusBPtPullback S e he R n hn h) (torusLayerPullback S e he R r n hn h U) := by
  have hav := averagesTransport_torusUnitData_act hG hr hU hd h hd'
  rw [torusFinePullback, LatticeSymm.formPullbackCLE_eq_isoFormCLE] at hav ⊢
  refine RetainedSmallField.SignedPerm.dataTransport _ _ (isoData_torusFineSymm S e he R n hn h) hG
    ((LatticeKappa.isGField_cast _).2 hU) ?_ ?_ ?_ ?_ (fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩)
    _ (fun c ↦ GaugeGroup.carrier_le_lieCStabilizer
      (MultiscaleAverages.isGField_Mpow_inBall hr c.2.1 ((LatticeKappa.isGField_cast _).2 hU) _ _))
    hav
  · exact (U_torusUnitData_act (r := r) hG h U).trans (LatticeSymm.act_bond_eq_config _ _)
  · exact (J_torusUnitData_act (r := r) hG hU h).trans (LatticeSymm.formPullback_eq_isoForm _ _ _)
  · rw [UnitFormData.pair_aa, UnitFormData.pair_aa, aa_torusUnitData, aa_torusUnitData]
  · rw [UnitFormData.pair_ΩD, UnitFormData.pair_ΩD]
    rfl

/-- **`(Q G_1 Q^*)^{-1} - 𝖺` is covariant under the symmetries of `T^{(n+1)}`** (Core
`def:landau-operators`, `def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`,
`thm:unit-lattice`(iv)(b)): the operator of the first term of `eq:unit-form` at the pair of `ĥU` is
the conjugate of that at the pair of `U` by the pull-back of the layers along `ĥ`, in the regime
of `unitForm_torusUnitData_act` (values in `G`, mean transports at `U` and at `ĥU`; the bound on
the loops of `V^{(n)}(U)` is not needed): `transport_torusUnitData_act` and
`PairConcrete.Data.Transport.blockOperator_eq`. -/
theorem blockOperator_torusUnitData_act (hr : G.IsLogRadius r) {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (h : LatticeSymm (S.cellNum (n + 1)))
    (hd' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).HasMeanTransports) :
    blockOperator hG _ (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair =
      (torusLayerPullback S e he R r n hn h U).conj
        (blockOperator hG _ (torusUnitData hG S e he R r n hn U).pair) :=
  (transport_torusUnitData_act hG hr hU hd h hd').blockOperator_eq

/-- **`H_1` is covariant under the symmetries of `T^{(n+1)}`** (Core `def:landau-operators`,
`def:grid-maps`(iii) and the remark after it, `lem:permuted-grid-maps`, `thm:unit-lattice`(iv)(b)):
`H_1` at the pair of `ĥU` is that at the pair of `U` conjugated by the pull-back of the layers
along `ĥ` and the pull-back `ĥ^*_U` of the `1`-forms of the fine lattice, in the regime of
`unitForm_torusUnitData_act`: `transport_torusUnitData_act` and
`PairConcrete.Data.Transport.H1_eq`. -/
theorem H1_torusUnitData_act (hr : G.IsLogRadius r) {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (hd : (torusUnitData hG S e he R r n hn U).HasMeanTransports)
    (h : LatticeSymm (S.cellNum (n + 1)))
    (hd' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).HasMeanTransports) :
    H1 _ hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm h).bond U)).pair =
      (torusLayerPullback S e he R r n hn h U).arrowCongr
        (torusFinePullback S e he R n hn h U).toLinearEquiv
        (H1 _ hG (torusUnitData hG S e he R r n hn U).pair) :=
  (transport_torusUnitData_act hG hr hU hd h hd').H1_eq

end Torus

end WilsonLoop

end CoreLean
