module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.FormPullback
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance
public import CoreLean.WilsonLoop.Core.SequenceTranslation
public import CoreLean.WilsonLoop.Core.TorusSequenceIsoData

/-!
# The translations of the torus sequence on the rows of the layers

The translations of a block lattice `T^{(p)}` of the torus, lifted to the fine lattice, are
isometries of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p` in upstream's sense
(`RetainedSmallField.SignedPerm.IsoData`, Core `thm:unit-lattice`(iv)(b)), and they act on the
rows of the fields of `𝔤` of the layers (`DomainSeq.lieRows`, `DomainSeq.layerRows`) by the
translation of the bonds of the layers (`SignedPerm.lbEquiv`): the rows of the translate `θB` of a
field `B` of `T^{(p)}` are those of `B` moved along the translation of the bonds
(Supplement `S-lem:top-taylor`(i), `S-sec:symbols`).

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.act_liftSymm_translation_inv`: the lifted translations,
  inverted.
* `CoreLean.WilsonLoop.LatticeSymm.formPullback_translation`: the pull-back of the forms along a
  translation is `StraightExtension.translateForm`.
* `CoreLean.WilsonLoop.DomainSeq.lbondSite_lbEquiv_idPerm`: a translation of the sequence moves the
  first end `y` of a bond of the layer `Γ_j` to `y + t_j`.
* `CoreLean.WilsonLoop.DomainSeq.lbEquiv_idPerm_toLBond`: it moves the bond `(μ, y)` of the layer
  `Γ_j` to `(μ, y + t_j)`.
* `CoreLean.WilsonLoop.DomainSeq.layerRows_fieldEquiv_translation`: the rows of the translate
  `θ_a B` of a field of `T^{(j)}` are the rows of `B` moved along the translation of the bonds,
  when the translation of the level `j` is `a`.
* `CoreLean.WilsonLoop.DomainSeq.layerRows_torus_fieldEquiv_translation`: on the torus sequence,
  for the lift of the translation by `a` of `T^{(p)}`.

## References

* Core `thm:unit-lattice`(iv)(b), `def:sequence`.
* Supplement `S-lem:top-taylor`(i), `S-sec:symbols`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **The pull-back of the `1`-forms along a translation is the translation of the forms by the
opposite vector**: `(θ_t)^*_V B = B(· + t)`, at every configuration `V` (`formPullback`, Core
`def:grid-maps`(iii)). -/
theorem LatticeSymm.formPullback_translation {N n : ℕ} (t : Site n) (V : Config N n) :
    (LatticeSymm.translation t).formPullback V =
      (StraightExtension.translateForm (-t)).toLinearMap := by
  refine LinearMap.ext fun B ↦ funext fun μ ↦ funext fun x ↦ ?_
  rw [LatticeSymm.formPullback_apply_eq_orientedForm]
  simp only [LatticeSymm.bond, orientedForm, LatticeSymm.translation, Equiv.refl_apply,
    beq_self_eq_true, ite_true, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    StraightExtension.translateForm_apply, sub_neg_eq_add]
  exact congrArg (B μ) (LatticeSymm.translation_site t x)

/-- **The pull-back along the inverse of the lift of a translation is the translate by the centre of
its vector**: the lift of the translation by `u` is the translation by the centre `ū` of `u`
(`CubeGrid.liftSymm_translation`), and the pull-back along the translation by `-ū` is upstream's
translate by `ū` (`LatticeSymm.act_translation`). -/
theorem CubeGrid.act_liftSymm_translation_inv {N n : ℕ} [NeZero n] (g : CubeGrid n) (u : g.Idx)
    (U : Config N n) :
    AverageHolo.act (g.liftSymm (LatticeSymm.translation u))⁻¹.bond U =
      StraightExtension.translate U (g.centre u) := by
  rw [CubeGrid.liftSymm_translation, LatticeSymm.translation_inv, LatticeSymm.act_translation,
    neg_neg]

open Lattices SequenceIndex SequenceAverages RetainedSmallField SignedPerm
  _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- The point of the fine lattice of `D.toSeqDom` of the centre of a cell of `T^{(j)}` lies in
`T^{(j)}`. -/
theorem ef_cast_centre_mem_TL (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k)
    (a : Site (S.cellNum j)) :
    D.toSeqDom.ef (((S.cells j hj).centre a).cast D.size_eq_N0) ∈ D.toSeqDom.TL j := by
  rw [ef_cast_eq_emb]
  exact Scales.emb_mem_T_iff.2 (CubeGrid.inLat_centre (g := S.cells j hj) rfl a)

/-- **The translation of the level `j` of the centre of a cell `a` of `T^{(j)}` is `a`**
(upstream's `levelTrans`). -/
theorem levelTrans_cast_centre (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k)
    (a : Site (S.cellNum j)) :
    levelTrans D.toSeqDom j (((S.cells j hj).centre a).cast D.size_eq_N0) =
      a.cast (Scales.cellNum_eq_nn hj) := by
  rw [levelTrans, ef_cast_eq_emb, D.crd_emb_centre hj]

variable {D : DomainSeq S e he R}

section Rows

variable {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ}

/-- The row of a field `B` of `T^{(j)}` at a bond `(y, μ)` of the layer `Γ_j` is `B(μ, y)`. -/
theorem layerRows_apply_of_scale_eq (B : Fin 4 × Site (S.cellNum j) → LieSpace hG)
    {c : LBond D.toSeqDom} (hc : c.scale = j) :
    D.layerRows hG j B c = LieSpace.val (B (c.1.2.2, (D.lbondSite c).cast (congrArg _ hc))) := by
  subst hc
  rw [layerRows_apply, lieRows_apply, Pi.single_eq_same, Site.cast_rfl]

/-- The rows of a field of `T^{(j)}` vanish on the layers `Γ_i`, `i ≠ j`. -/
theorem layerRows_apply_of_scale_ne (B : Fin 4 × Site (S.cellNum j) → LieSpace hG)
    {c : LBond D.toSeqDom} (hc : c.scale ≠ j) : D.layerRows hG j B c = 0 := by
  rw [layerRows_apply, lieRows_apply, Pi.single_eq_of_ne hc]
  rfl

end Rows

variable {J : ℕ} {t : Site (SequenceAverages.N0 D.toSeqDom)} (hd : idPerm.IsoData D.toSeqDom J t)

/-- **A translation of the sequence moves the first end `y` of a bond of the layer `Γ_j` to
`y + t_j`**, `t_j` the translation of the level `j` (`levelTrans`), read on `T^{(j)}`. -/
theorem lbondSite_lbEquiv_idPerm (c : LBond D.toSeqDom) :
    D.lbondSite (idPerm.lbEquiv D.toSeqDom hd c) = D.lbondSite c +
      (levelTrans D.toSeqDom c.scale t).cast (Scales.cellNum_eq_nn (j := c.scale) c.2.1).symm := by
  change (crd D.toSeqDom c.1.1 (idPerm.lbEquiv D.toSeqDom hd c).1.2.1).cast _ = _
  rw [(lbEquiv_idPerm_coords hd c).2]
  exact Site.cast_add _ _ _

/-- **A translation of the sequence moves the bond `(μ, y)` of the layer `Γ_j` to `(μ, y + t_j)`**,
`t_j` the translation of the level `j` (`levelTrans`), read on `T^{(j)}`
(`lbondSite_lbEquiv_idPerm`). -/
theorem lbEquiv_idPerm_toLBond {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j))
    (hb : b ∈ D.layerBonds j hj)
    (hb' : (b.1, b.2 + (levelTrans D.toSeqDom j t).cast
      (Scales.cellNum_eq_nn hj).symm) ∈ D.layerBonds j hj) :
    idPerm.lbEquiv D.toSeqDom hd (D.toLBond hj b hb) = D.toLBond hj _ hb' := by
  have hs := lbondSite_lbEquiv_idPerm hd (D.toLBond hj b hb)
  rw [lbondSite_toLBond] at hs
  have hμ := (lbEquiv_idPerm_coords hd (D.toLBond hj b hb)).1
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ hμ))
  rw [← D.emb_centre_lbondSite (idPerm.lbEquiv D.toSeqDom hd (D.toLBond hj b hb))]
  exact congrArg (fun y ↦ S.emb ((S.cells j hj).centre y)) hs

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The rows of the translate `θ_a B` of a field of `T^{(j)}` are those of `B` moved along the
translation of the bonds of the layers** (Supplement `S-lem:top-taylor`(i)), when the translation
of the sequence acts on the level `j` as the translation by `a`. -/
theorem layerRows_fieldEquiv_translation {j : ℕ} (hj : j ≤ S.k) (a : Site (S.cellNum j))
    (ha : levelTrans D.toSeqDom j t = a.cast (Scales.cellNum_eq_nn hj))
    (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    D.layerRows hG j ((LatticeSymm.translation a).fieldEquiv _ B) =
      D.layerRows hG j B ∘ (idPerm.lbEquiv D.toSeqDom hd).symm := by
  funext c'
  obtain ⟨c, rfl⟩ := (idPerm.lbEquiv D.toSeqDom hd).surjective c'
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hc : c.scale = j
  · subst hc
    rw [layerRows_apply_of_scale_eq (j := c.scale) _ (c := idPerm.lbEquiv D.toSeqDom hd c) rfl,
      layerRows_apply_of_scale_eq _ rfl, LatticeSymm.fieldEquiv_translation,
      permField_apply]
    have hs : D.lbondSite (idPerm.lbEquiv D.toSeqDom hd c) = D.lbondSite c + a := by
      rw [lbondSite_lbEquiv_idPerm, ha, Site.cast_cast, Site.cast_rfl]
    have hμ := (lbEquiv_idPerm_coords hd c).1
    simp only [Units.val_one, Pi.one_apply, one_smul]
    congr 2
    rw [Equiv.symm_apply_eq, translateBond_apply]
    exact Prod.ext hμ (hs.trans (add_comm _ _))
  · rw [layerRows_apply_of_scale_ne _ (c := idPerm.lbEquiv D.toSeqDom hd c) hc,
      layerRows_apply_of_scale_ne _ hc]

/-- **On the torus sequence, the rows of the translate `θ_a B` of a field of `T^{(p)}` are those of
`B` moved along the lift of the translation by `a`** (Supplement `S-lem:top-taylor`(i)): the lift
`x ↦ x + ā`, `ā` the centre of the cell `a`, is an isometry of the torus sequence of the order `p`
(`isoData_torus`, `Core/TorusSequenceIsoData.lean`) which acts on `T^{(p)}` as the translation
by `a`. -/
theorem layerRows_torus_fieldEquiv_translation {p : ℕ} (hp : p ≤ S.k) (a : Site (S.cellNum p))
    (B : Fin 4 × Site (S.cellNum p) → LieSpace hG) :
    (torus S e he R p hp).layerRows hG p ((LatticeSymm.translation a).fieldEquiv _ B) =
      (torus S e he R p hp).layerRows hG p B ∘
        (idPerm.lbEquiv _ (isoData_torus idPerm hp (ef_cast_centre_mem_TL _ hp a))).symm :=
  layerRows_fieldEquiv_translation _ hG hp a (levelTrans_cast_centre _ hp a) B

end DomainSeq

end WilsonLoop

end CoreLean
