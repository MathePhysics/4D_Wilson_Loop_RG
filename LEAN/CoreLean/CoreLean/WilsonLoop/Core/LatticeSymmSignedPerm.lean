module

public import CoreLean.UnitLatticeIVLandau
public import CoreLean.WilsonLoop.Core.AvgLoopsLtIn
public import CoreLean.WilsonLoop.Core.FormPullbackEquiv
public import CoreLean.WilsonLoop.Core.GaussianNormalisation
public import CoreLean.WilsonLoop.Core.LayerBondTransport
public import CoreLean.WilsonLoop.Core.MeanTransportsAverages
public import CoreLean.WilsonLoop.Core.SymbolBridges
public import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The symmetries of the lattice as upstream's isometries `(P, t)`

A symmetry `h(x) = O x + t` of the lattice (`LatticeSymm`, [WL] before `cor:symmetries`) is the
datum of a signed permutation of the axes and a translation.  Upstream's proof of Core
`thm:unit-lattice`(iv)(b) (the covariance of the operators of the unit lattice under the isometries
of the torus, `UnitLatticeIVIso.lean`, `UnitLatticeIVLandau.lean`) works with the same isometries,
written as a pair `(P, t)` of a signed permutation `P : RetainedSmallField.SignedPerm` and a
translation `t`, `x ↦ P x + t`.  This file identifies the two descriptions and their actions, so
that upstream's covariance theorems (`SignedPerm.H1_config`, `SignedPerm.firstOpGen_config`,
`SignedPerm.trans_config`, …) apply to the statements made with `LatticeSymm`.

The two conventions differ in one respect: upstream transports a configuration forward,
`(rU)(rb) = U(b)` (`SignedPerm.config`, the Core's `r_*` of `def:grid-maps`(iii)), while
`LatticeSymm.pullback` and `AverageHolo.act h.bond` pull it back, `(hU)(b) = U(hb)` ([WL] before
`lem:lattice-invariance`).  So the pull-back along `h` is upstream's transport along `h⁻¹`
(`LatticeSymm.act_bond_eq_config`), and the same holds for the `1`-forms
(`LatticeSymm.formPullback_eq_isoForm`).

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.retainedPerm`: the signed permutation `P` of `h = (P, t)`.
* `CoreLean.RetainedSmallField.SignedPerm.toLatticeSymm`: the symmetry `x ↦ P x + t`.
* `CoreLean.WilsonLoop.LatticeSymm.equivRetained`: the symmetries of the lattice are the pairs
  `(P, t)`.
* `CoreLean.RetainedSmallField.SignedPerm.isoLBCLE`: upstream's transport `isoLB` of the functions
  on the bonds of the layers, as a continuous linear equivalence: the transport `lbTransport` at
  upstream's holomorphic averages.
* `CoreLean.WilsonLoop.AgreesAtLayer`: a configuration of the unit lattice is upstream's holomorphic
  average `Mⁿ` at the bonds of the layer `n`.

## Main statements

* `CoreLean.WilsonLoop.LatticeSymm.retainedPerm_apply_add_shift`,
  `retainedPerm_inv_sub_shift`: the actions on the sites agree.
* `CoreLean.WilsonLoop.LatticeSymm.isoBondInv_retainedPerm`, `bondImg_retainedPerm`: the actions on
  the oriented and on the positive bonds agree (upstream's `r⁻¹` is the action of `h⁻¹`).
* `CoreLean.WilsonLoop.LatticeSymm.act_bond_eq_config`, `GField.toConfig_pullback_eq_config`:
  the pull-back of the configurations along `h` is upstream's transport along `h⁻¹`.
* `CoreLean.WilsonLoop.LatticeSymm.formPullback_eq_isoForm`, `formPullbackCLE_eq_isoFormCLE`: the
  pull-back of the `1`-forms is upstream's transport `isoForm` along `h⁻¹` (Core
  `def:grid-maps`(iii)); `SignedPerm.isoFormCLE_symm_apply`: the inverse of upstream's transport.
* `CoreLean.WilsonLoop.LatticeSymm.formWeight_eq_negAdEquiv`: the weight of the pull-back at a
  reversed bond is upstream's `negAdEquiv`.
* `CoreLean.WilsonLoop.LatticeSymm.pairForm1_formPullback`: the pull-back preserves the pairing of
  the `1`-forms (upstream's `SignedPerm.pairForm1_isoForm`).
* `CoreLean.RetainedSmallField.SignedPerm.isoLBCLE_apply`, `isoLBCLE_symm_apply`,
  `pairLB_isoLBCLE`: the transport of the functions on the bonds of the layers, its inverse, and
  the invariance of their pairing (upstream's `SignedPerm.pairLB_isoLB`).
* `CoreLean.RetainedSmallField.SignedPerm.lbEquiv_coords`: the image of a bond of the layers is
  the image `bondImg` of the bond of its level.
* `CoreLean.RetainedSmallField.SignedPerm.layerEmbed_lbTransport`,
  `CoreLean.WilsonLoop.LatticeSymm.layerEmbed_formPullback`: the embedding `layerEmbed` of the
  forms of the unit lattice in the functions on the bonds of the layers (Core `def:unit-form`)
  carries the pull-back of the forms at `V` to the transport `lbTransport` at configurations `V_j`
  of the levels, `V_n` being `V` at the layer `n`; `layerEmbed_isoForm` (upstream's averages,
  under `AgreesAtLayer`) and `LatticeSymm.layerEmbed_formPullback_unitConfig` (the averages of
  the Core, `V = V^{(n)}`) are the two cases.
* `CoreLean.WilsonLoop.agreesAtLayer_torusUnitData`: the average `V^{(n)}` of the torus data
  agrees with upstream's at the layer `n` where the transports read by its pair are means.

## Implementation notes

* **Signs.**  Upstream's `neg μ = true` means `ε_μ = -1`, the `sign μ = true` of `LatticeSymm` means
  `ε_μ = 1`; both use `(P x)_{σ μ} = ε_μ x_μ` (`Core/SymbolBridges.lean`).
* **Directions.**  The bridges are stated in the direction in which the statements about
  `LatticeSymm` are rewritten into upstream's: `act h.bond U = P'.config t' U` and
  `h.formPullback V B = isoForm P' t' V B` for `(P', t')` the pair of `h⁻¹`.  For a pair `(P, t)`
  given first, `SignedPerm.config_eq_act_toLatticeSymm` and `SignedPerm.isoForm_eq_formPullback`
  go the other way.

## References

* [WL], the paragraphs before `cor:symmetries` and `lem:lattice-invariance`; Core
  `def:grid-maps`(iii), `thm:unit-lattice`(iv)(b), `lem:permuted-grid-maps`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The correspondence -/

namespace WilsonLoop.LatticeSymm

variable (h : LatticeSymm n)

/-- **The signed permutation of a symmetry** `h(x) = P x + t`, as upstream's
`RetainedSmallField.SignedPerm`: the permutation `σ` of `h`, with `neg μ` where `ε_μ = -1`.  The
name follows upstream's namespace `RetainedSmallField`, to tell it from the linear part
`LatticeSymm.linearPart` in `SignedPerm (Fin 4)`. -/
def retainedPerm : RetainedSmallField.SignedPerm := ⟨h.perm, fun μ ↦ !h.sign μ⟩

@[simp] theorem retainedPerm_σ : h.retainedPerm.σ = h.perm := rfl

@[simp] theorem retainedPerm_neg (μ : Fin 4) : h.retainedPerm.neg μ = !h.sign μ := rfl

/-- The permutation of the inverse is `σ⁻¹`. -/
@[simp] theorem inv_retainedPerm_σ : h⁻¹.retainedPerm.σ = h.perm.symm := rfl

/-- The signs of the inverse: `ε^{h⁻¹}_ν = ε^h_{σ⁻¹ ν}`. -/
@[simp] theorem inv_retainedPerm_neg (ν : Fin 4) :
    h⁻¹.retainedPerm.neg ν = !h.sign (h.perm.symm ν) :=
  rfl

/-- The signed permutation of a symmetry is its linear part (`LatticeSymm.linearPart`), read in
`SignedPerm (Fin 4)` by `SignedPerm.equivSignedPerm`. -/
theorem equivSignedPerm_retainedPerm :
    RetainedSmallField.SignedPerm.equivSignedPerm h.retainedPerm = h.linearPart := by
  ext μ
  · rfl
  · rw [RetainedSmallField.SignedPerm.equivSignedPerm_apply,
      RetainedSmallField.SignedPerm.toSignedPerm_sign, linearPart_sign]
    cases hs : h.sign μ <;> simp [hs, signUnit]

end WilsonLoop.LatticeSymm

namespace RetainedSmallField.SignedPerm

/-- **The symmetry `x ↦ P x + t` of the lattice** of a signed permutation `P` and a translation
`t`: the permutation of `P`, with `ε_μ = 1` where `neg μ` fails. -/
def toLatticeSymm (P : SignedPerm) (t : Site n) : WilsonLoop.LatticeSymm n :=
  ⟨P.σ, fun μ ↦ !P.neg μ, t⟩

@[simp] theorem toLatticeSymm_perm (P : SignedPerm) (t : Site n) : (P.toLatticeSymm t).perm = P.σ :=
  rfl

@[simp] theorem toLatticeSymm_sign (P : SignedPerm) (t : Site n) (μ : Fin 4) :
    (P.toLatticeSymm t).sign μ = !P.neg μ :=
  rfl

@[simp] theorem toLatticeSymm_shift (P : SignedPerm) (t : Site n) : (P.toLatticeSymm t).shift = t :=
  rfl

@[simp]
theorem retainedPerm_toLatticeSymm (P : SignedPerm) (t : Site n) :
    (P.toLatticeSymm t).retainedPerm = P := by
  obtain ⟨σ, neg⟩ := P
  simp only [WilsonLoop.LatticeSymm.retainedPerm, toLatticeSymm, Bool.not_not]

/-- Without translation, `x ↦ P x` is the signed permutation `LatticeSymm.signedPerm`. -/
theorem toLatticeSymm_zero (P : SignedPerm) :
    P.toLatticeSymm (0 : Site n) = WilsonLoop.LatticeSymm.signedPerm P.σ fun μ ↦ !P.neg μ :=
  rfl

/-- Without translation, `x ↦ P x` is the symmetry `LatticeSymm.ofSignedPerm` of the signed
permutation `P.toSignedPerm` of the axes. -/
theorem toLatticeSymm_zero_eq_ofSignedPerm (P : SignedPerm) :
    P.toLatticeSymm (0 : Site n) = WilsonLoop.LatticeSymm.ofSignedPerm P.toSignedPerm := by
  ext μ
  · rfl
  · cases hμ : P.neg μ <;> simp [WilsonLoop.LatticeSymm.ofSignedPerm, toSignedPerm_sign, hμ]
  · rfl

end RetainedSmallField.SignedPerm

namespace WilsonLoop.LatticeSymm

variable (h : LatticeSymm n)

@[simp]
theorem toLatticeSymm_retainedPerm : h.retainedPerm.toLatticeSymm h.shift = h := by
  ext μ
  · rfl
  · simp
  · rfl

variable (n) in
/-- **The symmetries of the lattice are upstream's isometries `(P, t)`**, `x ↦ P x + t`: a
symmetry is its signed permutation and its translation.  The name follows upstream's namespace
`RetainedSmallField` of the signed permutations. -/
def equivRetained : LatticeSymm n ≃ RetainedSmallField.SignedPerm × Site n where
  toFun h := (h.retainedPerm, h.shift)
  invFun p := p.1.toLatticeSymm p.2
  left_inv := toLatticeSymm_retainedPerm
  right_inv p := by simp

@[simp]
theorem equivRetained_apply : equivRetained n h = (h.retainedPerm, h.shift) := rfl

@[simp]
theorem equivRetained_symm_apply (p : RetainedSmallField.SignedPerm × Site n) :
    (equivRetained n).symm p = p.1.toLatticeSymm p.2 :=
  rfl

/-! ### The sites and the bonds -/

/-- Upstream's sign `ε_μ` in `ℤ / n ℤ` is that of the symmetry. -/
@[simp]
theorem sgn_retainedPerm (μ : Fin 4) : (h.retainedPerm.sgn μ : ZMod n) = h.eps μ := by
  cases hs : h.sign μ <;> simp [RetainedSmallField.SignedPerm.sgn, eps, hs]

/-- **The actions on the sites agree**: `P x + t = h(x)`. -/
@[simp]
theorem retainedPerm_apply_add_shift (x : Site n) :
    h.retainedPerm.apply x + h.shift = h.site x := by
  funext ν
  simp [RetainedSmallField.SignedPerm.apply, site]

/-- The inverses on the sites agree: `P⁻¹(y - t) = h⁻¹(y)`. -/
@[simp]
theorem retainedPerm_inv_sub_shift (y : Site n) :
    h.retainedPerm.inv (y - h.shift) = h.invSite y := by
  funext μ
  simp [RetainedSmallField.SignedPerm.inv, invSite]

/-- The action on the sites is upstream's `SignedPerm.siteEquiv`. -/
theorem siteEquiv_eq_retainedPerm_siteEquiv [NeZero n] :
    h.siteEquiv = h.retainedPerm.siteEquiv h.shift :=
  Equiv.ext fun x ↦ (h.retainedPerm_apply_add_shift x).symm

/-- **Upstream's map `r⁻¹` of the oriented bonds is the action of `h⁻¹`**, `r = (P, t)` the
isometry of `h` (`SignedPerm.isoBondInv`). -/
@[simp]
theorem isoBondInv_retainedPerm : h.retainedPerm.isoBondInv h.shift = h⁻¹.bond := by
  funext b
  obtain ⟨y, ν, s⟩ := b
  simp only [RetainedSmallField.SignedPerm.isoBondInv, bond, site_inv, perm_inv, sign_inv,
    retainedPerm_inv_sub_shift, retainedPerm_σ, retainedPerm_neg, Equiv.Perm.inv_def,
    Bond.mk.injEq, true_and]
  by_cases hs : h.sign (h.perm.symm ν) <;> cases s <;> simp [hs]

/-- **The actions on the positive bonds agree**: upstream's image `SignedPerm.bondImg` of a positive
bond under `(P, t)` is `h_* = imageBond`. -/
@[simp]
theorem bondImg_retainedPerm (b : Fin 4 × Site n) :
    h.retainedPerm.bondImg h.shift b = h.imageBond b := by
  obtain ⟨μ, x⟩ := b
  cases hs : h.sign μ
  · simp [RetainedSmallField.SignedPerm.bondImg, imageBond, hs, site_add_unit, eps, sub_eq_add_neg]
  · simp [RetainedSmallField.SignedPerm.bondImg, imageBond, hs]

/-- The permutation of the positive bonds is upstream's `SignedPerm.bondEquiv`. -/
theorem bondEquiv_retainedPerm [NeZero n] : h.retainedPerm.bondEquiv h.shift = h.bondPerm :=
  Equiv.ext h.bondImg_retainedPerm

/-! ### The configurations -/

variable [NeZero n]

/-- **Upstream's transport along `(P, t)` is the pull-back along `h⁻¹`**:
`(rU)(b) = U(h⁻¹ b)` (`SignedPerm.config_eq_act`). -/
theorem config_retainedPerm (U : Config N n) :
    h.retainedPerm.config h.shift U = AverageHolo.act h⁻¹.bond U := by
  rw [RetainedSmallField.SignedPerm.config_eq_act, isoBondInv_retainedPerm]

/-- **The pull-back of a configuration along `h` is upstream's transport along the isometry of
`h⁻¹`**: `hU = r U` with `r = (P', t')` the pair of `h⁻¹`. -/
theorem act_bond_eq_config (U : Config N n) :
    AverageHolo.act h.bond U = h⁻¹.retainedPerm.config h⁻¹.shift U := by
  rw [config_retainedPerm, inv_inv]

end WilsonLoop.LatticeSymm

/-- **The pull-back of a gauge field along `h` is upstream's transport along the isometry of
`h⁻¹`.** -/
theorem WilsonLoop.GField.toConfig_pullback_eq_config [NeZero n] {G : GaugeGroup N}
    (h : WilsonLoop.LatticeSymm n) (V : WilsonLoop.GField G n) :
    (h.pullback V).toConfig = h⁻¹.retainedPerm.config h⁻¹.shift V.toConfig :=
  h.act_bond_eq_config V.toConfig

namespace RetainedSmallField.SignedPerm

variable [NeZero n] (P : SignedPerm) (t : Site n)

/-- **Upstream's transport along `(P, t)` is the pull-back along the inverse of the symmetry
`x ↦ P x + t`**. -/
theorem config_eq_act_toLatticeSymm (U : Config N n) :
    P.config t U = AverageHolo.act (P.toLatticeSymm t)⁻¹.bond U := by
  simpa using (P.toLatticeSymm t).config_retainedPerm U

end RetainedSmallField.SignedPerm

/-! ### The `1`-forms -/

namespace WilsonLoop.LatticeSymm

variable (h : LatticeSymm n)

/-- At a positive bond which `h` reverses, **the weight of the pull-back is upstream's
`negAdEquiv`**: `X ↦ -Ad_{V(h_* b)}⁻¹ X`. -/
theorem formWeight_eq_negAdEquiv (V : Config N n) {b : Fin 4 × Site n} (hb : h.sign b.1 = false) :
    h.formWeight V b = RetainedSmallField.SignedPerm.negAdEquiv
      (V (h.imageBond b).1 (h.imageBond b).2)⁻¹ := by
  refine ContinuousLinearEquiv.ext (funext fun X ↦ ?_)
  rw [formWeight_apply, hb, RetainedSmallField.SignedPerm.negAdEquiv_apply]
  rfl

/-- At a positive bond whose orientation `h` keeps, the weight of the pull-back is the identity. -/
theorem formWeight_eq_refl_of_sign (V : Config N n) {b : Fin 4 × Site n} (hb : h.sign b.1 = true) :
    h.formWeight V b = ContinuousLinearEquiv.refl ℂ Mat := by
  refine ContinuousLinearEquiv.ext (funext fun X ↦ ?_)
  rw [formWeight_apply, hb]
  rfl

variable [NeZero n]

/-- **Upstream's transport of the `1`-forms along `(P, t)` is the pull-back along `h⁻¹`** (Core
`def:grid-maps`(iii); `SignedPerm.isoForm_eq_actF`, `LatticeSymm.actF_bond`). -/
theorem isoForm_retainedPerm (U : Config N n) (B : Form1 N n) :
    RetainedUnit.isoForm h.retainedPerm h.shift U B = h⁻¹.formPullback U B := by
  rw [RetainedSmallField.SignedPerm.isoForm_eq_actF, isoBondInv_retainedPerm, actF_bond]

/-- **The pull-back `h^*_V` of the `1`-forms is upstream's transport `isoForm` along the isometry
of `h⁻¹`** (Core `def:grid-maps`(iii)). -/
theorem formPullback_eq_isoForm (V : Config N n) (B : Form1 N n) :
    h.formPullback V B = RetainedUnit.isoForm h⁻¹.retainedPerm h⁻¹.shift V B := by
  rw [isoForm_retainedPerm, inv_inv]

/-- The pull-back as a continuous linear map is upstream's `SignedPerm.isoFormL`. -/
theorem coe_formPullbackCLE_eq_isoFormL (V : Config N n) :
    (h.formPullbackCLE V : Form1 N n →L[ℂ] Form1 N n) = h⁻¹.retainedPerm.isoFormL h⁻¹.shift V :=
  ContinuousLinearMap.ext (h.formPullback_eq_isoForm V)

/-- **The pull-back as a continuous linear equivalence is upstream's `SignedPerm.isoFormCLE`.** -/
theorem formPullbackCLE_eq_isoFormCLE (V : Config N n) :
    h.formPullbackCLE V = h⁻¹.retainedPerm.isoFormCLE h⁻¹.shift V :=
  ContinuousLinearEquiv.ext (funext (h.formPullback_eq_isoForm V))

/-- **The pull-back preserves the pairing of the `1`-forms** `eq:pairing`, at every configuration
(upstream's `SignedPerm.pairForm1_isoForm`: the bonds are permuted and the values at the reversed
ones conjugated and negated). -/
theorem pairForm1_formPullback (a : ℂ) (V : Config N n) (A B : Form1 N n) :
    ConcretePairing.pairForm1 a (h.formPullback V A) (h.formPullback V B) =
      ConcretePairing.pairForm1 a A B := by
  rw [formPullback_eq_isoForm, formPullback_eq_isoForm,
    RetainedSmallField.SignedPerm.pairForm1_isoForm]

end WilsonLoop.LatticeSymm

namespace RetainedSmallField.SignedPerm

variable [NeZero n] (P : SignedPerm) (t : Site n)

/-- **Upstream's transport of the `1`-forms along `(P, t)` is the pull-back along the inverse of
the symmetry `x ↦ P x + t`.** -/
theorem isoForm_eq_formPullback (U : Config N n) (B : Form1 N n) :
    RetainedUnit.isoForm P t U B = (P.toLatticeSymm t)⁻¹.formPullback U B := by
  simpa using (P.toLatticeSymm t).isoForm_retainedPerm U B

/-- **The inverse of upstream's transport of the `1`-forms** at `U` is the pull-back along
`x ↦ P x + t` at the transported configuration `rU`. -/
theorem isoFormCLE_symm_apply (U : Config N n) (B : Form1 N n) :
    (P.isoFormCLE t U).symm B = (P.toLatticeSymm t).formPullback (P.config t U) B := by
  have e : P.isoFormCLE t U = (P.toLatticeSymm t)⁻¹.formPullbackCLE U := by
    simpa using ((P.toLatticeSymm t)⁻¹.formPullbackCLE_eq_isoFormCLE U).symm
  rw [e, WilsonLoop.LatticeSymm.formPullbackCLE_symm_apply, inv_inv, config_eq_act_toLatticeSymm]

end RetainedSmallField.SignedPerm

/-! ### The functions on the bonds of the layers -/

namespace RetainedSmallField.SignedPerm

open Lattices SequenceIndex MultiscaleAverages SequenceAverages

variable (P : SignedPerm) (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)}
  (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))

/-- **Upstream's transport of the functions on the bonds of the layers as a continuous linear
equivalence** (`SignedPerm.isoLB`): the transport `lbTransport` at upstream's holomorphic averages
`Mʲ(W)`, the bonds permuted by `lbEquiv`, the value at the image of a bond `c` in a reflected
direction being `-Ad_{Mʲ(W)(c)⁻¹}` of the value at `c` (`coefE`), as for the `1`-forms of a
lattice (`LatticeSymm.formWeight`). -/
def isoLBCLE : (LBond S → Mat) ≃L[ℂ] (LBond S → Mat) :=
  (P.lbTransport S hd
    (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W)).toContinuousLinearEquiv

@[simp]
theorem isoLBCLE_apply (ν : LBond S → Mat) : P.isoLBCLE S hd W ν = P.isoLB S hd W ν :=
  congrFun (P.lbTransport_Mpow hd W) ν

/-- The weight of the transport at the holomorphic averages is upstream's `coefE`. -/
theorem lbWeight_Mpow (c : LBond S) :
    P.lbWeight S (Mpow (hS S) S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W) c =
      (P.coefE S W c).toLinearEquiv := by
  ext X : 1
  rw [lbWeight_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  -- `coefE_apply` carries an unused `[NeZero N]`
  unfold coefE
  split_ifs <;> rfl

/-- The inverse of the transport reads the value at the image and undoes the weight. -/
theorem isoLBCLE_symm_apply (ν : LBond S → Mat) (c : LBond S) :
    (P.isoLBCLE S hd W).symm ν c = (P.coefE S W c).symm (ν (P.lbEquiv S hd c)) := by
  change (P.lbTransport S hd _).symm ν c = _
  rw [lbTransport_symm_apply, lbWeight_Mpow]
  rfl

/-- **The pairing of the functions on the bonds of the layers is invariant** under the transport
(`SignedPerm.pairLB_lbTransport`; upstream's `SignedPerm.pairLB_isoLB`). -/
theorem pairLB_isoLBCLE (ν η : LBond S → Mat) :
    pairLB S N (P.isoLBCLE S hd W ν) (P.isoLBCLE S hd W η) = pairLB S N ν η :=
  P.pairLB_lbTransport hd _ ν η

/-- **The image of a bond of the layers** is the image `bondImg` of the bond of its level, under the
translation `levelTrans` of the level (`lbImg`). -/
theorem lbEquiv_coords (c : LBond S) :
    ((P.lbEquiv S hd c).1.2.2, crd S c.1.1 (P.lbEquiv S hd c).1.2.1) =
      P.bondImg (levelTrans S c.1.1 t) (c.1.2.2, crd S c.1.1 c.1.2.1) := by
  simp only [lbEquiv_apply, lbImg, RetainedInteriorStraddling.levelCoordinates S
    ((hd.lev _ c.2).trans hd.le_k)]

/-- Upstream's image of a positive bond commutes with the transport of the sites along an equality
of sizes. -/
theorem bondImg_cast {a b : ℕ} (e : a = b) (t : Site a) (x : Fin 4 × Site a) :
    P.bondImg (t.cast e) (x.1, x.2.cast e) = ((P.bondImg t x).1, (P.bondImg t x).2.cast e) := by
  subst e
  rfl

end RetainedSmallField.SignedPerm

namespace WilsonLoop

open Lattices SequenceIndex MultiscaleAverages SequenceAverages

/-- **A configuration of the unit lattice agrees with upstream's holomorphic average at the layer
`n`** (Core `def:average`): at every bond `c = (n, y, μ)` of the layer `n` of the sequence `S`,
upstream's average `Mⁿ(W)(c)` of the transport `isoLB` (`SignedPerm.mLB`: the iterated averages
`Mpow` with the domain `True` and the series `LogM`) is the value of `V` at the bond, read on the
unit lattice along `e`.  For `V = V^{(n)} = M^n(𝐔)` (`unitConfig`, the averages of the Core with
the ball `Average.InBall r` and the logarithm `Average.logU`) this identifies the Core's average
with upstream's at the layer `n`.  `PairConcrete.Data.AgreesWithHolomorphic` gives the agreement
of the averages `M^l`, `l < j`, below the bonds of a layer `Γ_j` only (`AgreeCone.Mpow_eq`), not
at the scale `j` of the layer itself. -/
def AgreesAtLayer (S : SeqDom) (W : Config N (SequenceAverages.N0 S)) {L m : ℕ} (n : ℕ)
    (e : nn (hS S) S.mT S.k n = L * m) (V : Config N (L * m)) : Prop :=
  ∀ c : LBond S, c.1.1 = n →
    RetainedSmallField.SignedPerm.mLB S W c = V c.1.2.2 ((crd S n c.1.2.1).cast e)

end WilsonLoop

namespace RetainedSmallField.SignedPerm

open Lattices SequenceIndex MultiscaleAverages SequenceAverages

variable (P : SignedPerm) (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)}
  (hd : P.IsoData S J t) (W : Config N (SequenceAverages.N0 S))

/-- **The embedding of the forms of the unit lattice in the functions on the bonds of the layers is
covariant** (Core `def:unit-form`, `def:grid-maps`(iii)): for an isometry `(P, t)` of a sequence
(`IsoData`), acting on the lattice `T^{(n)}` by the translation `levelTrans S n t`, read on the
unit lattice along `e`, the embedding `layerEmbed` of the transport of a form at `V` is the
transport `lbTransport` at the configurations `V_j` of its embedding, when `V` is `V_n` at the
bonds of the layer `n`.  The bonds of the layer `n` are permuted (`lbEquiv`) and the values at a
reflected bond are `-Ad_{V(b)}⁻¹` of those at `b` on both sides (`isoForm_at_bondImg`); the other
layers carry `0`. -/
theorem layerEmbed_lbTransport {L m n : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)
    (Vs : ∀ j, Config N (nn (hS S) S.mT S.k j)) (V : Config N (L * m))
    (hV : ∀ c : LBond S, c.1.1 = n →
      Vs c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) = V c.1.2.2 ((crd S n c.1.2.1).cast e))
    (B : Form1 N (L * m)) :
    WilsonLoop.layerEmbed S n e (RetainedUnit.isoForm P ((levelTrans S n t).cast e) V B) =
      P.lbTransport S hd Vs (WilsonLoop.layerEmbed S n e B) := by
  funext c'
  obtain ⟨c, rfl⟩ := (P.lbEquiv S hd).surjective c'
  rw [lbTransport_apply_lbEquiv]
  by_cases hc : c.1.1 = n
  · subst hc
    have himg := congrArg (fun b ↦ (b.1, b.2.cast e)) (P.lbEquiv_coords S hd c)
    rw [← bondImg_cast] at himg
    have h1 := congrArg Prod.fst himg
    have h2 := congrArg Prod.snd himg
    dsimp only at h1 h2
    rw [WilsonLoop.layerEmbed_apply_of_scale_eq _ (show (P.lbEquiv S hd c).1.1 = c.1.1 from rfl),
      WilsonLoop.layerEmbed_apply_of_scale_eq _ rfl, map_smul, h1, h2, isoForm_at_bondImg,
      lbWeight_apply, hV c rfl]
  · rw [WilsonLoop.layerEmbed_apply_of_scale_ne _ (show (P.lbEquiv S hd c).1.1 ≠ n from hc),
      WilsonLoop.layerEmbed_apply_of_scale_ne _ hc, map_zero]

/-- **The embedding carries upstream's transport of the forms to upstream's transport `isoLB`**
(`layerEmbed_lbTransport` at the holomorphic averages), when `V` is upstream's average `Mⁿ(W)` at
the bonds of the layer `n` (`WilsonLoop.AgreesAtLayer`). -/
theorem layerEmbed_isoForm {L m n : ℕ} [NeZero (L * m)] (e : nn (hS S) S.mT S.k n = L * m)
    (V : Config N (L * m))
    (hV : WilsonLoop.AgreesAtLayer S W n e V) (B : Form1 N (L * m)) :
    WilsonLoop.layerEmbed S n e (RetainedUnit.isoForm P ((levelTrans S n t).cast e) V B) =
      P.isoLB S hd W (WilsonLoop.layerEmbed S n e B) := by
  rw [P.layerEmbed_lbTransport S hd e _ V hV, lbTransport_Mpow]

end RetainedSmallField.SignedPerm

namespace WilsonLoop.LatticeSymm

open Lattices SequenceIndex MultiscaleAverages SequenceAverages RetainedSmallField.SignedPerm

/-- **The embedding in the functions on the bonds of the layers carries the pull-back of the forms
of the unit lattice to the transport of the layers** (`SignedPerm.layerEmbed_lbTransport`): for a
symmetry `h` of the unit lattice whose inverse is the isometry `(P, levelTrans S n t)` of a
sequence, read along `e`, configurations `V_j` of the levels and `V` equal to `V_n` at the bonds of
the layer `n`, `layerEmbed (h^*_V B) = (h⁻¹)_* (layerEmbed B)`, the transport at the `V_j`. -/
theorem layerEmbed_formPullback {L m n : ℕ} [NeZero (L * m)] (h : LatticeSymm (L * m))
    (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)}
    (hd : h⁻¹.retainedPerm.IsoData S J t) (e : nn (hS S) S.mT S.k n = L * m)
    (ht : h⁻¹.shift = (levelTrans S n t).cast e) (Vs : ∀ j, Config N (nn (hS S) S.mT S.k j))
    (V : Config N (L * m))
    (hV : ∀ c : LBond S, c.1.1 = n →
      Vs c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) = V c.1.2.2 ((crd S n c.1.2.1).cast e))
    (B : Form1 N (L * m)) :
    layerEmbed S n e (h.formPullback V B) =
      h⁻¹.retainedPerm.lbTransport S hd Vs (layerEmbed S n e B) := by
  rw [formPullback_eq_isoForm, ht,
    RetainedSmallField.SignedPerm.layerEmbed_lbTransport _ _ hd e Vs V hV]

/-- **The embedding carries the pull-back at the average `V^{(n)} = M^n(𝐔)` to the transport at
the averages `M^j(𝐔)`** (Core `def:unit-form`, `def:grid-maps`(iii); `layerEmbed_formPullback`):
the averages of the Core (on the ball of radius `r`, with the logarithm `logU`) read at the bonds
of the layer `n` are the configuration `unitConfig` of the unit lattice. -/
theorem layerEmbed_formPullback_unitConfig {L m n : ℕ} [NeZero (L * m)] (h : LatticeSymm (L * m))
    (S : SeqDom) {J : ℕ} {t : Site (SequenceAverages.N0 S)}
    (hd : h⁻¹.retainedPerm.IsoData S J t) (e : nn (hS S) S.mT S.k n = L * m)
    (ht : h⁻¹.shift = (levelTrans S n t).cast e) (r : ℝ) (U : Config N (SequenceAverages.N0 S))
    (B : Form1 N (L * m)) :
    layerEmbed S n e (h.formPullback (unitConfig S r U n e) B) =
      h⁻¹.retainedPerm.lbTransport S hd (Mpow (hS S) S.mT S.k (Average.InBall r) Average.logU U)
        (layerEmbed S n e B) :=
  h.layerEmbed_formPullback S hd e ht _ _
    (by rintro ⟨⟨j, x, μ⟩, _⟩ (rfl : j = n); exact (Config.cast_apply_cast e _ μ _).symm) B

end WilsonLoop.LatticeSymm

/-! ### The average of the torus data at its layer -/

namespace WilsonLoop

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}

omit [NeZero N] in
/-- **The average `V^{(n)}` of the torus data agrees with upstream's holomorphic average at the
layer `n`** (Core `def:average`, `def:unit-form`): if the transports read by the operators of the
pair of the torus data are means (`PairConcrete.Data.HasMeanTransports`, the part `pair` of the
hypothesis `UnitFormData.HasMeanTransports` of `unitForm_torusUnitData_act`), the Core's average
`V^{(n)} = M^n(U)` (`Average.InBall r`, `Average.logU`) is upstream's `Mⁿ(U)` (domain `True`,
series `LogM`) at the bonds of the layer `n` of the old sequence, the weight of upstream's
transport `isoLB` there.  The cone condition of the mean transports at a bond of the layer asks the
loops of every average below the bond in the ball, where `Average.logU` is the series `LogM`, so
that every average of the cone takes the first branch of `eq:average`
(`Mpow_LogM_eq_unitConfig`); the agreement includes the scale `n` of the layer itself, where
`PairConcrete.Data.AgreesWithHolomorphic` stops at the scales `l < n`. -/
theorem agreesAtLayer_torusUnitData {U : Config N S.size}
    (hd : (torusUnitData hG S e he R r n hn U).pair.HasMeanTransports) :
    AgreesAtLayer (torusUnitData hG S e he R r n hn U).S (torusUnitData hG S e he R r n hn U).U n
      (torusUnitData hG S e he R r n hn U).nn_eq (torusUnitData hG S e he R r n hn U).config :=
  fun _ hc ↦ Mpow_LogM_eq_unitConfig hd _ hc

end Torus

end WilsonLoop

end CoreLean
