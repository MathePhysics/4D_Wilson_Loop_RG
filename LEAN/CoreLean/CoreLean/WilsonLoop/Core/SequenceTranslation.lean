module

public import CoreLean.CurrentIso
public import CoreLean.NearDataTrans
public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
public import CoreLean.WilsonLoop.Core.LayerBondTransport
public import Mathlib.RepresentationTheory.Basic

/-!
# The operators of a sequence commute with its translations

Let `S` be a sequence (upstream's `SeqDom`) and `θ : x ↦ x + t` a translation of the fine lattice
which is an isometry of the sequence in upstream's sense (`SignedPerm.IsoData` for the trivial
signed permutation `idPerm`): `t` is a point of `T^{(J)}`, `θ` preserves the domains `Ω_j`, and
the bonds of the layers have scales at most `J`.  Then `θ` permutes the bonds of the layers
(`SignedPerm.lbEquiv`), and the operators of the sequence of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:operators`, `def:relative-average-order`,
`thm:landau-gauge`, `def:minimal`(i)) commute with it:

* the average `Q(U)` of the `1`-forms, the dimensionless forms `B^{(j)}(c)`, the remainder
  `C_j(U; a_jA)` and the relative average `X(A) = QA + 𝖢(A)`, at every configuration `U` and every
  form `A` (`Core/AverageTranslation.lean`);
* the criticality of a configuration with values in `G^c` (upstream's `current_config`);
* the Landau gauge `R_D D^* A = 0` relative to the trivial configuration (upstream's `RsD_config`,
  `Ds1_config`, whose conditions `SeqIso` hold at the trivial configuration).

This is the covariance which Supplement `S-lem:top-taylor`(i) and `S-sec:symbols` ("Cosets") use:
"every operator above is a translation-covariant function of the background".

## Main statements

* `CoreLean.StraightExtension.translateForm0`,
  `CoreLean.RetainedSmallField.SignedPerm.bptTranslate`, `rowsTranslate`: the translations of the
  `0`-forms, of the functions on `𝐁` and of the functions on the bonds of the layers (with
  `translateForm` of the `1`-forms, `Core/AverageTranslation.lean`).
* `CoreLean.StraightExtension.translateForm0_add`, `translateForm_add`, `translateForm0Rep`,
  `translateFormRep`: the translations of the `0`- and `1`-forms compose as the sites add, and
  are representations of the group of the sites.
* `CoreLean.RetainedSmallField.SignedPerm.rowsTranslate_congr`: `rowsTranslate` depends on the
  translation only.
* `CoreLean.RetainedSmallField.SignedPerm.idPerm_config_eq_translate`, `isoForm_idPerm`,
  `iso0_idPerm`, `lbTransport_idPerm`: upstream's transports `iso0`, `isoForm` and our transport
  `lbTransport` along the translations are the plain translations.
* `CoreLean.MultiscaleAverages.Qpcomp_translate`, `CoreLean.SequenceOperators.Qpseq_translate`:
  the averages of the `0`-forms commute with the translations.
* `CoreLean.SequenceAverages.Qseq_translate`, `CoreLean.PairConcrete.remMap_translate`,
  `CoreLean.RemainderLink.Cseq_translate`, `CoreLean.RetainedGauge.relativeAverage_translate`.
  As functions of the bonds: `SequenceAverages.Qseq_translate_eq_rowsTranslate`,
  `RetainedGauge.relativeAverage_translate_eq_rowsTranslate` (`eq_rowsTranslate_iff`).
* `CoreLean.RetainedVariational.criticalField_translate`: the translate of a critical configuration
  with values in `G^c` is critical.
* `CoreLean.RelativeAverage.translate_oneC`: the trivial configuration is invariant.
* `CoreLean.RetainedSmallField.SignedPerm.seqIso_idPerm_oneC`: the conditions of upstream's
  transports hold at the trivial configuration for the translations.
* `CoreLean.RetainedGauge.inLandauGauge_oneC_translate`: the translate of a form in the Landau gauge
  relative to the trivial configuration is in the Landau gauge.

## Implementation notes

* **No conditions on the configuration.**  Upstream proves the covariance of `Q` and of the
  criticality for every isometry `x ↦ P x + t`, under the conditions `SeqIso` on the transports at
  the configuration (`Qseq_config_cone`, `criticalField_config`).  For the translations the averages
  commute with `θ` at every configuration (`Core/AverageTranslation.lean`), which is what the
  criticality at a configuration far from `1`, and the remainder `𝖢`, need.  Only the Landau gauge
  goes through upstream's `RsD_config`, at the trivial configuration, where its conditions hold.

## References

* Core, `lem:average`(iv), `def:operators`, `def:relative-average-order`, `thm:landau-gauge`,
  `def:minimal`(i), `def:grid-maps`(iii).
* Supplement, `S-lem:top-taylor`(i), `S-sec:symbols`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open StraightExtension RelativeAverage Lattices SequenceIndex SequenceAverages MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The plain translations -/

namespace StraightExtension

variable {n : ℕ}

/-- **The translation of the `0`-forms**, `λ ↦ λ(· - t)`, the push-forward along `x ↦ x + t`, as
a continuous linear equivalence (the `0`-form companion of `translateForm`). -/
def translateForm0 (t : Site n) : Form0 N n ≃L[ℂ] Form0 N n where
  toFun l z := l (z - t)
  invFun l z := l (z + t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv l := by funext z; simp
  right_inv l := by funext z; simp
  continuous_toFun := continuous_pi fun z ↦ continuous_apply (z - t)
  continuous_invFun := continuous_pi fun z ↦ continuous_apply (z + t)

@[simp]
theorem translateForm0_apply (t : Site n) (l : Form0 N n) (z : Site n) :
    translateForm0 t l z = l (z - t) :=
  rfl

@[simp]
theorem translateForm0_symm_apply (t : Site n) (l : Form0 N n) (z : Site n) :
    (translateForm0 t).symm l z = l (z + t) :=
  rfl

/-- The translations of the `0`-forms compose as the sites add. -/
theorem translateForm0_add (t t' : Site n) (l : Form0 N n) :
    translateForm0 (t + t') l = translateForm0 t (translateForm0 t' l) := by
  funext z
  simp only [translateForm0_apply, sub_add_eq_sub_sub_swap, sub_right_comm]

/-- The translations of the `1`-forms compose as the sites add. -/
theorem translateForm_add (t t' : Site n) (B : Form1 N n) :
    translateForm (t + t') B = translateForm t (translateForm t' B) := by
  funext ρ z
  simp only [translateForm_apply, sub_add_eq_sub_sub_swap, sub_right_comm]

variable (N n) in
/-- **The translations of the `0`-forms as a representation** of the group of the sites,
`t ↦ (λ ↦ λ(· - t))`. -/
def translateForm0Rep : Representation ℂ (Multiplicative (Site n)) (Form0 N n) where
  toFun t := (translateForm0 t.toAdd).toLinearEquiv.toLinearMap
  map_one' := LinearMap.ext fun l ↦ funext fun z ↦ by simp
  map_mul' t t' := LinearMap.ext fun l ↦ translateForm0_add _ _ l

@[simp]
theorem translateForm0Rep_apply (t : Multiplicative (Site n)) (l : Form0 N n) :
    translateForm0Rep N n t l = translateForm0 t.toAdd l :=
  rfl

variable (N n) in
/-- **The translations of the `1`-forms as a representation** of the group of the sites,
`t ↦ (B ↦ B(· - t))`. -/
def translateFormRep : Representation ℂ (Multiplicative (Site n)) (Form1 N n) where
  toFun t := (translateForm t.toAdd).toLinearEquiv.toLinearMap
  map_one' := LinearMap.ext fun B ↦ funext fun ρ ↦ funext fun z ↦ by simp
  map_mul' t t' := LinearMap.ext fun B ↦ translateForm_add _ _ B

@[simp]
theorem translateFormRep_apply (t : Multiplicative (Site n)) (B : Form1 N n) :
    translateFormRep N n t B = translateForm t.toAdd B :=
  rfl

end StraightExtension

/-- The transport of the sites along an equality of sizes commutes with the translations of the
`1`-forms (as `Config.cast_translate` for the configurations). -/
theorem Form1.cast_translateForm {n n' : ℕ} (h : n = n') (t : Site n) (A : Form1 N n) :
    Form1.cast h (translateForm t A) = translateForm (t.cast h) (Form1.cast h A) := by
  subst h
  rfl

/-! ### The transports along the translations -/

namespace RetainedSmallField.SignedPerm

theorem idPerm_inv {n : ℕ} (y : Site n) : idPerm.inv y = y := by
  funext μ
  simp [inv, sgn, idPerm]

/-- Upstream's transport of the configurations along a translation is the translation. -/
theorem idPerm_config_eq_translate {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) :
    idPerm.config t U = translate U t :=
  funext fun ν ↦ funext fun y ↦ idPerm_config t U ν y

/-- Upstream's transport of the `1`-forms along a translation is the translation. -/
theorem isoForm_idPerm {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) (A : Form1 N n) :
    RetainedUnit.isoForm idPerm t U A = translateForm t A := by
  funext ν y
  have e := idPerm_inv (y - t)
  simp only [idPerm] at e
  simp [RetainedUnit.isoForm, form, idPerm, e]

/-- Upstream's transport of the `0`-forms along a translation is the translation. -/
theorem iso0_idPerm {n : ℕ} [NeZero n] (t : Site n) (l : Form0 N n) :
    idPerm.iso0 t l = translateForm0 t l := by
  funext x
  rw [iso0, idPerm_inv]
  rfl

theorem idPerm_bondImg {n : ℕ} (t : Site n) (b : Fin 4 × Site n) :
    idPerm.bondImg t b = (b.1, b.2 + t) := by
  have e := idPerm_apply b.2
  simp only [idPerm] at e
  simp [bondImg, idPerm, e]

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
include hd

/-- **A translation moves the bonds of the layers within their level**: the image of `c = (y, μ)`
of the layer `Γ_j` is `(y + t_j, μ)`, `t_j` the translation of the level `j` (`levelTrans`). -/
theorem lbEquiv_idPerm_coords (c : LBond S) :
    (idPerm.lbEquiv S hd c).1.2.2 = c.1.2.2 ∧
      crd S c.1.1 (idPerm.lbEquiv S hd c).1.2.1 = crd S c.1.1 c.1.2.1 + levelTrans S c.1.1 t := by
  have h := idPerm.lbEquiv_coords S hd c
  rw [idPerm_bondImg] at h
  exact Prod.mk.inj h

/-- The translations `t_j` of the levels of a translation of the sequence satisfy
`L t_{j+1} = t_j` below `J`. -/
theorem up_levelTrans_of_isoData {j : ℕ} (hj : j < J) :
    up (hS S) S.mT S.k j (levelTrans S (j + 1) t) = levelTrans S j t :=
  up_levelTrans S hj hd.le_k t hd.mem

/-- **A translation moves the points of `𝐁` within their level**: the image of `y` of the level
`j` is `y + t_j`, `t_j` the translation of the level `j` (`levelTrans`). -/
theorem bpEquiv_idPerm_coords (y : BPt S) :
    (idPerm.bpEquiv S hd y).1.1 = y.1.1 ∧
      crd S y.1.1 (idPerm.bpEquiv S hd y).1.2 = crd S y.1.1 y.1.2 + levelTrans S y.1.1 t := by
  refine ⟨rfl, ?_⟩
  change crd S y.1.1 (RetainedGauge.levelPoint S y.1.1
    (idPerm.apply (crd S y.1.1 y.1.2) + levelTrans S y.1.1 t)) = _
  rw [RetainedInteriorStraddling.levelCoordinates S ((hd.levB _ y.2).trans hd.le_k), idPerm_apply]

/-- **The translation of the functions on the points `𝐁`**, `μ ↦ μ ∘ θ⁻¹`, along the
permutation of the points by the translation (upstream's `isoB` for `idPerm`). -/
def bptTranslate : (BPt S → Mat) ≃L[ℂ] (BPt S → Mat) :=
  ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ Mat) (idPerm.bpEquiv S hd)

@[simp]
theorem bptTranslate_apply_bpEquiv (μ : BPt S → Mat) (y : BPt S) :
    bptTranslate hd μ (idPerm.bpEquiv S hd y) = μ y := by
  simp [bptTranslate, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- **The translation of the functions on the bonds of the layers**, `ν ↦ ν ∘ θ⁻¹`, along the
permutation of the bonds by the translation (`lbEquiv`). -/
def rowsTranslate : (LBond S → Mat) ≃L[ℂ] (LBond S → Mat) :=
  ContinuousLinearEquiv.piCongrLeft ℂ (fun _ ↦ Mat) (idPerm.lbEquiv S hd)

@[simp]
theorem rowsTranslate_apply (Y : LBond S → Mat) :
    rowsTranslate hd Y = Y ∘ (idPerm.lbEquiv S hd).symm := by
  funext c
  simp [rowsTranslate, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

theorem rowsTranslate_apply_lbEquiv (Y : LBond S → Mat) (c : LBond S) :
    rowsTranslate hd Y (idPerm.lbEquiv S hd c) = Y c := by
  simp

/-- **A function of the bonds is the translate of `Y`** iff it takes at the image `θc` of every
bond `c` the value of `Y` at `c`. -/
theorem eq_rowsTranslate_iff {Y Y' : LBond S → Mat} :
    Y' = rowsTranslate hd Y ↔ ∀ c, Y' (idPerm.lbEquiv S hd c) = Y c := by
  rw [rowsTranslate_apply, Equiv.eq_comp_symm]
  exact funext_iff

/-- **The transport `lbTransport` of the functions on the bonds of the layers along a translation
is the translation of the rows**: its weights are trivial for a translation, at every family of
configurations of the levels. -/
theorem lbTransport_idPerm (V : ∀ j, Config N (nn (hS S) S.mT S.k j)) :
    idPerm.lbTransport S hd V = (rowsTranslate hd).toLinearEquiv := by
  refine LinearEquiv.ext fun Y ↦ funext fun c ↦ ?_
  simp [lbTransport_apply, lbWeight_apply, idPerm]

omit hd in
/-- The translation of the functions on the bonds of the layers depends on the translation only,
not on the proof that it is an isometry of the sequence. -/
theorem rowsTranslate_congr {J' : ℕ} {t₁ t₂ : Site (SequenceAverages.N0 S)}
    (hd₁ : idPerm.IsoData S J' t₁) (hd₂ : idPerm.IsoData S J' t₂) (h : t₁ = t₂) :
    rowsTranslate (N := N) hd₁ = rowsTranslate hd₂ := by
  subst h
  rfl

end RetainedSmallField.SignedPerm

/-! ### The averages and the remainder -/

namespace MultiscaleAverages

open SequenceOperators

variable (h m k : ℕ) (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- **The composite block averages commute with the translations** (`def:operators`(i)): for
translations `t_j` of the levels `j ≤ K ≤ k` with `L t_{j+1} = t_j`,
`Q'_j(θ_0U)(θ_0λ) = θ_j(Q'_j(U)λ)`, for every configuration (`QpStep_translate`,
`Mpow_translate`; the `0`-form companion of `Qcomp_translate`). -/
theorem Qpcomp_translate {K : ℕ} (hK : K ≤ k) (τ : ∀ j, Site (nn h m k j))
    (hτ : ∀ j < K, up h m k j (τ (j + 1)) = τ j) (U : Config N (nn h m k 0))
    (lam : Form0 N (nn h m k 0)) :
    ∀ j ≤ K, Qpcomp h m k inN log (translate U (τ 0)) j (translateForm0 (τ 0) lam) =
      translateForm0 (τ j) (Qpcomp h m k inN log U j lam)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Qpcomp_succ, Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      Qpcomp_translate hK τ hτ U lam j (by omega),
      Mpow_translate h m k inN log hK τ hτ U j (by omega), ← hτ j (by omega)]
    exact QpStep_translate h m k (by omega) _ _ _

end MultiscaleAverages

open RetainedSmallField SignedPerm

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-- **The average of the `0`-forms of a sequence commutes with its translations**
(`def:operators`(i)): `Q'(θU)(θλ)(θy) = Q'(U)λ(y)` at every point `y` of `𝐁`, for every
configuration (`MultiscaleAverages.Qpcomp_translate`). -/
theorem SequenceOperators.Qpseq_translate (U : Config N (SequenceAverages.N0 S))
    (lam : Form0 N (SequenceAverages.N0 S)) (y : BPt S) :
    SequenceOperators.Qpseq S inN log (translate U t) (translateForm0 t lam)
        (idPerm.bpEquiv S hd y) =
      SequenceOperators.Qpseq S inN log U lam y := by
  obtain ⟨-, hy⟩ := bpEquiv_idPerm_coords hd y
  have key := Qpcomp_translate (hS S) S.mT S.k inN log hd.le_k (fun j ↦ levelTrans S j t)
    (fun j hj ↦ up_levelTrans_of_isoData hd hj) U lam y.1.1 (hd.levB _ y.2)
  simp only [levelTrans_zero] at key
  rw [SequenceOperators.Qpseq_apply, SequenceOperators.Qpseq_apply]
  change SequenceOperators.Qpcomp (hS S) S.mT S.k inN log (translate U t) y.1.1
    (translateForm0 t lam) (crd S y.1.1 (idPerm.bpEquiv S hd y).1.2) = _
  rw [hy, key, translateForm0_apply, add_sub_cancel_right]

/-- **The average of the `1`-forms of a sequence commutes with its translations**
(`def:operators`): `Q(θU)(θA)(θc) = Q(U)A(c)` at every bond `c` of the layers, for every
configuration and every form (`MultiscaleAverages.Qcomp_translate`). -/
theorem SequenceAverages.Qseq_translate (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    Qseq S inN log (translate U t) (translateForm t A) (idPerm.lbEquiv S hd c) =
      Qseq S inN log U A c := by
  obtain ⟨hμ, hy⟩ := lbEquiv_idPerm_coords hd c
  have key := Qcomp_translate (hS S) S.mT S.k inN log hd.le_k (fun j ↦ levelTrans S j t)
    (fun j hj ↦ up_levelTrans_of_isoData hd hj) U A c.1.1 (hd.lev _ c.2)
  simp only [levelTrans_zero] at key
  change Qcomp (hS S) S.mT S.k inN log (translate U t) c.1.1 (translateForm t A)
    (idPerm.lbEquiv S hd c).1.2.2 (crd S c.1.1 (idPerm.lbEquiv S hd c).1.2.1) = _
  rw [hμ, hy, key, translateForm_apply, add_sub_cancel_right]
  rfl

/-- **The average of the `1`-forms of a sequence commutes with its translations**, as functions of
the bonds: `Q(θU)(θA) = θ(Q(U)A)` (`SequenceAverages.Qseq_translate`). -/
theorem SequenceAverages.Qseq_translate_eq_rowsTranslate (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    Qseq S inN log (translate U t) (translateForm t A) = rowsTranslate hd (Qseq S inN log U A) :=
  (eq_rowsTranslate_iff hd).2 (Qseq_translate hd inN log U A)

/-- **The dimensionless forms of a sequence commute with its translations**
(`def:relative-average-order`): `B^{(j)}(θU, a₀θA)(θc) = B^{(j)}(U, a₀A)(c)`
(`PairConcrete.Bseq_translate`). -/
theorem PairConcrete.remMap_translate (U : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (A : Form1 N (SequenceAverages.N0 S)) :
    remMap S inN log (translate U t) (idPerm.lbEquiv S hd c) (translateForm t A) =
      remMap S inN log U c A := by
  obtain ⟨hμ, hy⟩ := lbEquiv_idPerm_coords hd c
  have key := Bseq_translate (hS S) S.mT S.k inN log hd.le_k (fun j ↦ levelTrans S j t)
    (fun j hj ↦ up_levelTrans_of_isoData hd hj) U (aC S • A) c.1.1 (hd.lev _ c.2)
  simp only [levelTrans_zero] at key
  rw [map_smul] at key
  change Bseq (hS S) S.mT S.k inN log (translate U t) (aC S • translateForm t A) c.1.1
    (idPerm.lbEquiv S hd c).1.2.2 (crd S c.1.1 (idPerm.lbEquiv S hd c).1.2.1) = _
  rw [hμ, hy, key, translateForm_apply, add_sub_cancel_right]
  rfl

/-- **The linear part of the remainder of a sequence commutes with its translations**:
`L(θU)(θc)(θA) = L(U)(c)A` (`SequenceAverages.Qseq_translate`). -/
theorem RemainderLink.Lseq_translate (U : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Lseq S inN log (translate U t) (idPerm.lbEquiv S hd c) (translateForm t A) =
      Lseq S inN log U c A := by
  rw [Lseq_apply, Lseq_apply, Qseq_translate hd]
  rfl

/-- **The remainder of a sequence commutes with its translations** (`eq:composite-linear-part`):
`C_j(θU; a_jθA)(θc) = C_j(U; a_jA)(c)`. -/
theorem RemainderLink.Cseq_translate (U : Config N (SequenceAverages.N0 S)) (c : LBond S)
    (A : Form1 N (SequenceAverages.N0 S)) :
    Cseq S inN log (translate U t) (idPerm.lbEquiv S hd c) (translateForm t A) =
      Cseq S inN log U c A := by
  rw [Cseq, Cseq, PairConcrete.remMap_translate hd, Lseq_translate hd]

/-- **The relative average of a sequence commutes with its translations**
(`def:relative-average-order`, Core `thm:landau-gauge`): `X(θA)(θc) = X(A)(c)` relative to the
translated configuration, `X(A) = QA + 𝖢(A)`. -/
theorem RetainedGauge.relativeAverage_translate (U₀ : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    RetainedGauge.relativeAverage S (translate U₀ t) (translateForm t A) (idPerm.lbEquiv S hd c) =
      RetainedGauge.relativeAverage S U₀ A c := by
  rw [RetainedGauge.relativeAverage, RetainedGauge.relativeAverage, Qseq_translate hd,
    RemainderLink.Cseq_translate hd]
  rfl

/-- **The relative average of a sequence commutes with its translations**, as functions of the
bonds: `X(θA) = θ(X(A))` relative to the translated configuration
(`RetainedGauge.relativeAverage_translate`). -/
theorem RetainedGauge.relativeAverage_translate_eq_rowsTranslate
    (U₀ : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    RetainedGauge.relativeAverage S (translate U₀ t) (translateForm t A) =
      rowsTranslate hd (RetainedGauge.relativeAverage S U₀ A) :=
  (eq_rowsTranslate_iff hd).2 (relativeAverage_translate hd U₀ A)

/-- The trivial configuration is invariant under the translations. -/
@[simp]
theorem RelativeAverage.translate_oneC {n : ℕ} (t : Site n) :
    translate (RelativeAverage.oneC : Config N n) t = RelativeAverage.oneC :=
  rfl

/-! ### Upstream's transports at the trivial configuration -/

namespace RetainedSmallField.SignedPerm

/-- The trivial configuration is invariant under upstream's transports along the translations. -/
theorem config_idPerm_oneC {n : ℕ} [NeZero n] (t : Site n) :
    idPerm.config t (RelativeAverage.oneC : Config N n) = RelativeAverage.oneC := by
  rw [idPerm_config_eq_translate, RelativeAverage.translate_oneC]

/-- The conditions `BondIso` of upstream's transports hold at the trivial configuration for the
translations. -/
theorem bondIso_idPerm_oneC {n : ℕ} [NeZero n] (t y : Site n) (μ : Fin 4) (h : ℕ) :
    idPerm.BondIso t (RelativeAverage.oneC : Config N n) y μ h := by
  refine ⟨goodAt_oneC _ _, goodAt_oneC _ _, loopsGood_oneC _ _ _, ?_, ?_, fun _ ↦ ?_,
    fun hf ↦ absurd hf (by simp [idPerm])⟩ <;> rw [config_idPerm_oneC]
  exacts [goodAt_oneC _ _, goodAt_oneC _ _, loopsGood_oneC _ _ _]

/-- The cone conditions `ConeQ` of the transport of `Q` hold at the trivial configuration for the
translations. -/
theorem coneQ_idPerm_oneC (h m k : ℕ) (t : ∀ j, Site (nn h m k j)) :
    ∀ j κ y, idPerm.ConeQ h m k (RelativeAverage.oneC : Config N _) t j κ y
  | 0, _, _ => trivial
  | j + 1, _, _ => ⟨by rw [LevelsBridge.mpow_oneC]; exact bondIso_idPerm_oneC _ _ _ _,
      fun ν z _ ↦ idPerm_coneM h m k _ t j ν z, fun ν z _ ↦ coneQ_idPerm_oneC h m k t j ν z⟩

/-- The cone conditions `ConeQp` of the transport of `Q'` hold at the trivial configuration for
the translations. -/
theorem coneQp_idPerm_oneC (h m k : ℕ) (t : ∀ j, Site (nn h m k j)) :
    ∀ j y, idPerm.ConeQp h m k (RelativeAverage.oneC : Config N _) t j y
  | 0, _ => trivial
  | j + 1, _ => ⟨by
      rw [LevelsBridge.mpow_oneC, config_idPerm_oneC]
      exact ⟨goodAt_oneC _ _, goodAt_oneC _ _⟩,
      fun ν z _ _ ↦ idPerm_coneM h m k _ t j ν z, fun _ ↦ coneQp_idPerm_oneC h m k t j _⟩

/-- **The conditions of upstream's transports of the operators of a sequence hold at the trivial
configuration for its translations** (`SignedPerm.SeqIso`): every transport and every loop is `1`
there. -/
theorem seqIso_idPerm_oneC {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)}
    (hd : idPerm.IsoData S J t) : idPerm.SeqIso S hd (RelativeAverage.oneC : Config N _) where
  dims l := by
    have h1 : 2 * hS S + 1 ≤ (2 * hS S + 1) ^ (S.mT + (S.k - l)) :=
      Nat.le_self_pow (by have := S.one_le_mT; omega) _
    simp only [nn]
    omega
  cone _ := coneQ_idPerm_oneC _ _ _ _ _ _ _
  coneP _ := coneQp_idPerm_oneC _ _ _ _ _ _

end RetainedSmallField.SignedPerm

/-! ### The criticality and the Landau gauge -/

variable [NeZero N] {G : GaugeGroup N}

include hd in
/-- **The translate of a critical configuration with values in `G^c` is critical** (Core
`def:minimal`(i); upstream's `SignedPerm.criticalField_config` without its conditions on the
transports): the average `Q` (`SequenceAverages.Qseq_translate`) and the current
(`SignedPerm.current_config`) commute with the translation, which preserves the pairing. -/
theorem RetainedVariational.criticalField_translate (hG : G.LieInput)
    {W : Config N (SequenceAverages.N0 S)} (hW : ∀ μ x, W μ x ∈ G.complexified)
    (h : RetainedVariational.CriticalField S hG W) :
    RetainedVariational.CriticalField S hG (translate W t) := by
  intro A hA hQ
  have hA₀ : ∀ μ x, (translateForm t).symm A μ x ∈ G.lie := fun μ x ↦ hA μ (x + t)
  have hQ₀ : Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W ((translateForm t).symm A) = 0 := by
    funext c
    rw [← Qseq_translate hd, ContinuousLinearEquiv.apply_symm_apply]
    exact congrFun hQ _
  have h0 := h _ hA₀ hQ₀
  rw [← idPerm_config_eq_translate, idPerm.current_config hG (PairConcrete.aC_ne S) t W hW,
    ← ContinuousLinearEquiv.apply_symm_apply (translateForm t) A, ← isoForm_idPerm t W,
    idPerm.pairForm1_isoForm]
  exact h0

include hd in
/-- **The translate of a form in the Landau gauge relative to the trivial configuration is in the
Landau gauge** (Core `thm:landau-gauge`, `R_D D^* A = 0`), for a Dirichlet domain invariant under
the translation: `D^*` (upstream's `Ds1_config`) and `R_D` (upstream's `RsD_config`, whose
conditions hold at the trivial configuration, `seqIso_idPerm_oneC`) commute with it. -/
theorem RetainedGauge.inLandauGauge_oneC_translate (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hΩ : ∀ x, S.ef x ∈ ΩD ↔ S.ef (x + t) ∈ ΩD)
    {A : Form1 N (SequenceAverages.N0 S)}
    (h : RetainedGauge.InLandauGauge S hG ΩD RelativeAverage.oneC A) :
    RetainedGauge.InLandauGauge S hG ΩD RelativeAverage.oneC (translateForm t A) := by
  have hD := idPerm.Ds1_config (N := N) (a0_pos S) t RelativeAverage.oneC A
  rw [config_idPerm_oneC, isoForm_idPerm] at hD
  have hR := idPerm.RsD_config hG S hd RelativeAverage.oneC (seqIso_idPerm_oneC hd) 1
    (S.ef ⁻¹' ΩD) (fun x ↦ by rw [idPerm_apply]; exact hΩ x)
    (SequenceOperators.Ds1L ((a0 S : ℝ) : ℂ) RelativeAverage.oneC A)
  rw [config_idPerm_oneC] at hR
  change SFBounds.RsD S hG _ _ _ _ _
    (SequenceOperators.Ds1L ((a0 S : ℝ) : ℂ) RelativeAverage.oneC (translateForm t A)) = 0
  rw [hD, hR]
  change idPerm.iso0 t (SFBounds.RsD S hG _ _ _ _ _
    (SequenceOperators.Ds1L ((a0 S : ℝ) : ℂ) RelativeAverage.oneC A)) = 0
  rw [show SFBounds.RsD S hG _ _ _ _ _
    (SequenceOperators.Ds1L ((a0 S : ℝ) : ℂ) RelativeAverage.oneC A) = 0 from h]
  rfl

end CoreLean
