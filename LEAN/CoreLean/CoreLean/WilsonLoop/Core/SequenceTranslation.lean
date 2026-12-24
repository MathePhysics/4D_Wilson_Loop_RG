module

public import CoreLean.CurrentIso
public import CoreLean.NearDataTrans
public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm

@[expose] public section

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

* `CoreLean.RetainedSmallField.SignedPerm.idPerm_config_eq_translate`, `isoForm_idPerm`: upstream's
  transports along the translations are the plain translations.
* `CoreLean.SequenceAverages.Qseq_translate`, `CoreLean.PairConcrete.remMap_translate`,
  `CoreLean.RemainderLink.Cseq_translate`, `CoreLean.RetainedGauge.relativeAverage_translate`.
* `CoreLean.RetainedVariational.criticalField_translate`: the translate of a critical configuration
  with values in `G^c` is critical.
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

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open StraightExtension RelativeAverage Lattices SequenceIndex SequenceAverages MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Upstream's transports along the translations -/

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

end RetainedSmallField.SignedPerm

open RetainedSmallField SignedPerm

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-! ### The averages and the remainder -/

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

/-! ### Upstream's transports at the trivial configuration -/

namespace RetainedSmallField.SignedPerm

/-- The trivial configuration is invariant under the translations. -/
theorem config_idPerm_oneC {n : ℕ} [NeZero n] (t : Site n) :
    idPerm.config t (RelativeAverage.oneC : Config N n) = RelativeAverage.oneC := by
  rw [idPerm_config_eq_translate]
  rfl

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
