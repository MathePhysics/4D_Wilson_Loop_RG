module

public import CoreLean.WilsonLoop.Core.HessianTranslation
public import CoreLean.WilsonLoop.Core.SequenceTranslation
public import CoreLean.WilsonLoop.Core.SignedPermPairTransport
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.EquivGerm

/-!
# The translations of a sequence transport its pairs at every configuration

Let `S` be a sequence and `θ : x ↦ x + t` a translation of the fine lattice which is an isometry of
the sequence (`SignedPerm.IsoData` for the trivial signed permutation `idPerm`).  Upstream's proof
of Core `thm:unit-lattice`(iv) transports the operators of a pair `d` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:landau-operators`) along an isometry under
conditions on the averages at the configuration; the transport of the inputs of the operators is
`SignedPerm.dataTransport_of_maps`.  For the translations no condition is needed: the averages
commute with `θ` at every configuration (`Core/AverageTranslation.lean`,
`Core/SequenceTranslation.lean`), and so do the compressions and the Hessian.  This file proves
the remaining commutation and assembles the transport of the pairs:

* the second-order remainder `𝖢^{(2)}` (`PairConcrete.C2_translate`), the second derivative at `0`
  of the dimensionless forms, which commute with `θ` (`PairConcrete.remMap_translate`);
* the transport of the pairs at a configuration `U` and its translate `θU`
  (`SignedPerm.averagesTransport_translate`, `SignedPerm.dataTransport_translate`), along the plain
  translations `translateForm0`, `translateForm`, `bptTranslate`, `rowsTranslate` of the
  `0`-forms, of the `1`-forms, of the functions on `𝐁` and of the functions on the bonds of the
  layers (`iso0LE_idPerm`, `isoFormCLE_idPerm`, `isoBLE_idPerm`, `lbTransport_idPerm`: the
  transports along `idPerm` are these translations).

This is the covariance which Supplement `S-sec:symbols` ("Cosets") uses: "every operator above is
a translation-covariant function of the background".  With `PairConcrete.Data.Transport.stepG1_eq`
and its companions, the operators `G₁(U, j)`, `H₁(U, j)` and `(Q G₁ Q^*)ᴰ - 𝖺` of a step commute
with the translations which fix the configuration and the current.

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.iso0LE_idPerm`, `isoFormCLE_idPerm`, `isoBLE_idPerm`:
  the transports along the translations are the plain translations.
* `CoreLean.PairConcrete.C2_translate`.
* `CoreLean.RetainedSmallField.SignedPerm.averagesTransport_translate`,
  `CoreLean.RetainedSmallField.SignedPerm.dataTransport_translate`.

## References

* Core, `lem:average`(iv), `def:operators`, `def:relative-average-order`,
  `def:landau-operators`, `def:grid-maps`(iii), the proof of `thm:unit-lattice`(iv).
* Supplement, `S-sec:symbols`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open StraightExtension RelativeAverage Lattices SequenceIndex SequenceAverages SequenceOperators
  MultiscaleAverages RetainedSmallField SignedPerm

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The transports along the translations as linear equivalences -/

namespace RetainedSmallField.SignedPerm

@[simp]
theorem iso0LE_idPerm {n : ℕ} [NeZero n] (t : Site n) :
    idPerm.iso0LE (N := N) t = (translateForm0 t).toLinearEquiv :=
  LinearEquiv.ext fun l ↦ iso0_idPerm t l

/-- Upstream's transport of the `1`-forms along a translation is the translation, at every
configuration. -/
@[simp]
theorem isoFormCLE_idPerm {n : ℕ} [NeZero n] (t : Site n) (U : Config N n) :
    idPerm.isoFormCLE t U = translateForm t :=
  ContinuousLinearEquiv.ext (funext fun A ↦ isoForm_idPerm t U A)

@[simp]
theorem isoBLE_idPerm {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)}
    (hd : idPerm.IsoData S J t) :
    idPerm.isoBLE (N := N) S hd = (bptTranslate hd).toLinearEquiv :=
  LinearEquiv.ext fun μ ↦ funext fun y' ↦ by
    obtain ⟨y, rfl⟩ := (idPerm.bpEquiv S hd).surjective y'
    rw [isoBLE_apply, isoB_img, ContinuousLinearEquiv.coe_toLinearEquiv,
      bptTranslate_apply_bpEquiv]

end RetainedSmallField.SignedPerm

variable {S : SeqDom} {J : ℕ} {t : Site (SequenceAverages.N0 S)} (hd : idPerm.IsoData S J t)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ)

/-! ### `𝖢^{(2)}` -/

/-- **The second-order remainder of a sequence commutes with its translations**
(`def:landau-operators`(iii), `def:relative-average-order`): `𝖢^{(2)}(θU)(θA₁, θA₂)(θc) =
𝖢^{(2)}(U)(A₁, A₂)(c)`, for every configuration: the dimensionless forms commute with `θ`
(`PairConcrete.remMap_translate`), and so do their second derivatives at `0`
(`ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp`). -/
theorem PairConcrete.C2_translate (U : Config N (SequenceAverages.N0 S))
    (A₁ A₂ : Form1 N (SequenceAverages.N0 S)) (c : LBond S) :
    C2 S inN log (translate U t) (translateForm t A₁) (translateForm t A₂)
        (idPerm.lbEquiv S hd c) =
      C2 S inN log U A₁ A₂ c := by
  have e := ContinuousLinearEquiv.fderiv_fderiv_apply_of_comp_eventuallyEq_comp (translateForm t)
    (ContinuousLinearEquiv.refl ℂ Mat) (f := remMap S inN log U c)
    (g := remMap S inN log (translate U t) (idPerm.lbEquiv S hd c))
    (Filter.Eventually.of_forall fun A ↦ remMap_translate hd inN log U c A) (x := 0) A₁ A₂
  rw [map_zero, ContinuousLinearEquiv.refl_apply] at e
  simp only [C2, LinearMap.mk₂_apply]
  rw [e]
  rfl

/-! ### The compression of the `1`-forms -/

/-- **The compression of the `1`-forms commutes with the translations which preserve `Ω_D`**:
`π_D θA = θ π_D A`. -/
theorem SequenceOperators.piF1_translateForm {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}
    [NeZero n] (t : Site n) {D : Set (Site n)} (hD : ∀ x, x ∈ D ↔ x + t ∈ D) (A : Form1 N n) :
    piF1 hG D (translateForm t A) = translateForm t (piF1 hG D A) := by
  funext μ x
  have hb : x ∈ bondsOf D μ ↔ x - t ∈ bondsOf D μ := by
    change (x ∈ D ∧ x + unit n μ ∈ D) ↔ (x - t ∈ D ∧ x - t + unit n μ ∈ D)
    rw [hD (x - t), hD (x - t + unit n μ), sub_add_cancel,
      show x - t + unit n μ + t = x + unit n μ by abel]
  simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, translateForm_apply]
  by_cases hx : x ∈ bondsOf D μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hb.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hb.2 hx)]

/-! ### The transport of the pairs -/

namespace RetainedSmallField.SignedPerm

/-- **The averages of two pairs at `U` and at its translate are intertwined by the translations**
(Core `def:operators`, `def:landau-operators`(iii), `lem:average`(iv), `def:grid-maps`(iii)): for
pairs `d`, `d'` with the same averages (`inN`, `log`) and configurations `U` and `θU`, the
translations of the `0`-forms, of the `1`-forms, of the functions on `𝐁` and of the functions on
the bonds of the layers intertwine `Q'`, `Q` and `𝖢^{(2)}` at `d` and `d'`, at every configuration
(`SequenceOperators.Qpseq_translate`, `SequenceAverages.Qseq_translate`,
`PairConcrete.C2_translate`). -/
theorem averagesTransport_translate {d d' : PairConcrete.Data S N} (hin : d'.inN = d.inN)
    (hlog : d'.log = d.log) (hU' : d'.U = translate d.U t) :
    d.AveragesTransport d' (translateForm0 t).toLinearEquiv (translateForm t).toLinearEquiv
      (bptTranslate hd).toLinearEquiv (rowsTranslate hd).toLinearEquiv := by
  obtain ⟨inN, log, U, J₀, aa, Ω⟩ := d
  obtain ⟨inN', log', U', J₀', aa', Ω'⟩ := d'
  simp only at hin hlog hU' ⊢
  subst hin hlog hU'
  refine ⟨fun lam ↦ funext fun y' ↦ ?_, fun A ↦ funext fun c' ↦ ?_,
    fun A₁ A₂ ↦ funext fun c' ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (idPerm.bpEquiv S hd).surjective y'
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
      bptTranslate_apply_bpEquiv]
    exact Qpseq_translate hd _ _ U lam y
  · obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
      rowsTranslate_apply_lbEquiv]
    exact SequenceAverages.Qseq_translate hd _ _ U A c
  · obtain ⟨c, rfl⟩ := (idPerm.lbEquiv S hd).surjective c'
    rw [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
      rowsTranslate_apply_lbEquiv]
    exact PairConcrete.C2_translate hd _ _ U A₁ A₂ c

/-- **The translations transport the inputs of the operators of the pairs at every configuration**
(Core `def:landau-operators`, `def:grid-maps`(iii), the proof of `thm:unit-lattice`(iv)(b); the
covariance of Supplement `S-sec:symbols`, "Cosets"): for pairs `d`, `d'` with the same averages,
the configurations `U` and `θU`, the currents `J` and `θJ`, the same constant `𝖺` and the same
domain `Ω_D`, preserved by `θ`, the translations of the `0`-forms, of the `1`-forms, of the
functions on `𝐁` and of the functions on the bonds of the layers intertwine the inputs of the
operators at `d` and `d'`.  Unlike `SignedPerm.dataTransport`, the configuration is arbitrary:
the averages commute with `θ` at every configuration (`averagesTransport_translate`), the
compressions commute with `θ` (`SequenceOperators.piF1_translateForm`), and so does the Hessian
(`WilsonLoop.hessLin_translate`); the rest is `dataTransport_of_maps` at `idPerm`. -/
theorem dataTransport_translate [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {d d' : PairConcrete.Data S N} (hin : d'.inN = d.inN) (hlog : d'.log = d.log)
    (hU' : d'.U = translate d.U t) (hJ : d'.J = translateForm t d.J) (haa : d'.aa = d.aa)
    (hΩ : d'.ΩD = d.ΩD) (hD : ∀ x, x ∈ d.ΩD ↔ x + t ∈ d.ΩD) :
    d.Transport hG d' (translateForm0 t).toLinearEquiv (translateForm t).toLinearEquiv
      (bptTranslate hd).toLinearEquiv (rowsTranslate hd).toLinearEquiv := by
  have V : ∀ j, Config N (nn (hS S) S.mT S.k j) := fun _ ↦ oneC
  have h := idPerm.dataTransport_of_maps S hd hG
    (hU'.trans (idPerm_config_eq_translate t d.U).symm) (hJ.trans (isoForm_idPerm t d.U _).symm)
    haa hΩ (fun x ↦ by rw [idPerm_apply]; exact hD x) V
    (fun A ↦ by rw [isoForm_idPerm, isoForm_idPerm]; exact piF1_translateForm hG t hD A)
    (fun A ↦ by
      rw [idPerm_config_eq_translate, isoForm_idPerm, isoForm_idPerm,
        WilsonLoop.hessLin_translate, piF1_translateForm hG t hD])
    (fun ν ↦ by
      rw [lbTransport_idPerm, ContinuousLinearEquiv.coe_toLinearEquiv, rowsTranslate_apply,
        rowsTranslate_apply]
      rfl)
    (by
      rw [iso0LE_idPerm, isoFormCLE_idPerm, isoBLE_idPerm, lbTransport_idPerm]
      exact averagesTransport_translate hd hin hlog hU')
  rwa [iso0LE_idPerm, isoFormCLE_idPerm, isoBLE_idPerm, lbTransport_idPerm] at h

end RetainedSmallField.SignedPerm

end CoreLean
