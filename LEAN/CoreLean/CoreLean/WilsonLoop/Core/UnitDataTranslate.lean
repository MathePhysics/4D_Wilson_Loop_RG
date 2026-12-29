module

public import CoreLean.WilsonLoop.Core.BlochNormalisationTranslation

/-!
# Data of the unit form related by a translation

Supplement `S-sec:symbols` ("Cosets": "every operator above is a translation-covariant function of
the background"): the data `d'` of the form of a step are the translate of the data `d` by a
translation `t` of the block lattice (`UnitFormData.IsTranslate`) when they have the same radius
and sets, the average of `d'` is the translate of that of `d` by `L t`, and the form of `d'` is the
pull-back of that of `d`.  The two operators of the normalisation, the map of the central bonds and
the form `Γ`, of translated data are then conjugate by the pull-back along the translation
(`UnitFormData.IsTranslate.centralMap_lieFormPullbackL2`,
`UnitFormData.IsTranslate.starGamma_lieFormPullbackL2`), and so are their restrictions of `log Z`
to the Bloch blocks (`UnitFormData.IsTranslate.blochLogNormalisation_eq`).

On the torus, the data at the lift of a translation of `T^{(n+1)}` are the translate of the data
(`isTranslate_torusUnitData_liftTranslation`).

## Main definitions

* `UnitFormData.IsTranslate hG d d' t`: the data `d'` are the translate of `d` by `t`.

## Main statements

* `UnitFormData.IsTranslate.centralMap_lieFormPullbackL2`,
  `UnitFormData.IsTranslate.starGamma_lieFormPullbackL2`: the operators of translated data are
  conjugate by the pull-back along the translation.
* `UnitFormData.IsTranslate.blochLogNormalisation_eq`: so are the restrictions of `log Z`.
* `UnitFormData.IsTranslate.proj_translateForm`: the projections of translated data commute with
  the translation.
* `isTranslate_torusUnitData_liftTranslation`: the torus data at the lift of a translation.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 2).
* Core `def:unit-form`, `def:unit-average`, `lem:permuted-grid-maps`.
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]

/-- **The data `d'` are the translate of the data `d` by `t`** (Supplement `S-sec:symbols`,
"Cosets"; Core `def:unit-form`, `lem:permuted-grid-maps`): the same radius and sets, the average
of `d'` is the translate `θ_{L t} V` of the average `V` of `d` (`k = θ_t.scale L`), and the form of
`d'` is the pull-back of that of `d`, `Δ'(k^*_V X, k^*_V X') = Δ(X, X')`.  On the torus these are
the data at the lift of a translation (`isTranslate_torusUnitData_liftTranslation`). -/
structure IsTranslate (d d' : UnitFormData N L m) (t : Site m) : Prop where
  /-- The same radius of the logarithm of the averages. -/
  r_eq : d'.r = d.r
  /-- The same sets of the coordinates. -/
  sets_eq : d'.sets = d.sets
  /-- The average of `d'` is the translate of that of `d`. -/
  config_eq : d'.config = AverageHolo.act ((LatticeSymm.translation t).scale L).bond d.config
  /-- The form of `d'` is the pull-back of that of `d`. -/
  unitForm_formPullback : ∀ X X' : Form1 N (L * m),
    unitForm hG d' (((LatticeSymm.translation t).scale L).formPullback d.config X)
      (((LatticeSymm.translation t).scale L).formPullback d.config X') = unitForm hG d X X'

namespace IsTranslate

variable {hG} {d d' : UnitFormData N L m} {t : Site m} (hd : d.IsTranslate hG d' t)
  (hS : d.sets.IsTranslationInvariant)
include hd hS

omit [NeZero m] in
/-- The coarse bonds of `d'` are the pre-images of those of `d` under the translation. -/
theorem imageBond_mem_coarse_iff (c : Fin 4 × Site m) :
    (LatticeSymm.translation t).imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse := by
  rw [hS.imageBond_mem_coarse_iff, hd.sets_eq]

/-- The star bonds of `d'` are the pre-images of those of `d` under the translation. -/
theorem imageBond_mem_starBonds_iff (b : Fin 4 × Site (L * m)) :
    ((LatticeSymm.translation t).scale L).imageBond b ∈ d.sets.starBonds ↔
      b ∈ d'.sets.starBonds := by
  rw [hS.imageBond_mem_starBonds_iff, hd.sets_eq]

/-- **The projections of translated data commute with the translation**
(`UnitFormData.proj_formPullback`): `C' (B(·, L t + ·)) = (C B)(·, L t + ·)`, the pull-back along
the translation by `L t` being the translation of the forms
(`LatticeSymm.formPullback_scale_translation_apply`). -/
theorem proj_translateForm (hL : Odd L) (B : Form1 N (L * m)) :
    d'.proj (fun μ x ↦ B μ (scaleSite L t + x)) = fun μ x ↦ d.proj B μ (scaleSite L t + x) := by
  have h := proj_formPullback hL (isUnitAvgLogCovariant_translation _ _ t) hd.r_eq hd.config_eq
    (hd.imageBond_mem_coarse_iff hS) B
  simpa only [LatticeSymm.formPullback_scale_translation_apply] using h

variable (hr : G.IsLogRadius d.r) (hL : Odd L) (hV : LatticeKappa.IsGField G d.config)
include hL hV

include hr in
/-- **The maps of the central bonds of translated data are conjugate by the translation**
(`UnitFormData.centralMap_lieFormPullbackL2_translation`). -/
theorem centralMap_lieFormPullbackL2 (f : LieSpace.L2 hG d.sets.coarse) :
    d'.centralMap hG ((LatticeSymm.translation t).lieFormPullbackL2 hG (hV.blockAverage hG hr) _ _
      (hd.imageBond_mem_coarse_iff hS) f) =
      (LatticeSymm.translation t).lieFormPullbackL2 hG (hV.blockAverage hG hr) _ _
        (hd.imageBond_mem_coarse_iff hS) (d.centralMap hG f) :=
  centralMap_lieFormPullbackL2_translation hG hr hL hV hd.r_eq hd.config_eq _ f

/-- **The forms `Γ` of translated data are conjugate by the translation**
(`UnitFormData.starGammaOf_lieFormPullbackL2`). -/
theorem starGamma_lieFormPullbackL2 (f : LieSpace.L2 hG d.sets.starBonds) :
    d'.starGamma hG (((LatticeSymm.translation t).scale L).lieFormPullbackL2 hG hV _ _
      (hd.imageBond_mem_starBonds_iff hS) f) =
      ((LatticeSymm.translation t).scale L).lieFormPullbackL2 hG hV _ _
        (hd.imageBond_mem_starBonds_iff hS) (d.starGamma hG f) :=
  starGammaOf_lieFormPullbackL2 hG hL hV (isUnitAvgLogCovariant_translation _ _ t) hd.r_eq
    hd.config_eq (hd.imageBond_mem_coarse_iff hS) _ hd.unitForm_formPullback f

include hr in
/-- **The restrictions of `log Z` to the Bloch blocks agree at translated data**
(`UnitFormData.blochLogNormalisation_translation`). -/
theorem blochLogNormalisation_eq (hS' : d'.sets.IsTranslationInvariant) {H : Type*}
    [AddCommGroup H] [Fintype H] (φ : H →+ Site m) (ψ₀ : AddChar H ℂ)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    d'.blochLogNormalisation hG hS' φ ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O :=
  blochLogNormalisation_translation hG hS hS' φ ψ₀ hr hL hV hd.r_eq hd.config_eq
    (hd.imageBond_mem_coarse_iff hS) (hd.imageBond_mem_starBonds_iff hS)
    hd.unitForm_formPullback O

end IsTranslate

end UnitFormData

/-! ### The data of the torus at the lift of a translation -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} [CompactSpace G.carrier]
  (hr : G.IsLogRadius r)

include hr in
/-- **The data of the torus at the lift of a translation are the translate of the data**
(Supplement `S-sec:symbols`, "Cosets"): at a gauge field `U` with values in `G`, the data at
`ĥU`, `ĥ` the lift of the translation by `b` of `T^{(n+1)}`, have the same radius and sets, the
translated average (`config_torusUnitData_act`) and the pulled-back form
(`unitForm_torusUnitData_liftTranslation`). -/
theorem isTranslate_torusUnitData_liftTranslation {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) (b : Site (S.cellNum (n + 1))) :
    (torusUnitData hG S e he R r n hn U).IsTranslate hG
      (torusUnitData hG S e he R r n hn (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
        (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U)) b where
  r_eq := (r_torusUnitData hG _).trans (r_torusUnitData hG U).symm
  sets_eq := (sets_torusUnitData hG _).trans (sets_torusUnitData hG U).symm
  config_eq := config_torusUnitData_act (e := e) (he := he) (R := R) (hn := hn) hG hr hU
    (LatticeSymm.translation b)
  unitForm_formPullback := unitForm_torusUnitData_liftTranslation (e := e) (he := he) (R := R)
    (hn := hn) hG hr hU b

end Torus

end WilsonLoop

end CoreLean
