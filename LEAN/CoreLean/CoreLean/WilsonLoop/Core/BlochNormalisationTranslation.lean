module

public import CoreLean.WilsonLoop.Core.BlochNormalisation
public import CoreLean.WilsonLoop.Core.TorusStepFormTranslation
public import CoreLean.WilsonLoop.Core.UnitChartLatticeSymm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussianIsometry

/-!
# The restrictions of `log Z` to the Bloch blocks are invariant under the translations

Supplement `S-sec:symbols` ("Cosets"), Step 2 of `S-prop:one-loop-window`: the restrictions
`log Z_O = -log |det (L q)_O| + log ∫_{X_O} e^{-⟨B̃, Γ_O B̃⟩/2} dB̃` of `log Z`
(`UnitFormData.blochLogNormalisation`) to the Bloch blocks of the translations `T_p` agree at data
`d`, `d'` whose averages are related by a translation `t` of the block lattice, `V' = θ_{L t} V`,
with the same radius and the form of `d'` the pull-back of that of `d`
(`UnitFormData.blochLogNormalisation_translation`):

* the pull-backs along the translation of the `ℓ²` functions on the coarse bonds and on the star
  bonds (`LatticeSymm.lieFormPullbackL2`, plain translations: the weights are trivial) commute with
  `T_p`, translations commuting with each other
  (`CoordinateSets.isKerIntertwining_lieFormPullbackL2_coarse`, `..._starBonds`);
* they conjugate the maps of the central bonds and the forms `Γ` of the two data
  (`UnitFormData.centralMap_lieFormPullbackL2_translation`,
  `UnitFormData.starGammaOf_lieFormPullbackL2`), so the determinants of the blocks have equal
  absolute values and the Gaussian integrals of the blocks agree
  (`Representation.abs_det_blochBlockMap_of_apply_eq`,
  `Representation.blochGaussianIntegral_of_apply_eq`).

On the torus the data of a step at `U` and at the pull-back of `U` along the lift of a translation
of `T^{(n+1)}` are so related: the average is the pull-back (`config_torusUnitData_act`) and so is
the form, at every configuration in the domain of the form
(`unitForm_torusUnitData_liftTranslation`: the operators of the pairs are carried by the
translations of the fine lattice with no condition at the moved configuration,
`transport_torusUnitData_translate`).  Hence
`blochLogNormalisation_torusUnitData_liftTranslation`, the invariance on which the restrictions of
`log Z^{(j)}` to the cosets rest (`ZeroCouplingSetting.levelBlochLogNormalisation_liftTranslate`).

## Main statements

* `CoreLean.WilsonLoop.UnitFormData.blochLogNormalisation_translation`.
* `CoreLean.WilsonLoop.exists_transport_torusUnitData_liftTranslation`: the pairs are transported
  along the lift of a translation by the pull-backs.
* `CoreLean.WilsonLoop.unitForm_torusUnitData_liftTranslation`,
  `CoreLean.WilsonLoop.blochLogNormalisation_torusUnitData_liftTranslation`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window` (Step 2).
* Core `def:unit-form`, `def:unit-average`, `def:grid-maps`(iii), `lem:permuted-grid-maps`.
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The translations commute with `T_p` -/

namespace CoordinateSets

variable {L m : ℕ} [NeZero m] {S S' : CoordinateSets L m} (hS : S.IsTranslationInvariant)
  (hS' : S'.IsTranslationInvariant) {H : Type*} [AddCommGroup H] (φ : H →+ Site m)
  (ψ₀ : AddChar H ℂ) {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero m] in
/-- **The pull-back along a translation of the `ℓ²` functions on the coarse bonds commutes with
`T_p`** (`LatticeSymm.isIntertwiningMap_lieFormPullbackL2_translation`). -/
theorem isKerIntertwining_lieFormPullbackL2_coarse {V : Config N m}
    (hV : LatticeKappa.IsGField G V) (t : Site m)
    (hT : ∀ c, (LatticeSymm.translation t).imageBond c ∈ S.coarse ↔ c ∈ S'.coarse) :
    (S.coarseRep hS φ (LieSpace hG)).IsKerIntertwining (S'.coarseRep hS' φ (LieSpace hG)) ψ₀
      ((LatticeSymm.translation t).lieFormPullbackL2 hG hV S.coarse S'.coarse
        hT).toLinearEquiv := by
  let := S.coarseAddAction hS φ
  let := S'.coarseAddAction hS' φ
  exact LatticeSymm.isIntertwiningMap_lieFormPullbackL2_translation _ φ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) t hT

/-- **The pull-back along a translation of the `ℓ²` functions on the star bonds commutes with
`T_p`**: the pull-back along `θ_t.scale L = θ_{L t}`
(`LatticeSymm.isIntertwiningMap_lieFormPullbackL2_translation`). -/
theorem isKerIntertwining_lieFormPullbackL2_starBonds [NeZero (L * m)] {V : Config N (L * m)}
    (hV : LatticeKappa.IsGField G V) (t : Site m)
    (hT : ∀ b, ((LatticeSymm.translation t).scale L).imageBond b ∈ S.starBonds ↔
      b ∈ S'.starBonds) :
    (S.starRep hS φ (LieSpace hG)).IsKerIntertwining (S'.starRep hS' φ (LieSpace hG)) ψ₀
      (((LatticeSymm.translation t).scale L).lieFormPullbackL2 hG hV S.starBonds S'.starBonds
        hT).toLinearEquiv := by
  let := S.starAddAction hS φ
  let := S'.starAddAction hS' φ
  exact LatticeSymm.isIntertwiningMap_lieFormPullbackL2_translation _
    (fun g ↦ scaleSite L (φ g)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (scaleSite L t) hT

end CoordinateSets

/-! ### The restrictions of `log Z` at data related by a translation -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero m] [NeZero (L * m)]
  {d d' : UnitFormData N L m} (hS : d.sets.IsTranslationInvariant)
  (hS' : d'.sets.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
  (φ : H →+ Site m) (ψ₀ : AddChar H ℂ)

/-- **The restrictions of `log Z` to the Bloch blocks agree at data related by a translation**
(Supplement `S-sec:symbols`, "Cosets"; Step 2 of `S-prop:one-loop-window`): for blocks of an odd
side `L`, if the average of `d'` is the translate by `L t` of that of `d` (`k = θ_t.scale L`), a
gauge field with values in `G`, the two data have the same radius, the sets of `d'` are the
pre-images of those of `d`, and the form of `d'` is the pull-back of that of `d`, then
`log Z_O(d') = log Z_O(d)` for every block `O`. The pull-backs of
the `ℓ²` functions on the coarse and on the star bonds commute with `T_p` and conjugate the maps
of the central bonds and the forms `Γ` of the two data
(`centralMap_lieFormPullbackL2_translation`, `starGammaOf_lieFormPullbackL2`). -/
theorem blochLogNormalisation_translation (hr : G.IsLogRadius d.r) (hL : Odd L)
    (hV : LatticeKappa.IsGField G d.config) {t : Site m}
    (hrr : d'.r = d.r)
    (hcfg : d'.config = AverageHolo.act ((LatticeSymm.translation t).scale L).bond d.config)
    (hT' : ∀ c, (LatticeSymm.translation t).imageBond c ∈ d.sets.coarse ↔ c ∈ d'.sets.coarse)
    (hTs : ∀ b, ((LatticeSymm.translation t).scale L).imageBond b ∈ d.sets.starBonds ↔
      b ∈ d'.sets.starBonds)
    (hform : ∀ X X' : Form1 N (L * m),
      unitForm hG d' (((LatticeSymm.translation t).scale L).formPullback d.config X)
        (((LatticeSymm.translation t).scale L).formPullback d.config X') = unitForm hG d X X')
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    d'.blochLogNormalisation hG hS' φ ψ₀ O = d.blochLogNormalisation hG hS φ ψ₀ O := by
  have hVc := hV.blockAverage hG hr
  have hc := d.sets.isUnitary_coarseRep hS φ (E := LieSpace hG)
  have hc' := d'.sets.isUnitary_coarseRep hS' φ (E := LieSpace hG)
  have hs := d.sets.isUnitary_starRep hS φ (E := LieSpace hG)
  have hs' := d'.sets.isUnitary_starRep hS' φ (E := LieSpace hG)
  have hPc := CoordinateSets.isKerIntertwining_lieFormPullbackL2_coarse hS hS' φ ψ₀ hG hVc t hT'
  have hdet := abs_det_blochBlockMap_of_apply_eq (f' := d'.centralMap hG) _ _ hPc hPc hc hc'
    (centralMap_lieFormPullbackL2_translation hG hr hL hV hrr hcfg hT') O
  have hint := blochGaussianIntegral_of_apply_eq (A' := d'.starGamma hG) _
    (CoordinateSets.isKerIntertwining_lieFormPullbackL2_starBonds hS hS' φ ψ₀ hG hV t hTs) hs hs'
    (starGammaOf_lieFormPullbackL2 hG hL hV (isUnitAvgLogCovariant_translation _ _ t) hrr hcfg hT'
      hTs hform) O
  exact congrArg₂ (fun a b ↦ -Real.log a + Real.log b) hdet hint

end UnitFormData

/-! ### The data of the torus at the lift of a translation -/

section Torus

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} [NeZero R] {r : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} [CompactSpace G.carrier]
  (hr : G.IsLogRadius r)

omit [CompactSpace G.carrier] in
/-- **The pairs of the torus data are transported along the lift of a translation by the
pull-backs** (`transport_torusUnitData_translate`): at every configuration `U`, the pairs at `U` and
at `ĥU`, `ĥ` the lift of the translation by `b` of `T^{(n+1)}`, are related by a transport
(`PairConcrete.Data.Transport`) whose maps on the fine `1`-forms and on the functions on the bonds
of the layers are the pull-backs `ĥ^*_U` (`torusFinePullback_translation`) and `ĥ`
(`torusLayerPullback_translation`). -/
theorem exists_transport_torusUnitData_liftTranslation (b : Site (S.cellNum (n + 1)))
    (U : Config N S.size) :
    ∃ e₀ eB, PairConcrete.Data.Transport (S := torusOldSeq S e he R n hn) hG
      (torusUnitData hG S e he R r n hn U).pair
      (torusUnitData hG S e he R r n hn (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
        (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U)).pair
      e₀ (torusFinePullback S e he R n hn (LatticeSymm.translation b) U).toLinearEquiv eB
      (torusLayerPullback S e he R r n hn (LatticeSymm.translation b) U) := by
  have ht := transport_torusUnitData_translate hG r
    (isoData_torusFineSymm_translation S e he R n hn b)
    (translate_shift_inv_torusFineSymm_translation_eq_act b U)
  rw [← torusFinePullback_translation b U, ← torusLayerPullback_translation (r := r) b U] at ht
  exact ⟨_, _, ht⟩

include hr in
/-- **The form of the torus data is carried by the lifts of the translations of `T^{(n+1)}`**
(Core `def:unit-form`, `lem:permuted-grid-maps`; Supplement `S-sec:symbols`, "Cosets": "every
operator above is a translation-covariant function of the background"): at every gauge field `U`
with values in `G`, for the lift `ĥ` of the translation by `b`,
`Δ^{(n)}_{ĥU}(k^*_V X, k^*_V X') = Δ^{(n)}_U(X, X')`, `k = θ_b.scale L`.  Unlike the other
symmetries (`unitForm_torusUnitData_act`), nothing is assumed at `ĥU`, nor a bound on the loops of
`V`, nor that the transports are means: the operators of the pairs are carried by the
translations of the fine lattice at every configuration (`transport_torusUnitData_translate`), and
so are the left side of `eq:unit-average` (`isUnitAvgLogCovariant_translation`) and the
gauge-fixing form (`unitGaugeForm_pullback_translation`;
`unitForm_torusUnitData_act_of_transport`). -/
theorem unitForm_torusUnitData_liftTranslation {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (b : Site (S.cellNum (n + 1)))
    (X X' : Form1 N (S.L * S.cellNum (n + 1))) :
    unitForm hG (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
          (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U))
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X)
        (((LatticeSymm.translation b).scale S.L).formPullback
          (torusUnitData hG S e he R r n hn U).config X') =
      unitForm hG (torusUnitData hG S e he R r n hn U) X X' := by
  obtain ⟨_, _, ht⟩ := exists_transport_torusUnitData_liftTranslation hG (e := e) (he := he)
    (R := R) (r := r) (hn := hn) b U
  exact unitForm_torusUnitData_act_of_transport hG hr hU (isUnitAvgLogCovariant_translation _ _ b)
    (fun B B' ↦ unitGaugeForm_pullback_translation _ b (fun _ ↦ by simp only [Finset.mem_univ])
      B B') ht X X'

include hr in
/-- **The data of the torus are invariant under the translations whose lifts fix the
configuration** (`UnitFormData.IsInvariant`): at a gauge field `U` with values in `G` which is
fixed by the lift of the translation by `b`, the average is invariant under `k = θ_b.scale L`
(`config_torusUnitData_act`) and the form under the
pull-back `k^*_V` (`unitForm_torusUnitData_liftTranslation`).  Unlike `isInvariant_torusUnitData`
for the other symmetries, neither a bound on the loops of the average nor mean transports are
needed. -/
theorem isInvariant_torusUnitData_liftTranslation {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U) {b : Site (S.cellNum (n + 1))}
    (hinv : AverageHolo.act ((S.cells (n + 1) hn).liftSymm
      (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U = U) :
    (torusUnitData hG S e he R r n hn U).IsInvariant hG (LatticeSymm.translation b) where
  act_config := by
    have e := config_torusUnitData_act (e := e) (he := he) (R := R) (hn := hn) hG hr hU
      (LatticeSymm.translation b)
    rw [hinv] at e
    exact e.symm
  unitForm_formPullback X X' := by
    have e := unitForm_torusUnitData_liftTranslation (e := e) (he := he) (R := R) (hn := hn) hG hr
      hU b X X'
    rwa [hinv] at e

include hr in
/-- **The restrictions of `log Z` to the Bloch blocks are invariant under the lifts of the
translations of `T^{(n+1)}`** (Supplement `S-sec:symbols`, "Cosets"; Step 2 of
`S-prop:one-loop-window`): at every gauge field `U` with values in `G`, the restrictions of
`log Z` at `ĥU`, `ĥ` the lift of the translation by
`b`, are those at `U`. The data at `ĥU` have the translated average (`config_torusUnitData_act`),
the same sets, and the
pulled-back form (`unitForm_torusUnitData_liftTranslation`), so
`UnitFormData.blochLogNormalisation_translation` applies. -/
theorem blochLogNormalisation_torusUnitData_liftTranslation {U : Config N S.size}
    (hU : LatticeKappa.IsGField G U)
    (b : Site (S.cellNum (n + 1)))
    {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site (S.cellNum (n + 1)))
    (ψ₀ : AddChar H ℂ) (hS : (torusUnitData hG S e he R r n hn U).sets.IsTranslationInvariant)
    (hS' : (torusUnitData hG S e he R r n hn
      (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
          (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U)).sets
        |>.IsTranslationInvariant)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    (torusUnitData hG S e he R r n hn
        (AverageHolo.act ((S.cells (n + 1) hn).liftSymm
          (LatticeSymm.translation b : LatticeSymm (S.cellNum (n + 1)))).bond U)
      ).blochLogNormalisation hG hS' φ ψ₀ O =
      (torusUnitData hG S e he R r n hn U).blochLogNormalisation hG hS φ ψ₀ O :=
  UnitFormData.blochLogNormalisation_translation hG hS hS' φ ψ₀ hr S.odd_L
    (isGField_config_torusUnitData hG hr hU)
    ((r_torusUnitData hG _).trans (r_torusUnitData hG U).symm)
    (config_torusUnitData_act hG hr hU (LatticeSymm.translation b))
    (fun c ↦ by rw [hS.imageBond_mem_coarse_iff, sets_torusUnitData, sets_torusUnitData])
    (fun c ↦ by rw [hS.imageBond_mem_starBonds_iff, sets_torusUnitData, sets_torusUnitData])
    (unitForm_torusUnitData_liftTranslation hG hr hU b) O

end Torus

end WilsonLoop

end CoreLean
