module

public import CoreLean.WilsonLoop.Core.LayerRowsTranslation
public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.TranslationCovariance
public import CoreLean.WilsonLoop.Core.UnitBondGamma
public import CoreLean.WilsonLoop.Core.UnitChartLatticeSymm
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TranslationPiCompress

/-!
# The operator `Γ_β` on all the bonds commutes with the translations

Supplement `S-sec:symbols`, "Cosets": the operators of a step are covariant functions of the
background.  On all the bonds of the unit lattice, with no boundary, the operator
`Γ_β = C^* β C` (`UnitFormData.bondGammaOf`) commutes with the translations by `L a` of the
functions on the bonds whenever the data are invariant under the translation by `a` of the block
lattice and `β` is invariant under the pull-back along it
(`UnitFormData.bondGammaOf_commute_bondTranslationRep`): the pull-back of the forms along a
translation reads the forms at the translated points (`LatticeSymm.formPullback_translation_apply`,
`valForm1L2_bondTranslationRep`), the projection `C` commutes with it
(`UnitFormData.IsInvariant.proj_formPullback`), so the quadratic form `B ↦ Re β(C B, C B)` is
invariant, and its operator commutes with the translations, which preserve the pairing
(`formOperator_map`).
The star bonds are invariant under these translations, so the compression `Γ_β` on the star bonds
commutes with them too (`UnitFormData.starGammaOf_commute_starRep`,
`Commute.piCompress_translation`), with no hypothesis on the average.

## Main statements

* `CoreLean.StraightExtension.translateForm_neg_eq_add_left`: `translateForm (-s) B = B(·, s + ·)`.
* `CoreLean.WilsonLoop.LatticeSymm.formPullback_translation_apply`: the pull-back along the
  translation by `s` reads the forms at `s + ·`.
* `CoreLean.WilsonLoop.valForm1L2_bondTranslationRep`: the translation of the `ℓ²` functions on the
  bonds, read as forms, is the pull-back along the translation.
* `CoreLean.WilsonLoop.reFormL2Operator_comp_bondTranslationRep`: the operators of two forms carried
  into each other by a translation are intertwined by it;
  `CoreLean.WilsonLoop.reFormL2Operator_commute_bondTranslationRep`: the operator of `Re β` commutes
  with the translations which preserve `β`.
* `CoreLean.WilsonLoop.UnitFormData.IsInvariant.proj_formPullback`,
  `CoreLean.WilsonLoop.UnitFormData.bondProj_commute_bondTranslationRep`: `C` commutes with the
  pull-back along the translations which fix the data, and `C_ℝ` with these translations.
* `CoreLean.WilsonLoop.UnitFormData.inner_bondGammaOf_toLp_eq_associated`: `⟪Γ_β B, B'⟫` is the
  polar form of `bondQuadForm`.
* `CoreLean.WilsonLoop.UnitFormData.bondQuadForm_bondTranslationRep`: the form
  `B ↦ Re β(C B, C B)` is invariant under the translations which fix the data and `β`.
* `CoreLean.WilsonLoop.UnitFormData.bondGammaOf_commute_bondTranslationRep`,
  `UnitFormData.bondGamma_commute_bondTranslationRep`: `Γ_β` and `Γ` on all the bonds commute with
  the translations which fix the data and `β`.
* `CoreLean.WilsonLoop.UnitFormData.starGammaOf_commute_starRep`,
  `UnitFormData.inner_starGammaOf_starRep`, `UnitFormData.inner_starGamma_starRep`: so do `Γ_β` and
  `Γ` on the star bonds, and their forms are invariant.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets").
* Core (`BALABAN_CORE.tex`) `def:unit-walks`(iii), `def:grid-maps`(iii) (the transports of the
  forms), `lem:permuted-grid-maps`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

variable {N : ℕ}

/-- **The translation of the forms by `-s` reads them at `s + ·`**:
`translateForm (-s) B = B(·, s + ·)`, the orientation of the translations of the bonds
(`bondTranslationRep`).  Compare `WilsonLoop.translateForm_neg`, `B(·, · + s)`. -/
theorem StraightExtension.translateForm_neg_eq_add_left {n : ℕ} (s : Site n) (B : Form1 N n) :
    translateForm (-s) B = fun μ x ↦ B μ (s + x) := by
  funext μ x
  rw [translateForm_apply, sub_neg_eq_add, add_comm]

namespace WilsonLoop

/-- **The pull-back of the forms along the translation by `s` reads them at `s + ·`**, at every
configuration (`LatticeSymm.formPullback_translation`,
`StraightExtension.translateForm_neg_eq_add_left`). -/
theorem LatticeSymm.formPullback_translation_apply {n : ℕ} (s : Site n) (V : Config N n)
    (B : Form1 N n) : (LatticeSymm.translation s).formPullback V B = fun μ x ↦ B μ (s + x) := by
  rw [formPullback_translation]
  exact StraightExtension.translateForm_neg_eq_add_left s B

/-- **The pull-back along the lift `L s` of the translation by `s` reads the forms at `L s + ·`**
(`LatticeSymm.scale_translation`, `LatticeSymm.formPullback_translation_apply`). -/
theorem LatticeSymm.formPullback_scale_translation_apply {m : ℕ} (L : ℕ) (s : Site m)
    (V : Config N (L * m)) (B : Form1 N (L * m)) :
    ((LatticeSymm.translation s).scale L).formPullback V B =
      fun μ x ↦ B μ (scaleSite L s + x) :=
  formPullback_translation_apply _ V B

open GaugeGroup

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The translation of the `ℓ²` functions on the bonds is the pull-back of the forms along the
translation** (Core `def:grid-maps`(iii), the transport of the `1`-forms by a translation;
`LatticeSymm.formPullback_translation_apply`), at every configuration: for `φ g = s`,
the function `B(μ, s + ·)`, read as a form, is `(θ_s)^*_V` of the form of `B`. -/
theorem valForm1L2_bondTranslationRep {n : ℕ} {H : Type*} [AddCommGroup H] (φ : H →+ Site n)
    {g : Multiplicative H} {s : Site n} (hg : φ g.toAdd = s) (V : Config N n)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.valForm1L2 hG n (bondTranslationRep φ hG g f) =
      (LatticeSymm.translation s).formPullback V (LieSpace.valForm1L2 hG n f) := by
  rw [LatticeSymm.formPullback_translation_apply]
  funext μ x
  rw [LieSpace.valForm1L2_apply, ofLp_bondTranslationRep_apply, LieSpace.valForm1L2_apply, hg]

variable (hG) in
/-- **The operators of two forms carried into each other by a translation are intertwined by it**
(Supplement `S-sec:symbols`, "Cosets"): if `β'(B(·, φ g + ·), B'(·, φ g + ·)) = β(B, B')` for all
the `1`-forms, then the operators of their real parts on the `𝔤`-valued `ℓ²` `1`-forms
(`reFormL2Operator`) satisfy `M_β' ∘ σ(g) = σ(g) ∘ M_β`, `σ` the translations of the bonds
(`bondTranslationRep`), which preserve the scalar product. -/
theorem reFormL2Operator_comp_bondTranslationRep {n : ℕ} [NeZero n] {H : Type*} [AddCommGroup H]
    (φ : H →+ Site n) {β β' : LinearMap.BilinForm ℂ (Form1 N n)} (g : Multiplicative H)
    (hβ : ∀ B B' : Form1 N n, β' (fun μ x ↦ B μ (φ g.toAdd + x)) (fun μ x ↦ B' μ (φ g.toAdd + x)) =
      β B B') :
    reFormL2Operator hG β' ∘ₗ bondTranslationRep φ hG g =
      bondTranslationRep φ hG g ∘ₗ reFormL2Operator hG β := by
  have hu := isUnitary_bondTranslationRep (φ := φ) (hG := hG)
  have hv (f : LieSpace.L2 hG (Fin 4 × Site n)) : LieSpace.valForm1L2 hG n
      (bondTranslationRep φ hG g f) = fun μ x ↦ LieSpace.valForm1L2 hG n f μ (φ g.toAdd + x) := by
    funext μ x
    rw [LieSpace.valForm1L2_apply, ofLp_bondTranslationRep_apply, LieSpace.valForm1L2_apply]
  refine LinearMap.ext fun f ↦ ext_inner_right ℝ fun f' ↦ ?_
  obtain ⟨f', rfl⟩ : ∃ f'', f' = bondTranslationRep φ hG g f'' :=
    ⟨bondTranslationRep φ hG g⁻¹ f', by rw [Representation.self_inv_apply]⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hu.inner_map_map, inner_reFormL2Operator_apply,
    inner_reFormL2Operator_apply, hv, hv, hβ]

/-- **The operator `M_β` of a form commutes with the translations which preserve the form**
(Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`): if `β` is invariant under the
pull-back along the translation by `s = φ g`, the operator of `Re β` (`reFormL2Operator`) commutes
with the translation of the `ℓ²` `1`-forms: the case `β' = β` of
`reFormL2Operator_comp_bondTranslationRep`, the pull-back being the translation of the forms
(`LatticeSymm.formPullback_translation_apply`). -/
theorem reFormL2Operator_commute_bondTranslationRep {n : ℕ} [NeZero n]
    {β : LinearMap.BilinForm ℂ (Form1 N n)} {V : Config N n} {s : Site n}
    (hβ : ∀ X X' : Form1 N n, β ((LatticeSymm.translation s).formPullback V X)
      ((LatticeSymm.translation s).formPullback V X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site n) {g : Multiplicative H} (hg : φ g.toAdd = s) :
    Commute (reFormL2Operator hG β) (bondTranslationRep φ hG g) :=
  reFormL2Operator_comp_bondTranslationRep hG φ g fun B B' ↦ by
    simpa only [LatticeSymm.formPullback_translation_apply, hg] using hβ B B'

namespace UnitFormData

variable [NeZero N] {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)

omit [NeZero N] in
/-- **The form of `Γ_β` on all the bonds**: `⟪Γ_β B, B'⟫` is the polar form of
`B ↦ Re β(C B, C B)` (`bondQuadForm`). -/
theorem inner_bondGammaOf_toLp_eq_associated (β : LinearMap.BilinForm ℂ (Form1 N (L * m)))
    (x y : Fin 4 × Site (L * m) → LieSpace hG) :
    inner ℝ (d.bondGammaOf hG β (WithLp.toLp 2 x)) (WithLp.toLp 2 y) =
      QuadraticMap.associated (bondQuadForm hG β d.proj) x y := by
  rw [← fluctPairing_formOperator, fluctPairing_apply_eq_inner]
  rfl

variable [NeZero m] {d} {a : Site m} (hS : d.sets.IsTranslationInvariant) (hL : Odd L)
  (ha : d.IsInvariant hG (LatticeSymm.translation a))
include hS hL ha

/-- **The projection `C` commutes with the pull-back along the translations which fix the data**
(Core `def:grid-maps`(iii), `lem:permuted-grid-maps`; `UnitFormData.proj_formPullback` at `d' = d`):
a translation carries the left side of `eq:unit-average` at every configuration
(`isUnitAvgLogCovariant_translation`), so no real average is needed. -/
theorem IsInvariant.proj_formPullback (B : Form1 N (L * m)) :
    d.proj (((LatticeSymm.translation a).scale L).formPullback d.config B) =
      ((LatticeSymm.translation a).scale L).formPullback d.config (d.proj B) :=
  UnitFormData.proj_formPullback hL (isUnitAvgLogCovariant_translation _ _ a) rfl
    ha.act_config.symm (hS.imageBond_mem_coarse_iff a) B

/-- **The projection `C_ℝ` on all the bonds commutes with the translations which fix the data**
(Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`): `C` commutes with the
pull-back along them (`IsInvariant.proj_formPullback`), hence its compression to the `𝔤`-valued
forms does (`compressForm1L2_comp_bondTranslationRep`), whether or not `C` preserves them. -/
theorem bondProj_commute_bondTranslationRep {H : Type*} [AddCommGroup H]
    (φ : H →+ Site (L * m)) {g : Multiplicative H} (hg : φ g.toAdd = scaleSite L a) :
    Commute (d.bondProj hG) (bondTranslationRep φ hG g) :=
  compressForm1L2_comp_bondTranslationRep φ φ g fun B ↦ by
    have h := IsInvariant.proj_formPullback hS hL ha B
    simp only [LatticeSymm.formPullback_scale_translation_apply] at h
    rw [hg]
    exact h

/-- **The form `B ↦ Re β(C B, C B)` on all the bonds is invariant under the translations which fix
the data and `β`** (Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`,
`def:grid-maps`(iii)): for `φ g = L a`, it takes the same value at `B` and at `B(μ, L a + ·)` (the
pull-back along the translation, `valForm1L2_bondTranslationRep`; `C` commutes with it,
`IsInvariant.proj_formPullback`). -/
theorem bondQuadForm_bondTranslationRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site (L * m)) {g : Multiplicative H}
    (hg : φ g.toAdd = scaleSite L a) (f : LieSpace.L2 hG (Fin 4 × Site (L * m))) :
    bondQuadForm hG β d.proj (bondTranslationRep φ hG g f).ofLp =
      bondQuadForm hG β d.proj f.ofLp := by
  rw [bondQuadForm_apply, bondQuadForm_apply, WithLp.toLp_ofLp, WithLp.toLp_ofLp,
    valForm1L2_bondTranslationRep φ hg d.config,
    show LatticeSymm.translation (scaleSite L a) = (LatticeSymm.translation a).scale L from rfl,
    IsInvariant.proj_formPullback hS hL ha, hβa]

/-- **`Γ_β` on all the bonds commutes with the translations which fix the data and `β`**
(Supplement `S-sec:symbols`, "Cosets"; Core `lem:permuted-grid-maps`): for data invariant under the
translation by `a` of the block lattice and a form `β` invariant under the pull-back along it,
`Γ_β` commutes with the translation by `L a` of the `ℓ²` functions on the bonds.  Its form is
invariant (`bondQuadForm_bondTranslationRep`) and the translations preserve the pairing, so the
operator of the form commutes with them (`formOperator_map`).  Neither a real setting nor the
symmetry of `β` is needed. -/
theorem bondGammaOf_commute_bondTranslationRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site (L * m)) {g : Multiplicative H}
    (hg : φ g.toAdd = scaleSite L a) :
    Commute (d.bondGammaOf hG β) (bondTranslationRep φ hG g) := by
  let e : (Fin 4 × Site (L * m) → LieSpace hG) ≃ₗ[ℝ] _ :=
    (WithLp.linearEquiv 2 ℝ _).symm ≪≫ₗ
      ((isUnitary_bondTranslationRep (φ := φ)).linearIsometryEquiv g).toLinearEquiv ≪≫ₗ
      WithLp.linearEquiv 2 ℝ _
  refine LinearMap.ext fun v ↦ congrArg (WithLp.toLp 2) (formOperator_map e (fun B B' ↦ ?_)
    (fun B ↦ bondQuadForm_bondTranslationRep hS hL ha hβa φ hg (WithLp.toLp 2 B)) v.ofLp)
  rw [fluctPairing_apply_eq_inner, fluctPairing_apply_eq_inner]
  exact isUnitary_bondTranslationRep.inner_map_map g _ _

/-- **`Γ` on all the bonds commutes with the translations which fix the data**
(`bondGammaOf_commute_bondTranslationRep` at the form of the data, invariant by
`IsInvariant.unitForm_formPullback`). -/
theorem bondGamma_commute_bondTranslationRep {H : Type*} [AddCommGroup H]
    (φ : H →+ Site (L * m)) {g : Multiplicative H} (hg : φ g.toAdd = scaleSite L a) :
    Commute (d.bondGamma hG) (bondTranslationRep φ hG g) :=
  bondGammaOf_commute_bondTranslationRep hS hL ha ha.unitForm_formPullback φ hg

/-! ### On the star bonds -/

/-- **`Γ_β` commutes with the translations under which the data and `β` are invariant**
(Supplement `S-sec:symbols`, "Cosets"; cf. Core `lem:permuted-grid-maps`): for a form `β` of the
unit lattice invariant under the pull-back `k^*_V` of the translation,
`k = (translation a).scale L`, `Γ_β` commutes with the translation by `L a` of the functions on
the star bonds.  `Γ_β` is the compression to the star bonds of `Γ_β` on all the bonds
(`starGammaOf_eq_piCompress_bondGammaOf`), which commutes with the translation
(`bondGammaOf_commute_bondTranslationRep`), and the star bonds are invariant under it
(`Commute.piCompress_translation`).  Neither a real setting, nor a gauge field as the average, nor
the symmetry of `β` is needed. -/
theorem starGammaOf_commute_starRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a) :
    Commute (d.starGammaOf hG β) (d.sets.starRep hS φ (LieSpace hG) g) := by
  let := d.sets.starAddAction hS φ
  let := bondAddAction ((scaleSiteHom L).comp φ)
  have hb : Commute ((WithLp.linearEquiv 2 ℝ _).conj (d.bondGammaOf hG β))
      (Representation.translation ℝ (LieSpace hG) H (Fin 4 × Site (L * m)) g) :=
    (bondGammaOf_commute_bondTranslationRep hS hL ha hβa ((scaleSiteHom L).comp φ)
      (by rw [AddMonoidHom.comp_apply, hg, scaleSiteHom_apply])).map
      (WithLp.linearEquiv 2 ℝ _).conjRingEquiv
  rw [starGammaOf_eq_piCompress_bondGammaOf]
  exact (hb.piCompress_translation Subtype.val_injective fun _ b ↦
    Prod.ext rfl (add_comm _ _)).map (WithLp.linearEquiv 2 ℝ _).symm.conjRingEquiv

/-- **The form `Γ_β` is invariant under the translations under which the data and `β` are
invariant**: `⟪Γ_β B̃(· + L a), B̃'(· + L a)⟫ = ⟪Γ_β B̃, B̃'⟫` (`starGammaOf_commute_starRep`; the
translations are orthogonal).  `inner_starGamma_starRep` is the case of the form of the data. -/
theorem inner_starGammaOf_starRep {β : LinearMap.BilinForm ℂ (Form1 N (L * m))}
    (hβa : ∀ X X' : Form1 N (L * m),
      β (((LatticeSymm.translation a).scale L).formPullback d.config X)
        (((LatticeSymm.translation a).scale L).formPullback d.config X') = β X X')
    {H : Type*} [AddCommGroup H] (φ : H →+ Site m) {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f f' : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    inner ℝ (d.starGammaOf hG β (d.sets.starRep hS φ _ g f)) (d.sets.starRep hS φ _ g f') =
      inner ℝ (d.starGammaOf hG β f) f' := by
  rw [show d.starGammaOf hG β (d.sets.starRep hS φ _ g f) =
      d.sets.starRep hS φ _ g (d.starGammaOf hG β f) from
    LinearMap.congr_fun (starGammaOf_commute_starRep hS hL ha hβa φ hg).eq f,
    d.sets.isUnitary_starRep hS φ]

/-- **The form `Γ` is invariant under the translations under which the data are invariant**:
`⟪Γ B̃(· + L a), B̃'(· + L a)⟫ = ⟪Γ B̃, B̃'⟫` (`inner_starGammaOf_starRep` at the form of the data,
invariant by `IsInvariant.unitForm_formPullback`). -/
theorem inner_starGamma_starRep {H : Type*} [AddCommGroup H] (φ : H →+ Site m)
    {g : Multiplicative H} (hg : φ g.toAdd = a)
    (f f' : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) :
    inner ℝ (d.starGamma hG (d.sets.starRep hS φ _ g f)) (d.sets.starRep hS φ _ g f') =
      inner ℝ (d.starGamma hG f) f' :=
  inner_starGammaOf_starRep hS hL ha ha.unitForm_formPullback φ hg f f'

end UnitFormData

end WilsonLoop

end CoreLean
