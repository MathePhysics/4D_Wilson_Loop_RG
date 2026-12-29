module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.LinkRestriction

/-!
# The members of the chain as gauged moves — `cor:chain-gauged`

The Core writes the identities of the chain (`prop:chain-identities`) without a gauge
transformation to be found: `U_1 = 𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ})` on `𝒴` and
`U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` (`eq:members-gauged`).  The right sides are the minimisers in the axial
gauge of `def:chain-pair`(ii) (`DomainSeq.complexAxialMinimiser`) at the data of the members, so
that they have a meaning at complex data as well.

`thm:minimiser` is taken at the numbers `K'` from which the numbers of the members come
(`MinimiserConstants.IsMinimalOrbit`, `ChainHyp.isOfMinimiser`): it holds then on every support in
the proof (`Core/ChainMinimiserSetting`).

This file proves both identities, each at every continuation of the base, a base of the background
field by `thm:background-field` on the supports.  The background fields have the Dirichlet domains
of the identities (i) and (ii) of the chain, `𝒴 ∩ W` and `W ∪ 𝒵`.  There the two sides are minimal
configurations for the same data in the axial gauge, hence equal
(`DomainSeq.complexAxialMinimiser_toLayer`); for the first identity this uses that the domains of
the outer part lie in those of the cut sequence and of the new one, in whose axial gauges `U_{1,2}`
and `U_{n,Λ}` are.  The other bonds have no end in the first domain, and there both sides are the
moved configuration.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.chainBoxMember_eq_complexAxialMinimiser`:
  `U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` on the bonds of `W⁺ ∪ 𝒵`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.chainCutField_eq_complexAxialMinimiser`,
  `ChainHyp.chainOuterMember_eq_complexAxialMinimiser`: `U_1 = 𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ})` on the bonds
  of `𝒴`, at every continuation of `U_{n,Λ}` and at that by its data.

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.chainBoxMember_eq_gauge_moveGauge`,
  `ChainHyp.chainOuterMember_eq_gauge_moveGauge`: the last sentence of `cor:chain-gauged`, `w_2` and
  `w_1` are the transformations `g` of `eq:gauged-move`.  They have values in `G`, as
  `prop:chain-identities` asks, and are trivial off the first domain, which it does not say.

## References

* Core, `cor:chain-gauged`, `eq:members-gauged`, `prop:chain-identities`(i), (ii),
  the remark after `def:chain-members`, `def:chain-pair`(ii), `lem:support`, `thm:support`, the
  hypotheses (H1)–(H3) of the chain.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)}

/-- **The member `U_{n,Λ}` is a gauged move of the new background** (Core, `cor:chain-gauged`,
the second identity of `eq:members-gauged`): under (H1)–(H3) and `thm:background-field` on the
supports, for the transport rule `m`, at every continuation `U` of `U_n` off `W⁺ ∪ 𝒵`,
`U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U)` on the bonds of `W⁺ ∪ 𝒵`, with `𝓗_n(𝔟_Λ)` the background field with the
Dirichlet domain `W ∪ 𝒵` at the rows of `𝖵^Λ` and `𝖵^n`. -/
theorem ChainHyp.chainBoxMember_eq_complexAxialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.chainNewSupport ρ.treated)) :
    (hρ.chainBoxMember 𝔟 hL V VΛ ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      (hρ.chainNewSeq hL).complexAxialMinimiser 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) b.1 b.2 := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq_union hK hρ hL).toMinimiserUniquenessHyp
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  by_cases hbW : b ∈ bondsIn (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
  · -- on the Dirichlet domain both are the minimiser in the axial gauge
    have hWW : ℓ.support ∪ ℓ.treatedRegion ρ.treated ⊆ ℓ.chainNewSupport ρ.treated :=
      Finset.union_subset_union_left ℓ.support_subset_supportPlus
    have hV₀ := H.isRegularData_new.mono H.ε₁_le_a₁v
    have hV := H.isRegularData_box.mono H.ε₁_le_a₁v
    have hq := H.norm_toLayer_chainBoxData_newData_sub_one_le
    have hres := fun {V U} ↦ HUn.restrict_eq_axialMinimiser_of_subset (𝔱 := 𝔟.𝔱) (V := V) (U := U)
      HU (hρ.hasCollar_chainNewSupport hL) H.hasCollar_chainNewUnion hWW
    have hΛ := hres hV (U := (hρ.chainBoxMember 𝔟 hL V VΛ).extend 1) (by
      rw [SupportField.restrict_extend, ← HUn.measurableAxialMinimiser_eq]
      rfl)
    have hU₀ := hres hV₀ (U := U) (by
      rw [hU, ← HUn.measurableAxialMinimiser_eq]
      rfl)
    rw [h𝔱] at hΛ hU₀
    rw [DomainSeq.complexAxialMinimiser_toLayer HU H.hasCollar_chainNewUnion
      (H.isSupportBackgroundBase_chainNew hS HU HUn hU) (hV₀.mono_set hWW) hU₀ (hV.mono_set hWW)
      (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg hq
        H.norm_dataRows_chainBoxData_newData_le)
      (fun c ↦ (hq c).trans_lt 𝔟.hr.lt_one) hbW, ← hΛ]
    exact congrArg Subtype.val (SupportField.extend_of_mem 1 _ hb).symm
  · -- off it no end lies in the first domain, where the gauge transformations are trivial
    obtain ⟨w, -, hw, h⟩ := H.exists_chainBoxMember_eq_of_hasSupportBackgroundField hS HU HUn hU
    obtain ⟨μ, y⟩ := b
    obtain ⟨hy, hye⟩ := H.hasCollar_chainNewUnion.notMem_Ω_one_of_notMem_bondsIn hbW
    have h' := SupportField.eqOnBondsIn_of_toSupported_eq h 1 (μ, y) hb
    rw [GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb, Config.cast_apply_eq,
      Config.gauge, hw _ (by rwa [Site.cast_symm_cast]), ← Site.cast_add_unit,
      hw _ (by rwa [Site.cast_symm_cast]), one_mul, inv_one, mul_one] at h'
    rw [h', DomainSeq.complexAxialMinimiser_toLayer_apply_of_notMem_Ω_one hy hye]

/-- **`U_{1,2}` is a gauged move of `U_{n,Λ}` on the bonds of `𝒴`** (Core, `cor:chain-gauged`, the
first identity of `eq:members-gauged`): under (H1)–(H3) and `thm:background-field` on the supports,
for the transport rule `m`, at every continuation `U` of `U_{n,Λ}` off `W⁺ ∪ 𝒵`,
`U_{1,2} = 𝒢(𝓗_𝒴(𝔟_1); U)`, with `𝓗_𝒴(𝔟_1)` the background field of the outer part of the cut
sequence with the Dirichlet domain `𝒴 ∩ W` (the remark after `def:chain-members`) at the rows of
`𝖵^c` and `𝖵^Λ_𝒴`.  The identity holds on every bond of `𝒴 ∩ W`, and on every other bond of `𝒴`
on which `U` is `U_{n,Λ}`, continued by its data (`AreSmallOld.chainBoxField`); on the bonds of
`W⁺ ∪ 𝒵` every continuation is.

`HasSupportBackgroundField` is `thm:background-field` on the supports with the numbers `Kd`; that
there are numbers for which it holds is the statement of that theorem.

On the bonds of `𝒴 ∩ W` both sides are minimal for `𝖵^c` in the axial gauge of the outer part, the
domains of which lie in those of the cut and of the new sequence
(`DomainSeq.complexAxialMinimiser_toLayer`).  The other bonds of `𝒴` have no end in the first domain
and are not bonds of the Dirichlet domain, so that the right side is `U` there, and `U_{1,2}` is
`U_{n,Λ}` (`ChainHyp.chainCutMember_extend_eq_chainBoxMember_extend`). -/
theorem ChainHyp.chainCutField_eq_complexAxialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.chainOuterRegion P ρ.treated))
    (hUb : b ∉ bondsIn (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) →
      U b.1 b.2 = hρ.chainBoxField 𝔟 hL V VΛ b.1 b.2) :
    (hρ.chainCutField 𝔟 hL V W₀ b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      outerSeq[hρ, hL, 𝔟].complexAxialMinimiser 𝔟.hG
        (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (hρ.chainOuterAverages 𝔟 hL V VΛ) U
        (Kd.Cd * ε₁) Kd.B₆ ((ℓ.chainCutData P ρ.treated V W₀).toLayer
          outerSeq[hρ, hL, 𝔟]) b.1 b.2 := by
  have HUc := H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have HU := (H.isOfMinimiser.minimiserHyp_chainOuterSeq hK hρ hL).toMinimiserUniquenessHyp
  have hbase := H.isSupportBackgroundBase_chainOuter hS HU HUn hU
  have hq := H.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le
  have hB := DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg hq
    H.norm_dataRows_chainCutData_chainOuterAverages_le
  by_cases hbW : b ∈ bondsIn (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support)
  · -- on the Dirichlet domain both are the minimiser in the axial gauge
    have hV₀ := (H.isRegularData_chainOuterAverages.mono_set
      (Finset.inter_subset_inter subset_rfl ℓ.support_subset_supportPlus)).mono H.ε₁_le_a₁v
    have hV := H.isRegularData_chainCutData_chainOuter.mono H.ε₁_le_a₁v
    have hc := HUc.restrict_eq_axialMinimiser_of_restrict_eq (𝔱 := 𝔟.𝔱) HU
      (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (H.isRegularData_cut.mono H.ε₁_le_a₁v) (U := hρ.chainCutField 𝔟 hL V W₀)
      (by rw [AreSmallOld.restrict_chainCutField, ← HUc.measurableAxialMinimiser_eq]; rfl)
      hV (H.isMinimal_restrict_chainCutMember HUc HU)
    have hU₀ := HUn.restrict_eq_axialMinimiser_of_restrict_eq (𝔱 := 𝔟.𝔱) HU
      (hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le)
      (H.isRegularData_box.mono H.ε₁_le_a₁v)
      (by rw [hU, ← HUn.measurableAxialMinimiser_eq]; rfl)
      hV₀ (H.isMinimal_restrict_chainOuter HU HUn hU)
    rw [h𝔱] at hc hU₀
    rw [DomainSeq.complexAxialMinimiser_toLayer HU H.hasCollar_chainOuterInter hbase hV₀ hU₀ hV hB
      (fun c ↦ (hq c).trans_lt 𝔟.hr.lt_one) hbW, ← hc]
    rfl
  · -- off it the gauge transformation and the background field are trivial
    obtain ⟨μ, y⟩ := b
    obtain ⟨hy, hye⟩ := H.hasCollar_chainOuterInter.notMem_Ω_one_of_notMem_bondsIn hbW
    rw [DomainSeq.complexAxialMinimiser_toLayer_apply_of_notMem_Ω_one hy hye,
      hbase.supportMovedConfig_apply_of_notMem hB ?_, Config.cast_apply_eq,
      Site.cast_symm_cast, GField.toConfig_apply, hUb hbW]
    · exact congrArg Subtype.val
        (H.chainCutMember_extend_eq_chainBoxMember_extend HUc HUn hb hbW)
    · rwa [SequenceOperators.cast_mem_bondsOf_image_cast, mem_bondsOf_coe_iff]

/-- **The member `U_1` is a gauged move of `U_{n,Λ}`** (Core, `cor:chain-gauged`, the first identity
of `eq:members-gauged`): `U_1 = 𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ})` on the bonds of `𝒴`, with `U_{n,Λ}` continued
off `W⁺ ∪ 𝒵` by its data (`AreSmallOld.chainBoxField`).  It is
`ChainHyp.chainCutField_eq_complexAxialMinimiser` at this continuation. -/
theorem ChainHyp.chainOuterMember_eq_complexAxialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.chainOuterRegion P ρ.treated)) :
    (hρ.chainOuterMember 𝔟 hL V W₀ ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      outerSeq[hρ, hL, 𝔟].complexAxialMinimiser 𝔟.hG
        (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (hρ.chainOuterAverages 𝔟 hL V VΛ)
        (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainCutData P ρ.treated V W₀).toLayer
          outerSeq[hρ, hL, 𝔟]) b.1 b.2 :=
  H.chainCutField_eq_complexAxialMinimiser hK hS h𝔱 AreSmallOld.restrict_chainBoxField hb
    fun _ ↦ rfl

/-! ### The gauge transformations of the chain -/

/-- **The transformation `w_2` of the chain is that of the gauged move** (Core, the last sentence of
`cor:chain-gauged`): `U_{n,Λ} = (e^{ia₀𝓗_n(𝔟_Λ)}U)^g` on the bonds of `W⁺ ∪ 𝒵`, the identity (ii) of
`prop:chain-identities` with `w_2 = g` the transformation of `eq:gauged-move`
(`DomainSeq.moveGauge`), at every continuation `U` of `U_n` off `W⁺ ∪ 𝒵`.  The transformation has
values in `G`.  It is trivial off the first domain of the new sequence, where the chains of the
gauged move are empty; the Core does not state this. -/
theorem ChainHyp.chainBoxMember_eq_gauge_moveGauge
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {A : Form1 N C.size}
    (hA : A = (hρ.chainNewSeq hL).complexAxialForm 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
      (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
      ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL))) :
    (∀ x, (hρ.chainNewSeq hL).moveGauge A U.toConfig x ∈ G.carrier) ∧
      (∀ x ∉ (hρ.chainNewSeq hL).Ω 1, (hρ.chainNewSeq hL).moveGauge A U.toConfig x = 1) ∧
      ∀ b (hb : b ∈ bondsIn (ℓ.chainNewSupport ρ.treated)),
        (hρ.chainBoxMember 𝔟 hL V VΛ ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          (AverageHolo.moveC U.toConfig (((C.spacing 0 : ℝ) : ℂ) • A)).gauge
            ((hρ.chainNewSeq hL).moveGauge A U.toConfig) b.1 b.2 := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq_union hK hρ hL).toMinimiserUniquenessHyp
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  refine ⟨fun x ↦ ?_, fun x ↦ DomainSeq.moveGauge_eq_one_of_notMem_Ω_one, fun b hb ↦ ?_⟩
  · rw [hA]
    exact (H.isSupportBackgroundBase_chainNew hS HU HUn hU).moveGauge_complexAxialForm_mem
      (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg
        H.norm_toLayer_chainBoxData_newData_sub_one_le H.norm_dataRows_chainBoxData_newData_le) x
  · rw [H.chainBoxMember_eq_complexAxialMinimiser hK hS h𝔱 hU hb, hA,
      DomainSeq.complexAxialMinimiser, DomainSeq.gaugedMove_eq_gauge]

/-- **The transformation `w_1` of the chain is that of the gauged move** (Core, the last sentence of
`cor:chain-gauged`): `U_1 = (e^{ia₀𝓗_𝒴(𝔟_1)}U_{n,Λ})^g` on the bonds of `𝒴`, the identity (i) of
`prop:chain-identities` with `w_1 = g` the transformation of `eq:gauged-move`
(`DomainSeq.moveGauge`), with `U_{n,Λ}` continued off `W⁺ ∪ 𝒵` by its data.  The transformation,
which the Core has on the sites of `𝒴`, is given on all sites and has values in `G`.  It is trivial
off the first domain of the outer part, where the chains of the gauged move are empty; the Core does
not state this. -/
theorem ChainHyp.chainOuterMember_eq_gauge_moveGauge
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) {A : Form1 N C.size}
    (hA : A = outerSeq[hρ, hL, 𝔟].complexAxialForm 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (hρ.chainOuterAverages 𝔟 hL V VΛ)
      (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆
      ((ℓ.chainCutData P ρ.treated V W₀).toLayer
        outerSeq[hρ, hL, 𝔟])) :
    (∀ x, outerSeq[hρ, hL, 𝔟].moveGauge A (hρ.chainBoxField 𝔟 hL V VΛ).toConfig x ∈ G.carrier) ∧
      (∀ x ∉ outerSeq[hρ, hL, 𝔟].Ω 1,
        outerSeq[hρ, hL, 𝔟].moveGauge A (hρ.chainBoxField 𝔟 hL V VΛ).toConfig x = 1) ∧
      ∀ b (hb : b ∈ bondsIn (ℓ.chainOuterRegion P ρ.treated)),
        (hρ.chainOuterMember 𝔟 hL V W₀ ⟨b, hb⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
          (AverageHolo.moveC (hρ.chainBoxField 𝔟 hL V VΛ).toConfig
            (((C.spacing 0 : ℝ) : ℂ) • A)).gauge
            (outerSeq[hρ, hL, 𝔟].moveGauge A
              (hρ.chainBoxField 𝔟 hL V VΛ).toConfig) b.1 b.2 := by
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have HU := (H.isOfMinimiser.minimiserHyp_chainOuterSeq hK hρ hL).toMinimiserUniquenessHyp
  refine ⟨fun x ↦ ?_, fun x ↦ DomainSeq.moveGauge_eq_one_of_notMem_Ω_one, fun b hb ↦ ?_⟩
  · rw [hA]
    exact (H.isSupportBackgroundBase_chainOuter hS HU HUn
      AreSmallOld.restrict_chainBoxField).moveGauge_complexAxialForm_mem
      (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg
        H.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le
        H.norm_dataRows_chainCutData_chainOuterAverages_le) x
  · rw [H.chainOuterMember_eq_complexAxialMinimiser hK hS h𝔱 hb, hA,
      DomainSeq.complexAxialMinimiser, DomainSeq.gaugedMove_eq_gauge]

end RChoice
end Label
end CoreLean.WilsonLoop
