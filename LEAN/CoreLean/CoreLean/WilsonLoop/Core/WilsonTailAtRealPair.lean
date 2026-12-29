module

public import CoreLean.WilsonLoop.Core.BodyDataRegular
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.LabelConfigRealPair
public import CoreLean.WilsonLoop.Core.WilsonPartMoves
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers
public import CoreLean.WilsonLoop.Core.WilsonTailAtPair

/-!
# The hypotheses of the Wilson tail at a real pair — `lem:component-hypotheses`(ii)

The proof of `lem:component-hypotheses`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
applies `lem:wilson-tail` at a pair `P₀` with values in `G`.  This file proves its hypotheses
(`Label.AreSmallOld.HasWilsonTailAt`) there, with `b = 0` and `t = 2L²B₃a_⋆`, for a pair over a
gauge field `U` with small plaquettes and small forms, and for the centres of the Wilson part at a
gauge field `U₀` which is `U` on the domain of the pair.  The centres are not those of the gauge
field `F` of the pair itself.

* `U_{n,X}(M^n(F))` and `c₃^full` are minimisers about regular centres at data with values in `G`,
  so they are the axial minimisers for these data
  (`DomainSeq.IsRegularCentre.exists_centredMinimiser_eq`).  The averages of `F` are regular by the
  bounds (E1) of the pair.
* The box and the label are real by `HasSupportMovedMinimiser.exists_isRealLabelStagesAt`.
* For `c₁` two facts are hypotheses.  It is defined at the pair (`IsBodyConfigDefined`), and its
  data are regular data with values in `G` (`IsBodyDataRegular`).  The second one follows if outside
  the component these data are near regular data (`IsBodyDataNear`), in the Core the averages of the
  second configuration of the chain (`Core/BodyDataRegular.lean`).  The first fact is a part of
  `prop:membership-operation` in the Core, and the second follows from `prop:second-configuration`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsCentreAt.isRegularCentre`: the centre at regular data is
  regular.
* `CoreLean.WilsonLoop.DomainSeq.IsCentreAt.exists_centredMinimiser_eq`: the minimiser about the
  centre at regular data, at other regular data with values in `G`.
* `CoreLean.WilsonLoop.DomainSeq.centredMinimiser_apply_of_notMem_bondsIn`: off its support the
  minimiser about a centre is the field of the centre.
* `CoreLean.WilsonLoop.Label.WilsonTailDataAgree.apply_eq_of_mem_fieldsWithData`: on the layer zero
  in `X ∩ W⁺` the third link and the configuration of the label agree.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isRealLabelStagesAt_of_isLayerPairRep`,
  `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isRealLabelAt_of_isLayerPairRep`: the box and
  the label are real at such a pair.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasWilsonTailAt_of_isBodyDataRegular`: the
  hypotheses of `lem:wilson-tail` at a real pair, for regular data of `c₁`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasWilsonTailAt`: the same, where the data of
  `c₁` are near regular data outside the component.

## References

* Core, `lem:component-hypotheses`(i), (ii), `lem:wilson-tail`, `def:chain-pair`(i), (ii), (v),
  `def:evaluation-pairs`, `prop:membership-operation`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The centre at regular data is regular** (Core, `def:chain-pair`(ii),
`lem:support-moved-minimiser`): the centre at data `V₀` regular on a support `W` with the constant
`ε`, `C'_dε ≤ a^v_1`. -/
theorem DomainSeq.IsCentreAt.isRegularCentre {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k}
    {W : D.Support K.eM₁ heM₁ K.R₂} {ε : ℝ} {V₀ : Data G S} {Z : MinimiserCentre G S}
    (hZ : D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hD : D.FitsBlock L K.eM₁ K.R₂) (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R) (hε : 0 ≤ ε)
    (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hV₀ : IsRegularData hr D W.sites V₀ ε) :
    D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z :=
  hS.isRegularCentre hK hD hM hR W hε hCd' (hZ.data_eq.symm ▸ hV₀)
    (hZ.data_eq.symm ▸ hZ.restrict_field) hZ.radius_eq hZ.bound_eq

/-- **The minimiser about the centre at regular data is, at other regular data with values in `G`,
the axial minimiser** (Core, the remark after `def:chain-pair`, `lem:support-moved-minimiser`): let
`D` fit the numbers of `thm:minimiser` and let `W` be a support of it.  Let `Z` be the centre at
data `V₀` regular on `W` with the constant `ε`, `C'_dε ≤ a^v_1`, and let `V` have on the bonds of
the layers in `W` the values of data `V'` with values in `G`, regular on `W`.  If the minimiser
about `Z` is defined at `V`, it is a gauge field, and on `W` the axial minimiser for `V'`. -/
theorem DomainSeq.IsCentreAt.exists_centredMinimiser_eq {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : D.FitsBlock L K.eM₁ K.R₂)
    (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v)
    {V₀ : Data G S} {Z : MinimiserCentre G S} (hV₀ : IsRegularData hr D W.sites V₀ ε)
    (hZ : D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z) {V : ComplexData N S} {V' : Data G S}
    (hVV' : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W.sites →
      V i b.1 b.2 = V' i b.1 b.2) (hV' : IsRegularData hr D W.sites V' K.a₁v)
    (hdef : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V) :
    ∃ c : GField G S.size, D.centredMinimiser hG W.sites Z V = c.toConfig ∧
      restrict W.sites c =
        axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' := by
  have H := hK.minimiserHyp hD W
  exact (hZ.isRegularCentre hS hK hD hM hR hε hCd' hV₀).exists_centredMinimiser_eq
    H.toMinimiserUniquenessHyp H.hasCollar hVV' hV' hdef

omit [CompactSpace G.carrier] in
/-- **Off the support the minimiser about a centre is the field of the centre** (Core, the
convention after `def:successive-sequences`): where the minimiser about `Z` is defined, it is
`Z.field` at the bonds which do not lie in `W`, if `W` has a collar in `D`. -/
theorem DomainSeq.centredMinimiser_apply_of_notMem_bondsIn {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)}
    {a₀v : ℝ} {Z : MinimiserCentre G S} {V : ComplexData N S}
    (hdef : D.IsCentredMinimiserDefined hG W a₀v Z V) (hW : D.HasCollar W) {μ : Fin 4}
    {x : Site S.size} (hx : (μ, x) ∉ bondsIn W) :
    D.centredMinimiser hG W Z V μ x = Z.field.toConfig μ x :=
  hdef.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn hW hdef.layerRows_mem
    hx

omit [NeZero N] in
/-- **At the bonds of the layer zero in `X ∩ W⁺` the third link and the configuration of the label
agree** (Core, the convention after `def:successive-sequences`, the proof of
`lem:component-hypotheses`(ii)): fields with the data `V₁` of the body on `𝖻_X ∩ W⁺` and `V₀` of
the label on `X ∩ W⁺`, data which agree (`Label.WilsonTailDataAgree`), are at the bonds of `X ∩ W⁺`
with no end in `Ω₁` the one prescribed datum.  This is `Label.WilsonTailDataAgree.layerZero_eq` for
fields given by their values on the supports. -/
theorem Label.WilsonTailDataAgree.apply_eq_of_mem_fieldsWithData {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {𝔟 : BoundaryParams C G} {F : GField G C.size} {V₁ V₀ : Data G C.toScales}
    {V : GField G (C.cellNum n)} (hA : ℓ.WilsonTailDataAgree P X 𝔟 F V₁ V₀ V)
    (hX : ℓ.IsSmallOld P X) {c₁ c₀ : GField G C.size}
    (hc₁ : restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) c₁ ∈ fieldsWithData 𝔟.hr
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)) (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) V₁)
    (hc₀ : restrict (ℓ.componentSupport X) c₀ ∈ fieldsWithData 𝔟.hr
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)) (ℓ.componentSupport X) V₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (ℓ.componentSupport X)) (h₀ : b.2 ∉ ℓ.Ω 1)
    (h₁ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) : c₁ b.1 b.2 = c₀ b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨hx, hx'⟩ := mem_bondsIn.1 (bondsIn_mono (ℓ.componentSupport_subset X) hb)
  have hb₁ : (μ, x) ∈ bondsIn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) := bondsIn_mono
    (subset_inter ((ℓ.componentSupport_subset X).trans unionSites_subset_bodyDomain)
      (ℓ.componentSupport_subset_supportPlus X)) hb
  have hn : 0 < n := Nat.zero_lt_of_lt hX.oldOrder_lt
  -- the bond is one of the layer zero of the label in `X^{∼-1}`
  have hin {y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X) (hyΩ : y ∉ ℓ.Ω 1) :
      y ∈ ℓ.componentInterior X :=
    hX.unionSites_sdiff_Ω_subset_componentInterior hn (mem_sdiff.2 ⟨hy, hyΩ⟩)
  have hc := C.centre_cells_zero_cast x
  have hce := C.centre_cells_zero_cast_add_unit x μ
  have hl : (μ, x.cast C.cellNum_zero.symm) ∈ ℓ.toDomainSeq.layerBonds 0 (Nat.zero_le _) := by
    rw [DomainSeq.mem_layerBonds]
    exact ⟨.inl (DomainSeq.Ω_zero _ ▸ mem_univ _),
      fun h ↦ h₀ (Eq.subst (motive := (· ∈ ℓ.Ω 1)) hc h),
      fun h ↦ h₁ (Eq.subst (motive := (· ∈ ℓ.Ω 1)) hce h)⟩
  have hI : (μ, x.cast C.cellNum_zero.symm) ∈
      C.bondsWithin 0 (Nat.zero_le _) (ℓ.componentInterior X) :=
    Scales.mem_bondsWithin.2 ⟨Eq.subst (motive := (· ∈ ℓ.componentInterior X)) hc.symm (hin hx h₀),
      Eq.subst (motive := (· ∈ ℓ.componentInterior X)) hce.symm (hin hx' h₁)⟩
  have key := (hA.chain 0 (Nat.zero_le _) _ hl (Scales.bondsWithin_mono ((componentInterior_subset
    X).trans unionSites_subset_bodyDomain) hI)).trans (ite_eq_left hI)
  have hdat (V' : Data G C.toScales) :
      V'.background μ x = V' 0 μ (x.cast C.cellNum_zero.symm) :=
    GField.cast_apply_eq C.cellNum_zero _ μ x
  have hΩ₁ : (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).Ω 1 ⊆ ℓ.Ω 1 := DomainSeq.localisedSeq_Ω_subset 1
  have hΩ₀ : (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).Ω 1 ⊆ ℓ.Ω 1 :=
    DomainSeq.localisedSeq_Ω_subset 1
  calc c₁ μ x = (SupportField.restrict _ c₁).extend V₁.background μ x :=
        (extend_of_mem V₁.background (SupportField.restrict _ c₁) hb₁).symm
    _ = V₁.background μ x :=
      extend_background_apply_of_notMem_Ω_one hc₁ (fun h ↦ h₀ (hΩ₁ h)) fun h ↦ h₁ (hΩ₁ h)
    _ = V₀.background μ x := by rw [hdat, hdat, key]
    _ = (SupportField.restrict _ c₀).extend V₀.background μ x :=
      (extend_background_apply_of_notMem_Ω_one hc₀ (fun h ↦ h₀ (hΩ₀ h)) fun h ↦ h₁ (hΩ₀ h)).symm
    _ = c₀ μ x := extend_of_mem V₀.background (SupportField.restrict _ c₀) hb

section Main

open Label

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The box, the label with all its stages and the averages at a real pair** (Core, the proof of
`lem:component-hypotheses`(ii)): there are `K_⋄, C_τ ≥ 1` and `c₀, δ > 0`, and for every
`a_⋆ ≤ c₀/2` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label
and the fields, with the following property.  Let the numbers be small (`IsWilsonMoveSmall`,
`labelDataSize`), let the centres of the box and of the label be formed at a gauge field `U₀`
whose restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and at the fields `f` of the term, which satisfy the
hypotheses of `lem:label-data-real`.  Let `𝐔 = e^{ia₀A'}U` be a pair with the explicit conditions of
`def:evaluation-pairs` for the new sequence, whose configuration is a gauge field `F`.  Then on the
bonds of the layers of the new sequence in `𝖻_X`, and on the bonds of `T^{(n)}` in `X`, the averages
of the configuration are those of `F`, and the box and the label in `X` are real at `F`, with
all the stages (`IsRealLabelStagesAt`), with the constants `2a_⋆` and `C₂₄M⁷ε`. -/
theorem HasSupportMovedMinimiser.exists_isRealLabelStagesAt_of_isLayerPairRep
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc Cτ c₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      Label.labelDataSize C P n δ ε ≤ c →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε
        (Data.averages 𝔫.cubeTest.hr U₀ n) →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U₀ n) (f X).old (f X).box
        (𝒵.label X).coord →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {E : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {F : GField G C.size}, q.toConfig = F.toConfig →
      (∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
          C.complexAverages F.toConfig i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F i b.1 b.2) ∧
      (∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        C.complexAverages F.toConfig n b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2) ∧
      ∃ (V' : GField G (C.cellNum n)) (W : Data G C.toScales),
        (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            V' b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2) ∧
        h𝒳.IsRealLabelStagesAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f F.toConfig (2 * a)
          (C₂₄ * (C.M : ℝ) ^ 7 * ε) V' W := by
  obtain ⟨Kc, c₂, δ, hKc, hc₂, hδ, Hlabel⟩ :=
    hS.exists_isRealLabelStagesAt hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨cA, Cτ, hcA, -, HA⟩ :=
    Label.AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨cB, hcB, HB⟩ := DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω (N := N) hr L
  refine ⟨Kc, max 1 Cτ, c₂, δ, hKc, le_max_left _ _, hc₂, hδ, fun a ha hac ↦ ?_⟩
  obtain ⟨e₂, x₂, he₂, he₂', he₂'', hx₂, Hlabel⟩ := Hlabel a ha hac
  refine ⟨e₂, min x₂ (min cA cB), he₂, he₂', he₂'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm hsize Y hY U₀ U hU R f 𝒵 h𝒵 hF βd Br bd q A' E
    hq hbα hbτ F hqF
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain rfl := hPa
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  -- the numbers
  have hrc := hsm.rc_pos
  have hε : 0 < ε := hrc.trans_le hsm.rc_le
  have hα := hsm.plaq_nonneg
  have hτ := hsm.form_nonneg
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hεc := (le_mul_of_one_le_left hε.le (one_le_mul_of_one_le_of_one_le hC₂₄ hM)).trans
    hsm.box_le
  have hboxle := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  simp only [le_min_iff] at hεc hboxle hlab hsize
  obtain ⟨-, hεA, hεB⟩ := hεc
  have hαε := hsm.plaq_le
  have hαL₀ : 0 ≤ (C.L : ℝ) ^ 2 * α := by positivity
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα hL₁
  have hττ : τ ≤ rc := (le_mul_of_one_le_left hτ (le_max_left _ _)).trans hsm.form_le
  have hrcε := hsm.rc_le
  -- the averages of the gauge fields of the base and of the pair
  obtain ⟨-, -, htop, -, -⟩ := HA rfl h𝔟 hK h𝒳 hL hX hY hU hq hα (by linarith) hτ (by linarith)
    hbα hbτ
  have hempty : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := h𝒳.chainNewSeq_Ω_succ
  have hplaq (i) (hi : i ≤ n) := hq.plaqDev_pair_le_of_mem_Ω (D := h𝒳.chainNewSeq hL) hqF hα hbα hi
  have HU := h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y := unionSites_subset_bodyDomain.trans hY
  have hY₁Y : ℓ.bodyDomain X 0 ⊆ Y := (bodyDomain_mono (Nat.zero_le 2)).trans hY
  have hcells := isUnion_cells_unionSites ℓ X
  have havgF (i) (hi : i ≤ C.k) (b) (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi)
      (hbY : C.bondCells hi b ⊆ Y) := HB rfl HU.two_mul_L_le (fun _ ↦ subset_rfl) hempty hα
    (by linarith) hplaq i hi b hb hbY
  have havgX (b) (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
      C.complexAverages F.toConfig n b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2 := by
    have hb' := Scales.mem_bondsWithin.1 hb
    exact havgF n ℓ.ord_le b (h𝒳.mem_layerBonds_chainNewSeq hL hX hb)
      ((C.bondCells_subset ℓ.ord_le hcells hb'.1 hb'.2).trans hXY)
  have havgY (i) (hi : i ≤ C.k) (b) (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0)) :
      C.complexAverages F.toConfig i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F i b.1 b.2 := by
    have hb' := Scales.mem_bondsWithin.1 hbY
    exact havgF i hi b hb ((C.bondCells_subset hi (isUnion_cells_bodyDomain.of_dvd
      (C.cells_side_dvd_cells hi ℓ.ord_le (DomainSeq.le_of_mem_layerBonds hempty hb))) hb'.1
        hb'.2).trans hY₁Y)
  -- the box and the label
  exact ⟨havgY, havgX, Hlabel h𝔫 h𝔱 rfl hrc hrcε hsm.pow_mul_le hsm.pow_mul_R_le hboxle.1 hsize.1
    hlab.1 h𝒵 hF (fun b hb ↦ havgX b (Scales.mem_outerBonds.1 hb).1) (by
      have h := (htop.mono (T' := C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1)
          ((mul_le_mul_of_nonneg_right (le_max_right 1 Cτ) hτ).trans hsm.form_le))
      intro b hb
      obtain ⟨B, hB, hBn, e⟩ := h b hb
      rw [hqF, havgX b (Scales.mem_outerBonds.1 hb).1] at e
      exact ⟨B, hB, hBn, e⟩)⟩

/-- **The box, the label and the averages at a real pair** (Core, the proof of
`lem:component-hypotheses`(ii)): there are `K_⋄, C_τ ≥ 1` and `c₀, δ > 0`, and for every
`a_⋆ ≤ c₀/2` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label
and the fields, with the following property.  Let the numbers be small (`IsWilsonMoveSmall`,
`labelDataSize`), let the centres of the box and of the label be formed at a gauge field `U₀`
whose restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and at the fields `f` of the term, which satisfy the
hypotheses of `lem:label-data-real`.  Let `𝐔 = e^{ia₀A'}U` be a pair with the explicit conditions of
`def:evaluation-pairs` for the new sequence, whose configuration is a gauge field `F`.  Then on the
bonds of the layers of the new sequence in `𝖻_X`, and on the bonds of `T^{(n)}` in `X`, the averages
of the configuration are those of `F`, and the box and the label in `X` are real at `F` with the
constant `2a_⋆` (`IsRealLabelAt`). -/
theorem HasSupportMovedMinimiser.exists_isRealLabelAt_of_isLayerPairRep
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc Cτ c₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      Label.labelDataSize C P n δ ε ≤ c →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsLabelCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε
        (Data.averages 𝔫.cubeTest.hr U₀ n) →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U₀ n) (f X).old (f X).box
        (𝒵.label X).coord →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {E : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {F : GField G C.size}, q.toConfig = F.toConfig →
      (∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
          C.complexAverages F.toConfig i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F i b.1 b.2) ∧
      (∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        C.complexAverages F.toConfig n b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2) ∧
      ∃ (V' : GField G (C.cellNum n)) (W : Data G C.toScales),
        (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            V' b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2) ∧
        h𝒳.IsRealLabelAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) hX 𝒵 f F.toConfig (2 * a) V' W := by
  obtain ⟨Kc, Cτ, c₀, δ, hKc, hCτ, hc₀, hδ, H⟩ :=
    hS.exists_isRealLabelStagesAt_of_isLayerPairRep hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  refine ⟨Kc, Cτ, c₀, δ, hKc, hCτ, hc₀, hδ, fun a ha hac ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁, h₂, h₃, hc, H⟩ := H a ha hac
  refine ⟨c₁₀'', c, h₁, h₂, h₃, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm hsize Y hY U₀ U hU R f 𝒵 h𝒵 hF βd Br bd q A' E
    hq hbα hbτ F hqF
  obtain ⟨hY', hX', V', W, hV', hW⟩ := H h𝔫 h𝔱 hPa hsm hsize hY hU h𝒵 hF hq hbα hbτ hqF
  exact ⟨hY', hX', V', W, hV', hW.toIsRealLabelAt⟩

/-- **The hypotheses of `lem:wilson-tail` at a real pair, for regular data of `c₁`** (Core,
`lem:component-hypotheses`(ii)): there are `K_⋄, C_τ ≥ 1` and `c₀, δ > 0`, and for every
`a_⋆ ≤ c₀/2` numbers `0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label
and the fields, with the following property.  Let the numbers be small (`IsWilsonMoveSmall`,
`labelDataSize`), let the centres of the Wilson part be formed at a gauge field `U₀` whose
restriction to `Y ⊇ 𝖻_X^{∼2}` is `U`, and at the fields `f` of the term, which satisfy the
hypotheses of `lem:label-data-real`.  Let `𝐔 = e^{ia₀A'}U` be a pair with the explicit conditions of
`def:evaluation-pairs` for the new sequence, whose configuration is a gauge field `F`.  If `c₁` is
defined at `F` and the forms, and its data have values in `G` and are regular with `2a_⋆`, then the
hypotheses of `lem:wilson-tail` hold at the pair with `b = 0` and `t = 2L²B₃a_⋆`. -/
theorem HasSupportMovedMinimiser.exists_hasWilsonTailAt_of_isBodyDataRegular
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc Cτ c₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      Label.labelDataSize C P n δ ε ≤ c → ∀ {εs : ℝ}, 0 ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U₀ n) (f X).old (f X).box
        (𝒵.label X).coord →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {E : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {F : GField G C.size}, q.toConfig = F.toConfig → ∀ {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ →
      h𝒳.IsBodyDataRegular hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ (2 * a) →
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 F f H₁ H₂ H₃ 0
        (2 * (L : ℝ) ^ 2 * K.B₃ * a) := by
  obtain ⟨Kc₁, Cm, Cτ, c₁, hKc₁, hCm, hCτ, hc₁, Hmove⟩ :=
    hS.exists_hasWilsonMoves hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨Kc₂, Cτ₂, c₂, δ, hKc₂, -, hc₂, hδ, Hlabel⟩ :=
    hS.exists_isRealLabelStagesAt_of_isLayerPairRep hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨cA, _, hcA, -, HA⟩ :=
    Label.AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨cB, hcB, HB⟩ := DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω (N := N) hr L
  have hL₀ : 0 < L := by omega
  have hreg₀ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL₀
  have ha₁v := K.a₁v_pos
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  refine ⟨max Kc₁ Kc₂, max Cτ Cτ₂, min (min c₁ c₂) K.a₁v, δ, hKc₁.trans (le_max_left _ _),
    hCτ.trans (le_max_left _ _), by positivity, hδ, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨⟨hac₁, hac₂⟩, hac₃⟩ := hac
  obtain ⟨e₁, x₁, he₁, he₁', he₁'', hx₁, Hmove⟩ := Hmove a ha hac₁
  obtain ⟨e₂, x₂, he₂, -, -, hx₂, Hlabel⟩ := Hlabel a ha hac₂
  refine ⟨min e₁ e₂, min (min x₁ x₂) (min (min cA cB) (min (regAvgSmallConst G r L)
    (min a (K.a₁v / Kd.Cd')))), by positivity, (min_le_left _ _).trans he₁',
    (min_le_left _ _).trans he₁'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm hsize εs hεs hεs' Y hY U₀ U hU R f 𝒵 h𝒵 hF
    βd Br bd q A' E hq hbα hbτ F hqF H₁ H₂ H₃ hdef hbody
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain rfl := hPa
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  -- the numbers
  have hrc := hsm.rc_pos
  have hrcε := hsm.rc_le
  have hε : 0 < ε := hrc.trans_le hrcε
  have hα := hsm.plaq_nonneg
  have hτ := hsm.form_nonneg
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  have hεc := (le_mul_of_one_le_left hε.le (one_le_mul_of_one_le_of_one_le hC₂₄ hM)).trans
    hsm.box_le
  have hsize' := hsize
  simp only [le_min_iff] at hεc hsize'
  obtain ⟨-, ⟨hεA, hεB⟩, hεr, hεa, hεd⟩ := hεc
  rw [le_div_iff₀' hCd'] at hεd
  have hαε := hsm.plaq_le
  have hαL₀ : 0 ≤ (C.L : ℝ) ^ 2 * α := by positivity
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα hL₁
  have hττ : τ ≤ rc := (le_mul_of_one_le_left hτ (hCτ.trans (le_max_left _ _))).trans hsm.form_le
  have hKc₀ : 0 ≤ Kc₁ := zero_le_one.trans hKc₁
  -- the averages of the gauge fields of the base and of the pair
  obtain ⟨hV, hreg, -, -, -⟩ := HA rfl h𝔟 hK h𝒳 hL hX hY hU hq hα (by linarith) hτ (by linarith)
    hbα hbτ
  have hempty : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := h𝒳.chainNewSeq_Ω_succ
  have hplaq (i) (hi : i ≤ n) := hq.plaqDev_pair_le_of_mem_Ω (D := h𝒳.chainNewSeq hL) hqF hα hbα hi
  have HY := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  have hWY : ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 ⊆ Y := inter_subset_left.trans hY
  have hcells := isUnion_cells_unionSites ℓ X
  have hfull : IsRegularData 𝔫.cubeTest.hr (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
      (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (Data.averages 𝔫.cubeTest.hr F)
        (2 * ((C.L : ℝ) ^ 2 * α)) :=
    (h𝒳.chainNewSeq hL).isRegularData_averages_of_mem_Ω _ HY.two_mul_L_le
      (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) hempty hWY HY.hasCollar hα (by linarith) hplaq
  -- the box and the label
  have hdelta := Label.le_of_labelDataSize_le hε.le hsize'.1.1
  obtain ⟨havgY, havgX, V', W, hout, HL⟩ := Hlabel h𝔫 h𝔱 rfl
    (hsm.of_le (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
      (labelMoveSize_mono (zero_le_one.trans hKc₂) (le_max_right _ _) hC₂₄' hsm.rc_pos.le le_rfl)
        (le_max_right _ _)) hsize'.1.2 hY hU h𝒵.label hF hq hbα hbτ hqF
  -- the configurations with free data
  have hsm₁ := hsm.of_le (min_le_left e₁ e₂) ((min_le_left _ _).trans (min_le_left x₁ x₂))
    (labelMoveSize_mono hKc₀ (le_max_left _ _) hC₂₄' hsm.rc_pos.le le_rfl) (le_max_left _ _)
  have hdefs := (Hmove h𝔫 h𝔱.usesAxialOrMeanTransports rfl hsm₁ hY hU
    h𝒵.toIsWilsonCentreAt
    (fun i hi b hb ↦ ⟨(hF.box i hi b hb).1, (hF.box i hi b hb).2.trans hdelta.2.1⟩)
    (fun m hm ↦ h𝒵.label.coord_eq ▸ (hF.norm_coord_le m hm).trans
      (hdelta.2.2 _ (Nat.le_add_right _ _) hm)) hq hbα hbτ).2
  rw [hqF] at hdefs
  have hfree : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (2 * ((C.L : ℝ) ^ 2 * α))
      (Data.averages 𝔫.cubeTest.hr F n) :=
    hfull.plaqSmallOn (h𝒳.unionSites_subset_newSeqOn_Ω hX 𝔫.toBoundaryParams hL)
      (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) (subset_inter unionSites_subset_bodyDomain
        ((unionSites_subset_treatedRegion hX).trans subset_union_right))
  have hεa₁ : ε ≤ K.a₁v := Kd.le_of_Cd'_mul_le hε.le hεd
  have hαa : 2 * ((C.L : ℝ) ^ 2 * α) ≤ K.a₁v := hαε.trans hεa₁
  have hcentre := h𝒵.free
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcentre
  have hdef₀ := hdefs.free_defined
  rw [h𝔫.a₀v_eq] at hdef₀
  obtain ⟨Uₙ, hUₙ, hUₙ'⟩ := hcentre.exists_centredMinimiser_eq hS hK
    (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl (𝔫.cubeTest.freeSeqSupport
      (heM₁ := h𝔫.eM₁_le) K.R₂_pos h𝔫.cubeTest_M₁_pos h𝔫.R₂_mul_M₁_le h𝔫.eMc_le_eM₂
        (CubeGrid.isUnion_unionSites X)) hε.le hεd
    (𝔫.cubeTest.isRegularData_cubeData_freeSeq (hV.mono (by linarith)) hε.le hcells)
    (V' := cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (Data.averages 𝔫.cubeTest.hr F n))
    (fun i hi b hb hbX ↦ by
      have hin := CubeTestParams.le_of_mem_layerBonds_freeSeq hb
      exact (Scales.complexStraightData_congr hcells
        (V' := (Data.averages 𝔫.cubeTest.hr F n).toConfig) havgX hin hbX).trans
          (congrFun₂ (toComplex_cubeData_apply 𝔫.cubeTest.hr C _ _ hin) b.1 b.2).symm)
    (𝔫.cubeTest.isRegularData_cubeData_freeSeq (hfree.mono hαa) ha₁v.le hcells) hdef₀
  -- the configuration `c₃^full`
  obtain ⟨c₃, hc₃, hc₃'⟩ : ∃ c : GField G C.size, h𝒳.fullConfig hL 𝔫 X 𝒵 F.toConfig = c.toConfig ∧
      restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) c = axialMinimiser 𝔫.cubeTest.hr
        (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)) _ 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v K.a₁v
            (Data.averages 𝔫.cubeTest.hr F) := by
    obtain ⟨W₃, hW₃⟩ := h𝔟.exists_support_chainNewSeq_eq_chainNewSupport h𝒳 hL
    have hcentre := h𝒵.full
    have hdef₀ := hdefs.full_defined
    have hdom {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
        (hb : b ∈ (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2)).layerBonds i hi)
        (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)) :
        C.complexAverages F.toConfig i b.1 b.2 = Data.averages 𝔫.cubeTest.hr F i b.1 b.2 := by
      have hb' := Scales.mem_bondsWithin.1 hbY
      exact HB rfl HY.two_mul_L_le (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) hempty hα
        (by linarith) hplaq i hi b hb ((HY.containsLayerBlocks i hi b hb hb'.1 hb'.2).trans hWY)
    rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcentre
    rw [h𝔫.a₀v_eq] at hdef₀
    rw [AreSmallOld.fullConfig]
    rw [← hW₃] at hcentre hdef₀ hreg hfull hdom ⊢
    exact hcentre.exists_centredMinimiser_eq hS hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl
      (W₃.localisedInter (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)
        (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) h𝔫.cubeTest_M₁_pos h𝔟.R₂_mul_M₁_le) hε.le hεd
      (hreg.mono hαε) (fun i hi b hb hbY ↦ hdom hi hb hbY) (hfull.mono hαa) hdef₀
  -- the configuration `c₁`
  have hY₁ := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X)
    (k := 0))
  have H₁' := h𝔟.minimiserHyp_labelSeqOn hK (ℓ := ℓ) hY₁
  obtain ⟨V₁, hV₁, hV₁reg, hchain⟩ := hbody.exists_chain hX H₁' HL.labelData_eq havgY
  obtain ⟨c₁, hc₁, hc₁'⟩ : ∃ c : GField G C.size,
      h𝒳.bodyConfig hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ = c.toConfig ∧
      restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) c = axialMinimiser 𝔫.cubeTest.hr
        (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)) _ 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v K.a₁v V₁ := by
    obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_supportPlus (ℓ := ℓ) hY₁
    have hcentre := h𝒵.body
    have hreg₁ := h𝒵.body_isRegularData
    rw [AreSmallOld.IsBodyConfigDefined, h𝔫.a₀v_eq] at hdef
    rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcentre
    rw [AreSmallOld.bodyConfig_eq_centredMinimiser]
    rw [← hW₁] at hcentre hreg₁ hdef hV₁ hV₁reg ⊢
    exact hcentre.exists_centredMinimiser_eq hS hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl W₁
      hεs hεs' hreg₁ hV₁ (hV₁reg.mono hac₃) hdef
  -- the agreement of the data, their regularity and the minimality
  have hagree : ℓ.WilsonTailDataAgree P.toOperationParams X 𝔫.toBoundaryParams F V₁
      ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0)
      (ℓ.boxBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V') := by
    refine ⟨hchain, fun i hi b hb hbX hbI ↦ ?_, fun b hb ↦ ?_⟩
    · rw [← (h𝒳 X hX).stageLocalSeq_zero hL 𝔫] at hb
      exact (h𝒳 X hX).realLabelData_eq_cubeData hL 𝔫 HL.data_eq havgX _ 0
        (h𝒳 X hX).oldOrder_lt.le hb hbX hbI
    · exact (CubeTestParams.boxBackground_mem_extensions b (Scales.mem_outerBonds.1 hb).2).trans
        (hout b hb)
  have hregular : h𝒳.WilsonTailRegular hL 𝔫.toBoundaryParams X (2 * P.aStar) F V₁
      ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0)
      (ℓ.boxBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V') :=
    have hαs : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 2 * P.aStar := by linarith
    { body := hV₁reg
      full := hfull.mono hαs
      label := HL.isRegularData
      box := CubeTestParams.isRegularData_cubeData_freeSeq _ HL.plaqSmallOn (by linarith) hcells
      free := CubeTestParams.isRegularData_cubeData_freeSeq _ (hfree.mono hαs) (by linarith)
        hcells }
  have ha₁ : 2 * P.aStar ≤ 𝔫.cubeTest.a₁v := hac₃.trans_eq h𝔫.a₁v_eq.symm
  have hM' := hregular.wilsonTailMinimisers hX h𝔟 h𝔫 h𝔱 ha₁
    (by rw [h𝔱.transport_eq, h𝔫.a₀v_eq, h𝔫.a₁v_eq]; exact hc₁')
    (by rw [h𝔱.transport_eq, h𝔫.a₀v_eq, h𝔫.a₁v_eq]; exact hc₃')
  -- `c^{(0)}_X`: on `X ∩ W⁺` the minimal configuration, on the other bonds in `X` the centre
  set c₀ := ((h𝒳 X hX).realLabelConfig hL 𝔫 W (𝒵.label X).coord 0).extend ((𝒵.label X).field 0)
    with hc₀
  have hr₀ : restrict (ℓ.componentSupport X) c₀ = restrict (ℓ.componentSupport X)
      ((h𝒳 X hX).realLabelField hL 𝔫 W (𝒵.label X).coord 0) := by
    rw [hc₀, restrict_extend, IsSmallOld.restrict_realLabelField]
  have hM'' : h𝒳.WilsonTailMinimisers hL 𝔫.toBoundaryParams X F c₁ c₃ c₀
      ((ℓ.boxMinimiserAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V').extend 1)
      ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (Data.averages 𝔫.cubeTest.hr F n)).extend 1)
      V₁ ((h𝒳 X hX).realLabelData hL 𝔫 W (𝒵.label X).coord 0)
      (ℓ.boxBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V') :=
    { hM' with
      label_min := hr₀ ▸ hM'.label_min
      label_ax := hr₀ ▸ hM'.label_ax }
  -- `c₁` and `c^{(0)}_X` agree at the bonds of the layer zero in `X`
  have hzero : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), b.2 ∉ ℓ.Ω 1 →
      b.2 + unit _ b.1 ∉ ℓ.Ω 1 → c₁ b.1 b.2 = c₀ b.1 b.2 := by
    intro b hb h₀ h₁
    by_cases hbs : b ∈ bondsIn (ℓ.componentSupport X)
    · exact hagree.apply_eq_of_mem_fieldsWithData (h𝒳 X hX) hM''.body_min.1.2 hM''.label_min.1.2
        hbs h₀ h₁
    have hbW : b ∉ bondsIn ℓ.supportPlus := fun h ↦ hbs (mem_bondsIn.2
      ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hb).1, (mem_bondsIn.1 h).1⟩,
        mem_componentSupport.2 ⟨(mem_bondsIn.1 hb).2, (mem_bondsIn.1 h).2⟩⟩)
    have hdef₁ := hdef
    rw [AreSmallOld.IsBodyConfigDefined] at hdef₁
    have e₁ := (congrFun₂ hc₁ b.1 b.2).symm.trans
      ((congrFun₂ (AreSmallOld.bodyConfig_eq_centredMinimiser ..) b.1 b.2).trans
        (DomainSeq.centredMinimiser_apply_of_notMem_bondsIn hdef₁ H₁'.hasCollar
          fun h ↦ hbW (bondsIn_mono inter_subset_right h)))
    exact Subtype.ext (e₁.trans (congrArg Subtype.val ((h𝒵.body_field b hb hbW h₀ h₁).trans
      (extend_of_notMem _ _ hbs).symm)))
  refine ⟨c₁, c₃, c₀, _, _, V₁, _, _, hregular.isWilsonTailAt h𝔟 hK ha.le ha₁ hagree hM'' hX hzero
    (fun b _ ↦ congrFun₂ hc₁ b.1 b.2) (fun b _ ↦ congrFun₂ hc₃ b.1 b.2) HL.box_eq
    fun b hb ↦ (congrFun₂ hUₙ b.1 b.2).trans (congrArg Subtype.val ?_), fun _ ↦ HL.labelConfig_eq⟩
  rw [extend_of_mem 1 _ hb, CubeTestParams.freeMinimiser, h𝔱.transport_eq, h𝔫.a₀v_eq, h𝔫.a₁v_eq]
  exact congrFun hUₙ' ⟨b, hb⟩

/-- **The hypotheses of `lem:wilson-tail` at a real pair** (Core, `lem:component-hypotheses`(ii)):
the theorem `HasSupportMovedMinimiser.exists_hasWilsonTailAt_of_isBodyDataRegular`, where the
regularity of the data of `c₁` is only asked outside the component.  There these data and the
averages of `F` are within `ε₂ ≤ c` of data regular with `ε₂` for the sequence of the second
configuration (`Label.AreSmallOld.IsBodyDataNear`); in the component the data are those of the
label, which are regular by `lem:label-data-real`(i).  In the Core the condition follows from
`prop:second-configuration`, with the averages of the second configuration of the chain. -/
theorem HasSupportMovedMinimiser.exists_hasWilsonTailAt
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₁₀' : 0 < c₁₀') (hc₁₄ : 0 < c₁₄)
    (hC₂₄ : 1 ≤ C₂₄) (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ Kc Cτ c₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      Label.labelDataSize C P n δ ε ≤ c → ∀ {εs : ℝ}, 0 ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U₀ n) (f X).old (f X).box
        (𝒵.label X).coord →
      ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
        {E : SecondEntryForms N C.size},
      IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E →
      (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
      ∀ {F : GField G C.size}, q.toConfig = F.toConfig → ∀ {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ →
      ∀ {ε₂ : ℝ}, 0 ≤ ε₂ → ε₂ ≤ c →
      h𝒳.IsBodyDataNear hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃
        (Data.averages 𝔫.cubeTest.hr F) ε₂ →
      h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 F f H₁ H₂ H₃ 0
        (2 * (L : ℝ) ^ 2 * K.B₃ * a) := by
  obtain ⟨Kc₁, Cτ₁, c₁, δ₁, hKc₁, hCτ₁, hc₁, hδ₁, Hreg⟩ :=
    hS.exists_hasWilsonTailAt_of_isBodyDataRegular hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨Kc₂, Cτ₂, c₂, δ₂, hKc₂, -, hc₂, hδ₂, Hlabel⟩ :=
    hS.exists_isRealLabelStagesAt_of_isLayerPairRep hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨cR, Cr, hcR, hCr, HR⟩ :=
    Label.AreSmallOld.exists_isBodyDataRegular_of_isBodyDataNear (N := N) hr hG L
  have hCr₀ : 0 < Cr := by linarith
  refine ⟨max Kc₁ Kc₂, max Cτ₁ Cτ₂, min c₁ c₂, min δ₁ δ₂, hKc₁.trans (le_max_left _ _),
    hCτ₁.trans (le_max_left _ _), by positivity, by positivity, fun a ha hac ↦ ?_⟩
  obtain ⟨e₁, x₁, he₁, he₁', he₁'', hx₁, Hreg⟩ := Hreg a ha (hac.trans (min_le_left _ _))
  obtain ⟨e₂, x₂, he₂, -, -, hx₂, Hlabel⟩ := Hlabel a ha (hac.trans (min_le_right _ _))
  refine ⟨min e₁ e₂, min (min x₁ x₂) (min cR (2 * a / Cr)), by positivity,
    (min_le_left _ _).trans he₁', (min_le_left _ _).trans he₁'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm hsize εs hεs hεs' Y hY U₀ U hU R f 𝒵 h𝒵 hF
    βd Br bd q A' E hq hbα hbτ F hqF H₁ H₂ H₃ hdef ε₂ hε₂ hε₂c hnear
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  simp only [le_min_iff] at hε₂c hsize
  obtain ⟨-, hcR', hCr'⟩ := hε₂c
  rw [le_div_iff₀' hCr₀] at hCr'
  have hsm₁ := hsm.of_le (min_le_left e₁ e₂) ((min_le_left _ _).trans (min_le_left x₁ x₂))
    (labelMoveSize_mono (zero_le_one.trans hKc₁) (le_max_left _ _) hC₂₄' hsm.rc_pos.le le_rfl)
      (le_max_left _ _)
  have hsm₂ := hsm.of_le (min_le_right e₁ e₂) ((min_le_left _ _).trans (min_le_right x₁ x₂))
    (labelMoveSize_mono (zero_le_one.trans hKc₂) (le_max_right _ _) hC₂₄' hsm.rc_pos.le le_rfl)
      (le_max_right _ _)
  refine Hreg h𝔫 h𝔱 hPa hsm₁
    ((Label.labelDataSize_antitone (min_le_left δ₁ δ₂)).trans hsize.1.1) hεs hεs' hY hU h𝒵 hF
    hq hbα hbτ hqF hdef ?_
  obtain ⟨havgY, havgX, V', W, -, HL⟩ := Hlabel h𝔫 h𝔱 hPa hsm₂
    ((Label.labelDataSize_antitone (min_le_right δ₁ δ₂)).trans hsize.1.2) hY hU h𝒵.label hF hq hbα
    hbτ hqF
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  refine HR rfl rfl h𝔟 hK hX hε₂ hcR' hCr' HL.labelData_eq HL.isRegularData havgY
    (fun i hi b hb hbI hbI₂ ↦ ?_) hnear
  -- a bond of the label in `X^{∼-1}` with no end in `X^{∼-2}` is one of the layer `n`
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  rw [(h𝒳 X hX).realLabelData_eq_cubeData hL 𝔫 HL.data_eq havgX _ 0 (h𝒳 X hX).oldOrder_lt.le
    ((h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbI) hbX hbI₂]
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono
    (unionSites_subset_bodyDomain (k := 0)) hbX)
  rw [Scales.mem_bondsMeeting, not_or] at hbI₂
  obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω (ℓ.Ω_of_lt _ n.lt_succ_self)
    ((h𝒳 X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)) hb
      (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hbI₂.1⟩, mem_sdiff.2 ⟨h₂, hbI₂.2⟩⟩)
  rw [cubeData_self]

end Main

end CoreLean.WilsonLoop
