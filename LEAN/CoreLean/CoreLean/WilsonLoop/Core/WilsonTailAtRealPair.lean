module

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
gauge field `U` with small plaquettes and small forms, and for the centres of the Wilson part at
`U`.  The centres are not those of the gauge field `F` of the pair itself.

* `U_{n,X}(M^n(F))` and `c₃^full` are minimisers about regular centres at data with values in `G`,
  so they are the axial minimisers for these data
  (`DomainSeq.IsRegularCentre.exists_centredMinimiser_eq`).  The averages of `F` are regular by the
  bounds (E1) of the pair.
* The box and the label are real by `HasSupportMovedMinimiser.exists_isRealLabelAt`.
* For `c₁` two facts are hypotheses: it is defined at the pair (`IsBodyConfigDefined`), and its data
  have values in `G` and are regular (`IsBodyDataRegular`).  Its data on the outer bonds are the
  averages of the second configuration of the chain, on the inner bonds they are those of the label.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsBodyDataRegular`: the data of `c₁` are regular data with
  values in `G`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_centredMinimiser_eq`: the minimiser about the
  centre at regular data, at other regular data with values in `G`.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsBodyDataRegular.exists_chain`: the agreement of the data
  of the body with those of the label and the averages of `F`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_hasWilsonTailAt`: the hypotheses of
  `lem:wilson-tail` at a real pair.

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

/-- **The minimiser about the centre at regular data is, at other regular data with values in `G`,
the axial minimiser** (Core, the remark after `def:chain-pair`, `lem:support-moved-minimiser`): let
`D` fit the numbers of `thm:minimiser` and let `W` be a support of it.  Let `Z` be the centre at
data `V₀` regular on `W` with the constant `ε`, `C'_dε ≤ a^v_1`, and let `V` have on the bonds of
the layers in `W` the values of data `V'` with values in `G`, regular on `W`.  If the minimiser
about `Z` is defined at `V`, it is a gauge field, and on `W` the axial minimiser for `V'`. -/
theorem HasSupportMovedMinimiser.exists_centredMinimiser_eq {r : ℝ} {hr : G.IsLogRadius r}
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
  exact (hS.isRegularCentre hK hD hM hR W hε hCd' (hZ.data_eq.symm ▸ hV₀)
    (hZ.data_eq.symm ▸ hZ.restrict_field) hZ.radius_eq hZ.bound_eq).exists_centredMinimiser_eq
      H.toMinimiserUniquenessHyp H.hasCollar hVV' hV' hdef

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG)
  (f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G)
  (U : Config N C.size) (H₁ H₂ H₃ : Form1 N C.size)

/-- **The data of `c₁` have values in `G` and are regular with the constant `a`** (Core, the proof
of `lem:component-hypotheses`(ii), `def:chain-pair`(v)), on the bonds which `c₁` reads.  On the
outer bonds of the localisation these data are the averages of the gauged move of the second
configuration, and on the inner bonds those of the label. -/
def IsBodyDataRegular (a : ℝ) : Prop :=
  ∃ V₁ : Data G C.toScales,
    (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) →
        h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 = V₁ i b.1 b.2) ∧
    IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V₁ a

variable {h𝒳 hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃}

/-- **The data of the label in the body** (Core, `def:chain-pair`(i), `def:label-data`(i), (iii)),
where the data of the component are data `V₀` with values in `G` and the averages of `𝐔` on the
layers of the new sequence in the body are data `A` with values in `G`: on the bonds of the layers
of the label in `𝖻_X` they are `V₀` in `X^{∼-1}` and `A` elsewhere.  On the bonds with an end in
`W_h^{∼1}` they are the field of the term, which `V₀` contains. -/
theorem pairLabelData_body_apply (hX : X ∈ 𝒳) {V₀ A : Data G C.toScales}
    (hV₀ : (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
        (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 =
          V₀.toComplex)
    (hA : ∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) → C.complexAverages U i b.1 b.2 = A i b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0)) :
    (𝒵.chainAt (f X)).pairLabelData P.toOperationParams 𝒳
        (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) (ℓ.bodyDomain X 0) i b.1 b.2 =
      ((if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2 else A i b.1 b.2 :
        G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt _ n.lt_succ_self) hb
  have hXs := h𝒳 X hX
  refine h𝒳.gluedLabelData_eq (hi := hi) (fun hF ↦ ?_) (fun X' hX' hI ↦ ?_) fun hI ↦ ?_
  · -- near the old region
    have hF' : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
      rw [hcomp] at hF
      simpa [chainNbhd] using hF
    have hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X) := by
      by_contra hI
      have key {y} (hy : y = b.2 ∨ y = b.2 + unit _ b.1)
          (hyW : (C.cells i hi).centre y ∈ ℓ.oldNbhd X (P.oldOrder n) 1) : False := by
        have h₂ := hXs.oldNbhd_one_subset_componentInterior_two hyW
        rw [← hXs.unionSites_sdiff_Ω_eq_componentInterior_two] at h₂
        exact (mem_sdiff.1 h₂).2 (hXs.mem_Ω_of_notMem_bondsWithin_componentInterior hin hI hy
          (mem_sdiff.1 h₂).1)
      exact (Scales.mem_bondsMeeting.1 hF').elim (key (.inl rfl)) (key (.inr rfl))
    rw [ite_eq_left hI]
    refine Eq.trans ?_ (congrFun₂ (congrFun hV₀ i) b.1 b.2)
    obtain ⟨hbN, e⟩ := hXs.pairLabelData_apply_of_mem_oldNbhd hL 𝔫 (𝒵.label X)
      ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s
        (𝒵.box X) (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X)
        (Nat.zero_le _) hi (hXs.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hI) hF'
    rw [e, IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi (mem_inter.2
      ⟨hbN, Scales.bondsWithin_mono (componentInterior_subset X) hI⟩),
      ComplexData.piecewise_apply_of_notMem hi fun h ↦ ((hXs.mem_boxBonds hL).1 h).2.2 hF',
      ComplexData.piecewise_apply_of_mem hi hF']
    rfl
  · rw [hcomp, mem_singleton] at hX'
    subst hX'
    rw [ite_eq_left hI]
    refine Eq.trans ?_ (congrFun₂ (congrFun hV₀ i) b.1 b.2)
    simp only [pairArguments, dite_eq_left hX]
  · rw [ite_eq_right (hI X (by simp [hcomp]))]
    exact hA i hi b (h𝒳.mem_layerBonds_of_notMem_componentInterior hL
      (h𝒳.isChainDomains_bodyDomain hX 𝔫.toBoundaryParams).unionSites_subset hb
      (Scales.bondsWithin_mono (subset_inter subset_rfl
        (h𝒳.bodyDomain_subset_chainNewSupport hX (Nat.zero_le 3))) hbY) hI).2.1 hbY

/-- **The data of the body agree with those of the label and the averages** (Core,
`def:chain-pair`(i), (v), the proof of `lem:component-hypotheses`(ii)): if the data of `c₁` have
values in `G` and are regular, there are such data `V₁` which are, as `WilsonTailDataAgree.chain`
asks, on all the bonds of the layers of the label in `𝖻_X` the data `V₀` of the component in
`X^{∼-1}` and the averages `A` elsewhere. -/
theorem IsBodyDataRegular.exists_chain {a : ℝ}
    (h : h𝒳.IsBodyDataRegular hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ a) (hX : X ∈ 𝒳) {a₀v a₁v B₃ : ℝ}
    (H : (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).MinimiserHyp 𝔫.cubeTest.hr
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) 𝔫.cubeTest.hG a₀v a₁v B₃) {V₀ A : Data G C.toScales}
    (hV₀ : (h𝒳 X hX).pairLabelData hL 𝔫 (𝒵.label X) ((h𝒳 X hX).lastStageData hL 𝔫
      (C.complexAverages U n) (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X)
        (C.complexAverages U n)) (f X).box (f X).old.toComplex) ((f X).starForms ℓ X) 0 =
          V₀.toComplex)
    (hA : ∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) → C.complexAverages U i b.1 b.2 = A i b.1 b.2) :
    ∃ V₁ : Data G C.toScales,
      (∀ i hi, ∀ b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) →
          h𝒳.bodyData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 = V₁ i b.1 b.2) ∧
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V₁ a ∧
      ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
        V₁ i b.1 b.2 = if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2
          else A i b.1 b.2 := by
  classical
  obtain ⟨V, hV, hreg⟩ := h
  -- on the bonds of the layers of the label the new values, elsewhere the given data
  set V₁ : Data G C.toScales := Data.piecewise (fun i hi ↦ ℓ.toDomainSeq.layerBonds i hi ∩
    C.bondsWithin i hi (ℓ.bodyDomain X 0))
      (Data.piecewise (fun i hi ↦ C.bondsWithin i hi (ℓ.componentInterior X)) V₀ A) V with hV₁
  have hlabel (i) (hi : i ≤ C.k) (b) (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
      (hbY : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0)) :
      V₁ i b.1 b.2 = if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then V₀ i b.1 b.2
        else A i b.1 b.2 := by
    rw [hV₁, Data.piecewise_apply_of_mem hi (mem_inter.2 ⟨hb, hbY⟩)]
    split_ifs with hI
    exacts [Data.piecewise_apply_of_mem hi hI, Data.piecewise_apply_of_notMem hi hI]
  have heq (i) (hi : i ≤ C.k) (b)
      (hb : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).layerBonds i hi)
      (hbW : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳)) :
      V₁ i b.1 b.2 = V i b.1 b.2 := by
    have hbY := Scales.bondsWithin_mono inter_subset_left hbW
    by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · refine (hlabel i hi b hbℓ hbY).trans (Subtype.ext ?_)
      rw [← hV i hi b hb hbW, bodyData, DomainSeq.linkData_of_mem hi hbℓ]
      exact (pairLabelData_body_apply hX hV₀ hA hbℓ hbY).symm
    · rw [hV₁]
      exact Data.piecewise_apply_of_notMem hi fun h ↦ hbℓ (mem_inter.1 h).1
  have hE : V₁.EqOnLayers (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) V :=
    ⟨fun i hi b hb h₁ h₂ ↦ heq i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
  exact ⟨V₁, fun i hi b hb hbW ↦ (hV i hi b hb hbW).trans (congrArg _ (heq i hi b hb hbW).symm),
    (hE.isRegularData_iff_of_containsPlaquetteBlocks H.two_mul_L_le
      (H.hasCollar.containsPlaquetteBlocks H.two_mul_L_le)).2 hreg, hlabel⟩

end Label.AreSmallOld

section Main

open Label

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The hypotheses of `lem:wilson-tail` at a real pair** (Core, `lem:component-hypotheses`(ii)):
there are `K_⋄, C_τ ≥ 1` and `c₀, δ > 0`, and for every `a_⋆ ≤ c₀/2` numbers
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label and the fields, with
the following property.  Let the numbers be small (`IsWilsonMoveSmall`, `labelDataSize`), let the
centres of the Wilson part be formed at a gauge field `U` on `Y ⊇ 𝖻_X^{∼2}` and at the fields `f` of
the term, which satisfy the hypotheses of `lem:label-data-real`.  Let `𝐔 = e^{ia₀A'}U` be a pair
with the explicit conditions of `def:evaluation-pairs` for the new sequence, whose configuration is
a gauge field `F`.  If `c₁` is defined at `F` and the forms, and its data have values in `G` and are
regular with `2a_⋆`, then the hypotheses of `lem:wilson-tail` hold at the pair with `b = 0` and
`t = 2L²B₃a_⋆`. -/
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
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U : SupportField G Y}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs (U.extend 1) →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr (U.extend 1) n) (f X).old (f X).box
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
  obtain ⟨Kc₂, c₂, δ, hKc₂, hc₂, hδ, Hlabel⟩ :=
    hS.exists_isRealLabelAt hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨cA, Cτ', hcA, hCτ', HA⟩ :=
    Label.AreSmallOld.exists_averages_of_isLayerPairRep (N := N) hr hG L
  obtain ⟨cB, hcB, HB⟩ := DomainSeq.exists_complexAverages_eq_averages_of_mem_Ω (N := N) hr L
  have hL₀ : 0 < L := by omega
  have hreg₀ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL₀
  have ha₁v := K.a₁v_pos
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  refine ⟨max Kc₁ Kc₂, max Cτ Cτ', min (min c₁ c₂) K.a₁v, δ, hKc₁.trans (le_max_left _ _),
    hCτ.trans (le_max_left _ _), by positivity, hδ, fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨⟨hac₁, hac₂⟩, hac₃⟩ := hac
  obtain ⟨e₁, x₁, he₁, he₁', he₁'', hx₁, Hmove⟩ := Hmove a ha hac₁
  obtain ⟨e₂, x₂, he₂, -, -, hx₂, Hlabel⟩ := Hlabel a ha hac₂
  refine ⟨min e₁ e₂, min (min x₁ x₂) (min (min cA cB) (min (regAvgSmallConst G r L)
    (min a (K.a₁v / Kd.Cd')))), by positivity, (min_le_left _ _).trans he₁',
    (min_le_left _ _).trans he₁'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm hsize εs hεs hεs' Y hY U R f 𝒵 h𝒵 hF βd Br bd
    q A' E hq hbα hbτ F hqF H₁ H₂ H₃ hdef hbody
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
  have hboxle := hsm.box_le
  have hlab := hsm.labelMoveSize_le
  have hsize' := hsize
  simp only [le_min_iff] at hεc hboxle hlab hsize'
  obtain ⟨-, ⟨hεA, hεB⟩, hεr, hεa, hεd⟩ := hεc
  rw [le_div_iff₀' hCd'] at hεd
  have hαε := hsm.plaq_le
  have hαL₀ : 0 ≤ (C.L : ℝ) ^ 2 * α := by positivity
  have hαL : α ≤ (C.L : ℝ) ^ 2 * α := le_mul_of_one_le_left hα hL₁
  have hττ : τ ≤ rc := (le_mul_of_one_le_left hτ (hCτ.trans (le_max_left _ _))).trans hsm.form_le
  have hKc₀ : 0 ≤ Kc₁ := zero_le_one.trans hKc₁
  have hKc₀' : 0 ≤ Kc₂ := zero_le_one.trans hKc₂
  have h16 := hsm.pow_mul_le
  have h5 := hsm.pow_mul_R_le
  have hmin₁ : min e₁ e₂ ≤ e₁ := min_le_left _ _
  have hmin₂ : min e₁ e₂ ≤ e₂ := min_le_right _ _
  -- the averages of the gauge fields of the base and of the pair
  obtain ⟨hV, hreg, htop, -, -⟩ := HA rfl h𝔟 hK h𝒳 hL hX hY hq hα (by linarith) hτ (by linarith)
    hbα hbτ
  have hempty : (h𝒳.chainNewSeq hL).Ω (n + 1) = ∅ := h𝒳.chainNewSeq_Ω_succ
  have hplaq (i) (hi : i ≤ n) := hq.plaqDev_pair_le_of_mem_Ω (D := h𝒳.chainNewSeq hL) hqF hα hbα hi
  have HY := h𝔟.minimiserHyp_newSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  have HU := h𝔟.minimiserHyp_chainNewSeq hK h𝒳 hL
  have hWY : ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 ⊆ Y := inter_subset_left.trans hY
  have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y := unionSites_subset_bodyDomain.trans hY
  have hcells := isUnion_cells_unionSites ℓ X
  have hfull : IsRegularData 𝔫.cubeTest.hr (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
      (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (Data.averages 𝔫.cubeTest.hr F)
        (2 * ((C.L : ℝ) ^ 2 * α)) :=
    (h𝒳.chainNewSeq hL).isRegularData_averages_of_mem_Ω _ HY.two_mul_L_le
      (fun j ↦ DomainSeq.localisedSeq_Ω_subset j) hempty hWY HY.hasCollar hα (by linarith) hplaq
  have havgF (i) (hi : i ≤ C.k) (b) (hb : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi)
      (hbY : C.bondCells hi b ⊆ Y) := HB rfl HU.two_mul_L_le (fun _ ↦ subset_rfl) hempty hα
    (by linarith) hplaq i hi b hb hbY
  have havgX (b) (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
      C.complexAverages F.toConfig n b.1 b.2 = Data.averages 𝔫.cubeTest.hr F n b.1 b.2 := by
    have hb' := Scales.mem_bondsWithin.1 hb
    exact havgF n ℓ.ord_le b (h𝒳.mem_layerBonds_chainNewSeq hL hX hb)
      ((C.bondCells_subset ℓ.ord_le hcells hb'.1 hb'.2).trans hXY)
  -- the box and the label
  have hdelta := Label.le_of_labelDataSize_le hε.le hsize'.1.1
  obtain ⟨V', W, hout, HL⟩ := Hlabel h𝔫 h𝔱 rfl hrc hrcε (h16.trans (by linarith))
    (h5.trans (by linarith)) hboxle.1.2 hsize'.1.2
    ((labelMoveSize_mono hKc₀' (le_max_right _ _) hC₂₄' hrc.le).trans hlab.1.2) h𝒵.label hF
    (U := F.toConfig) (V₁ := Data.averages 𝔫.cubeTest.hr F n)
    (fun b hb ↦ havgX b (Scales.mem_outerBonds.1 hb).1) (by
      have h := (htop.mono (T' := C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) (fun _ hb ↦ (Scales.mem_outerBonds.1 hb).1)
          ((mul_le_mul_of_nonneg_right (le_max_right Cτ Cτ') hτ).trans hsm.form_le))
      intro b hb
      obtain ⟨B, hB, hBn, e⟩ := h b hb
      rw [hqF, havgX b (Scales.mem_outerBonds.1 hb).1] at e
      exact ⟨B, hB, hBn, e⟩)
  -- the configurations with free data
  have hsm₁ : IsWilsonMoveSmall C n P.toOperationParams e₁ x₁ Kc₁ C₂₄ Cτ ε rc α τ :=
    { hsm with
      pow_mul_le := h16.trans (by linarith)
      pow_mul_R_le := h5.trans (by linarith)
      box_le := hboxle.1.1
      labelMoveSize_le :=
        (labelMoveSize_mono hKc₀ (le_max_left _ _) hC₂₄' hrc.le).trans hlab.1.1
      form_le := (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ).trans hsm.form_le }
  have hdefs := (Hmove h𝔫 h𝔱.usesAxialOrMeanTransports rfl hsm₁ hY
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
  obtain ⟨Uₙ, hUₙ, hUₙ'⟩ := hS.exists_centredMinimiser_eq hK (h𝔫.fits le_rfl (by norm_num) _) hMc
    le_rfl (𝔫.cubeTest.freeSeqSupport (heM₁ := h𝔫.eM₁_le) K.R₂_pos h𝔫.cubeTest_M₁_pos
      h𝔫.R₂_mul_M₁_le h𝔫.eMc_le_eM₂ (CubeGrid.isUnion_unionSites X)) hε.le hεd
    (𝔫.cubeTest.isRegularData_cubeData_freeSeq (hV.mono (by linarith)) hε.le hcells) hcentre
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
    exact hS.exists_centredMinimiser_eq hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl
      (W₃.localisedInter (𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi isUnion_bodyDomain)
        (h𝔟.eM₁_le_eMc.trans (Nat.le_succ _)) h𝔫.cubeTest_M₁_pos h𝔟.R₂_mul_M₁_le) hε.le hεd
      (hreg.mono hαε) hcentre (fun i hi b hb hbY ↦ hdom hi hb hbY) (hfull.mono hαa) hdef₀
  -- the configuration `c₁`
  have hY₁ := 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_bodyDomain (ℓ := ℓ) (X := X)
    (k := 0))
  have H₁' := h𝔟.minimiserHyp_labelSeqOn_chainNewSupport hK h𝒳 hL hY₁
  have hY₁Y : ℓ.bodyDomain X 0 ⊆ Y := (bodyDomain_mono (Nat.zero_le 2)).trans hY
  obtain ⟨V₁, hV₁, hV₁reg, hchain⟩ := hbody.exists_chain hX H₁' HL.labelData_eq
    fun i hi b hb hbY ↦ by
      have hb' := Scales.mem_bondsWithin.1 hbY
      exact havgF i hi b hb ((C.bondCells_subset hi (isUnion_cells_bodyDomain.of_dvd
        (C.cells_side_dvd_cells hi ℓ.ord_le (DomainSeq.le_of_mem_layerBonds hempty hb))) hb'.1
          hb'.2).trans hY₁Y)
  obtain ⟨c₁, hc₁, hc₁'⟩ : ∃ c : GField G C.size,
      h𝒳.bodyConfig hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 F.toConfig f H₁ H₂ H₃ = c.toConfig ∧
      restrict (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) c = axialMinimiser 𝔫.cubeTest.hr
        (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)) _ 𝔫.cubeTest.hG
          (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v K.a₁v V₁ := by
    obtain ⟨W₁, hW₁⟩ := h𝔟.exists_support_labelSeqOn_chainNewSupport h𝒳 hL hY₁
    have hcentre := h𝒵.body
    have hreg₁ := h𝒵.body_isRegularData
    rw [AreSmallOld.IsBodyConfigDefined, h𝔫.a₀v_eq] at hdef
    rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcentre
    rw [AreSmallOld.bodyConfig_eq_centredMinimiser]
    rw [← hW₁] at hcentre hreg₁ hdef hV₁ hV₁reg ⊢
    exact hS.exists_centredMinimiser_eq hK (h𝔫.fits le_rfl (by norm_num) _) hMc le_rfl W₁ hεs
      hεs' hreg₁ hcentre hV₁ (hV₁reg.mono hac₃) hdef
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
  refine ⟨c₁, c₃, _, _, _, V₁, _, _, hregular.isWilsonTailAt h𝔟 hK ha.le ha₁ hagree hM' hX
    (fun b _ ↦ congrFun₂ hc₁ b.1 b.2) (fun b _ ↦ congrFun₂ hc₃ b.1 b.2) HL.box_eq
    fun b hb ↦ (congrFun₂ hUₙ b.1 b.2).trans (congrArg Subtype.val ?_), fun _ ↦ HL.labelConfig_eq⟩
  rw [extend_of_mem 1 _ hb, CubeTestParams.freeMinimiser, h𝔱.transport_eq, h𝔫.a₀v_eq, h𝔫.a₁v_eq]
  exact congrFun hUₙ' ⟨b, hb⟩

end Main

end CoreLean.WilsonLoop
