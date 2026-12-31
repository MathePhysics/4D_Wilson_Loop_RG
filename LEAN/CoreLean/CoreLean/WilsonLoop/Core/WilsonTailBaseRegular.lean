module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.ChainOuterBase
public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground
public import CoreLean.WilsonLoop.Core.WilsonTailAtCentre
public import CoreLean.WilsonLoop.Core.WilsonTailBox

/-!
# Regularity of the third link at the base of the Wilson tail

Core, `lem:component-hypotheses`(ii), `lem:wilson-tail-complex`, `lem:wilson-configurations`.

## Main statement

`Label.RChoice.IsChainRegularTerm.exists_isRegularData_bodyCentre` bounds the data of the body
by a constant times `a_⋆` on every continuation of the new background.

## Proof

On the first two links use `prop:chain-regular` in the interior and the averages of the preceding
field outside. The new background and both minimal configurations have the same averages on
the bonds of order `n` in the overlap. At the third link use the data of the label in the interior.
Each passage from data to the averages of a minimiser costs a factor `2L²B₃` in layer units.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.Label

open Finset SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L}

omit [NeZero N] in
/-- **The data of a real link on the enlarged body** (Core, `def:chain-pair`(iii),(iv),
`lem:component-hypotheses`(ii)). In layer units the same bound `a` holds on the localised
support if it holds on the original layers and for the averages on the localised layers,
provided they agree off the second shrink on bonds of order `n`. -/
private theorem isRegularData_realLinkData {e : ℕ} {he : e ≤ C.mT} (he' : 𝔟.eMc ≤ e)
    {D : DomainSeq C.toScales e he 27} {k : ℕ} {W : Finset (Site C.size)}
    {V : Data G C.toScales} {F : GField G C.size} {a : ℝ} (hL : 28 ≤ C.L)
    (hD : D.Ω (n + 1) = ∅) (hT : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ D.Ω n)
    (hV : IsRegularData 𝔟.hr D W (D.realLinkData 𝔟.hr V F) a)
    {D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27}
    (hD' : D' = D.localisedSeq 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) 𝔟.heMc he' le_rfl n ℓ.ord_le)
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔟.eMc) (hW : D'.HasCollar (ℓ.bodyDomain X k ∩ W))
    (hF : IsRegularData 𝔟.hr D' (ℓ.bodyDomain X k ∩ W) (Data.averages 𝔟.hr F) a)
    (heq : ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2),
      V n b.1 b.2 = Data.averages 𝔟.hr F n b.1 b.2) :
    IsRegularData 𝔟.hr D' (ℓ.bodyDomain X k ∩ W) (D.realLinkData 𝔟.hr V F) a := by
  have hout : IsRegularData 𝔟.hr D' (ℓ.bodyDomain X k ∩ W)
      (Data.piecewise (fun i hi ↦ C.bondsMeeting i hi (ℓ.componentInterior X 2))
        (Data.averages 𝔟.hr F) (D.realLinkData 𝔟.hr V F)) a := by
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks
      ⟨fun i hi b _ hx hy ↦ ?_⟩ hRM (hW.containsPlaquetteBlocks hRM)).2 hF
    by_cases hI : b ∈ C.bondsMeeting i hi (ℓ.componentInterior X 2)
    · exact Data.piecewise_apply_of_mem hi hI
    rw [Data.piecewise_apply_of_notMem hi hI, DomainSeq.realLinkData]
    by_cases hb : b ∈ D.layerBonds i hi
    · rw [Data.piecewise_apply_of_mem hi hb]
      rw [Scales.mem_bondsMeeting, not_or] at hI
      have hbT : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X k \ ℓ.componentInterior X 2) :=
        Scales.mem_bondsWithin.2
          ⟨mem_sdiff.2 ⟨(mem_inter.1 hx).1, hI.1⟩, mem_sdiff.2 ⟨(mem_inter.1 hy).1, hI.2⟩⟩
      obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω hD hT hb hbT
      exact heq b hbT
    · exact Data.piecewise_apply_of_notMem hi hb
  subst D'
  intro j hj p hp hpW
  by_cases h : ∃ x ∈ C.plaqCells hj p, x ∈ ℓ.componentInterior X 2
  · obtain ⟨x, hx, hxI⟩ := h
    obtain ⟨hlt, ⟨x₀, -, hx₀⟩, -⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
    have hjn := DomainSeq.le_of_mem_Ω hD (DomainSeq.localisedSeq_Ω_subset _ hx₀)
    have hmin {y} (hy : y ∈ DomainSeq.plaqCornerSites j hj p) {i} (hi : i ≤ n) :
        y ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) i := by
      refine minimalDomain_mono unionSites_subset_bodyDomain i
        (componentInterior_subset_minimalDomain hL 𝔟.M₁_le 𝔟.eMc_add_two_le hi
          (mem_componentInterior_of_dinf_le hxI ?_))
      exact (Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne hx
        (C.plaqCornerSites_subset_plaqCells hj p hy)).trans
        ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos hjn)).trans
          (C.two_mul_pow_le_M_mul_R_mul_pow n n))
    refine hV.plaqDev_le_of_eqOn_plaqCells hp (hpW.trans inter_subset_right)
      (fun y hy ↦ ?_) (fun y hy hΩ ↦ ?_) (fun _ _ _ _ _ ↦ rfl)
    · rw [DomainSeq.localisedSeq_Ω_of_le hjn, mem_inter, and_iff_left (hmin hy hjn)]
    · have hi := DomainSeq.le_of_mem_Ω hD hΩ
      rw [DomainSeq.localisedSeq_Ω_of_le hi]
      exact mem_inter.2 ⟨hΩ, hmin hy hi⟩
  · push Not at h
    refine hout.plaqDev_le_of_eqOn_plaqCells hp hpW (fun _ _ ↦ .rfl) (fun _ _ ↦ id)
      fun i hi _ b hb ↦ (Data.piecewise_apply_of_notMem hi fun hm ↦ ?_).symm
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    exact (Scales.mem_bondsMeeting.1 hm).elim (h _ h₁) (h _ h₂)

/-- **Passage to the next link** (Core, `thm:minimiser`(i), `lem:two-minimisers`(i)). On the
original support the averages recover the layer data. On a smaller sequence and support with
collar their regularity bound is `2L²B₃a` in layer units for data regular with `a`. -/
private theorem averages_at_link {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he 27}
    {D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} {W W' : Finset (Site C.size)}
    (h𝔟 : 𝔟.IsOfMinimiser K) (H : D.MinimiserHyp 𝔟.hr W 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃)
    (H' : D'.MinimiserHyp 𝔟.hr W' 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃)
    (hΩ : ∀ i, D'.Ω i ⊆ D.Ω i) (hW : W' ⊆ W)
    {V : Data G C.toScales} {F : GField G C.size} {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 𝔟.a₁v) (hb : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ 𝔟.a₁v)
    (hV : IsRegularData 𝔟.hr D W V a) (𝔱 : TransportRule G C.toScales)
    (hF : restrict W F = axialMinimiser 𝔟.hr D W 𝔟.hG 𝔱 𝔟.a₀v 𝔟.a₁v V) :
    (Data.averages 𝔟.hr F).EqOnLayers D W V ∧
      IsRegularData 𝔟.hr D' W' (Data.averages 𝔟.hr F) (2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a))) := by
  have hα := mul_nonneg K.B₃_nonneg ha
  have hreg : restrict W F ∈ regularFields D W 𝔟.hG (K.B₃ * a) := by
    exact hF.symm ▸ H.axialMinimiser_mem_regularFields 𝔱 ha ha' hV
  refine ⟨H.containsLayerBlocks.averages_eqOnLayers_of_restrict_mem ?_,
    (DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields hα hreg).isRegularData_averages
      𝔟.hr H'.two_mul_L_le hΩ hW H'.hasCollar hα (h𝔟.le_regAvgSmallConst_of_two_mul_le hb)⟩
  rw [hF]
  exact (H.isMinimal_axialMinimiser _ (hV.mono ha')).1.2

omit [NeZero N] in
/-- **Read the last layer of a link on a smaller body** (Core, `def:chain-pair`(iii),(iv)).
Off the second shrink the last layer of the original sequence survives localisation to the
larger body, so the averages of any continuation read the inner datum. -/
private theorem averages_top {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he 27}
    {D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} {W : Finset (Site C.size)} {k : ℕ}
    {V : Data G C.toScales} {F U : GField G C.size} (hL : 28 ≤ C.L)
    (hD : D.Ω (n + 1) = ∅) (hD' : ℓ.IsBodySeq X 𝔟 (k + 1) D')
    (hΩ : D'.Ω n ⊆ D.Ω n) (hW : ℓ.bodyDomain X k \ ℓ.componentInterior X 2 ⊆ W)
    (hF : (Data.averages 𝔟.hr F).EqOnLayers D' W (D.realLinkData 𝔟.hr V U))
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
    Data.averages 𝔟.hr F n b.1 b.2 = V n b.1 b.2 := by
  obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hb
  have hx' := hD'.bodyDomain_sdiff_subset_Ω hL hx
  refine (hF.layer n ℓ.ord_le b ?_ (hW hx) (hW hy)).trans (Data.piecewise_apply_of_mem ℓ.ord_le ?_)
  · simp [DomainSeq.mem_layerBonds, hx', hD'.Ω_succ]
  · simp [DomainSeq.mem_layerBonds, hΩ hx', hD]

namespace RChoice

/-- **Averages of the second centre field on the body** (Core, `lem:component-hypotheses`(ii),
`prop:chain-regular`). Starting from data regular with `a`, three passages to averages give
`(2L²B₃)³a` in layer units on the outer sequence localised to `𝖻_X`. At order `n` off the second
shrink they agree with the averages of the new background. -/
private theorem IsNewBackgroundCentre.averages_field₂ {P : OperationParams} {ρ : ℓ.RChoice}
    {hρ : ρ.TreatsSmallOld P} {hL : 28 ≤ C.L} {Kd : BackgroundFieldNumbers}
    {ε a : ℝ} {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {Z : ℓ.ChainCentre G}
    (hZ : ρ.IsNewBackgroundCentre 𝔟 hL hρ Kd ε V W₀ VΛ Vn (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) Z)
    (h𝔟 : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hX : X ∈ ρ.treated)
    (hv : ℓ.EqOffTreatedBoxes P ρ.treated V Vn) (ha : 0 ≤ a)
    (hsmall : (2 * (C.L : ℝ) ^ 2 * K.B₃) ^ 3 * a ≤ 𝔟.a₁v)
    (h : IsChainDataRegular hρ 𝔟 hL V W₀ VΛ Vn a) :
    IsRegularData 𝔟.hr (hρ.outerSeqOn 𝔟 hL (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))
      (Data.averages 𝔟.hr Z.field₂) ((2 * (C.L : ℝ) ^ 2 * K.B₃) ^ 3 * a) ∧
    ∀ b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2),
      Data.averages 𝔟.hr Z.field₂ n b.1 b.2 = Data.averages 𝔟.hr Z.base n b.1 b.2 := by
  let E := fun t : ℝ ↦ 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * t))
  have hE {t : ℝ} (ht : 0 ≤ t) : t ≤ E t := by
    apply le_trans (le_mul_of_one_le_left ht K.one_le_B₃)
    rw [show E t = (2 * (C.L : ℝ) ^ 2) * (K.B₃ * t) by unfold E; ring]
    exact le_mul_of_one_le_left (mul_nonneg K.B₃_nonneg ht)
      (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by exact_mod_cast C.L_pos)))
  have hle := hE ha
  have hle' := hE (ha.trans hle)
  have hE₃ : (2 * (C.L : ℝ) ^ 2 * K.B₃) ^ 3 * a = E (E (E a)) := by unfold E; ring
  rw [hE₃] at hsmall ⊢
  have ha₂ := (hE ((ha.trans hle).trans hle')).trans hsmall
  have ha₃ := hle'.trans ha₂
  have H := h𝔟.minimiserHyp_chainNewSeq hK hρ hL
  have H₃ := h𝔟.minimiserHyp_newSeqOn hK hρ hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 2))
  have H₂ := h𝔟.minimiserHyp_outerSeqOn hK hρ hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have H₁ := h𝔟.minimiserHyp_outerSeqOn hK hρ hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0))
  obtain ⟨hU, hU'⟩ := averages_at_link h𝔟 H H₃ DomainSeq.localisedSeq_Ω_subset
    inter_subset_right ha (hle.trans ha₃) ha₃ h.new 𝔟.𝔱 (F := Z.base)
    (by rw [hZ.restrict_base, chainNewMember, H.measurableAxialMinimiser_eq])
  have hbox {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (hρ.chainNewSeq hL).layerBonds i hi)
      (hw : b ∈ C.bondsWithin i hi (ℓ.chainNewSupport ρ.treated))
      (hn : b ∉ ℓ.chainBoxBonds P ρ.treated i hi) :
      Data.averages 𝔟.hr Z.base i b.1 b.2 = ℓ.chainBoxData P ρ.treated V VΛ i b.1 b.2 :=
    (hU.layer i hi b hb (Scales.mem_bondsWithin.1 hw).1 (Scales.mem_bondsWithin.1 hw).2).trans
      (ChainHyp.newData_eq_chainBoxData_of_notMem hv hn)
  have h₃ : IsRegularData 𝔟.hr (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated)
      (hρ.firstLink 𝔟 hL Z).data a := by
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks
      ⟨fun i hi b hb hx hy ↦ ?_⟩ H.two_mul_L_le
        (H.hasCollar.containsPlaquetteBlocks H.two_mul_L_le)).2 h.box
    simp only [AreSmallOld.firstLink, DomainSeq.realLinkData, Data.piecewise_apply_of_mem hi hb,
      hZ.boxField_eq]
    by_cases hn : b ∈ ℓ.chainBoxBonds P ρ.treated i hi
    · rw [chainBoxData, chainBoxData, Data.piecewise_apply_of_mem hi hn,
        Data.piecewise_apply_of_mem hi hn]
    · rw [chainBoxData, Data.piecewise_apply_of_notMem hi hn]
      exact hbox hb (Scales.mem_bondsWithin.2 ⟨hx, hy⟩) hn
  have hT := (hρ.isBodySeq_newSeqOn hX 𝔟 hL (k := 3) le_rfl).bodyDomain_sdiff_subset_Ω hL
  have h₃' := isRegularData_realLinkData 𝔟.eMc_le_eM hL hρ.chainNewSeq_Ω_succ
    (hT.trans (DomainSeq.localisedSeq_Ω_subset n)) (h₃.mono hle) rfl
    H₃.two_mul_L_le H₃.hasCollar hU' (fun b hb ↦ Data.piecewise_apply_of_notMem ℓ.ord_le
      (hρ.notMem_chainBoxBonds_of_mem_bodyDomain_sdiff hX (by decide : 2 ≤ 3) hb))
  obtain ⟨hF₃, hF₃'⟩ := averages_at_link h𝔟 H₃ H₂
    (AreSmallOld.outerSeqOn_Ω_subset_newSeqOn_Ω (bodyDomain_mono (by decide : 1 ≤ 2)))
    (inter_subset_inter (bodyDomain_mono (by decide : 1 ≤ 2))
      (inter_subset_right.trans subset_union_left)) (ha.trans hle) ha₃ ha₂ h₃'
    (.mean _ 𝔟.hr 𝔟.hG) (F := Z.field₃) (by rw [hZ.field₃_eq, restrict_extend]; rfl)
  -- The cut data on the outer part agree with the inner data of the second link.
  obtain ⟨S, hS⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  have Ho := h𝔟.minimiserHyp hK le_rfl _ (hρ.chainOuterInterSupport hL 𝔟.M₁_le
    𝔟.eMc_add_two_le (h𝔟.M₁_eq.symm ▸ K.M₁_pos) h𝔟.eM₁_le_eM h𝔟.R₂_mul_M₁_le S)
  have h₂ : IsRegularData 𝔟.hr outerSeq[hρ, hL, 𝔟] (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)
      (hρ.secondLink 𝔟 hL Z).data a := by
    have hcut : IsRegularData 𝔟.hr outerSeq[hρ, hL, 𝔟]
        (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) (ℓ.chainCutData P ρ.treated V W₀) a :=
      h.cut.of_forall_mem_Ω_iff
        (fun j _ hx ↦ hρ.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL _ _ (mem_inter.1 hx).1 j)
        inter_subset_right
    have hcollar : outerSeq[hρ, hL, 𝔟].HasCollar (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) :=
      hS ▸ (show outerSeq[hρ, hL, 𝔟].HasCollar (ℓ.chainOuterRegion P ρ.treated ∩ S.sites)
        from Ho.hasCollar)
    refine (Data.EqOnLayers.isRegularData_iff_of_containsPlaquetteBlocks
      ⟨fun i hi b hb hx hy ↦ ?_⟩ Ho.two_mul_L_le
        (hcollar.containsPlaquetteBlocks Ho.two_mul_L_le)).2 hcut
    simp only [AreSmallOld.secondLink, DomainSeq.realLinkData, Data.piecewise_apply_of_mem hi hb,
      hZ.cutReference_eq, chainCutData]
    simp only [Data.piecewise_eq_layerValues]
    refine LayerValues.piecewise_apply_congr hi fun h₁ ↦
      LayerValues.piecewise_apply_congr hi fun h₂ ↦ ?_
    have hbW : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus) :=
      Scales.mem_bondsWithin.2 ⟨hx, hy⟩
    have hΛ := AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq _ _ hb
      (Scales.bondsWithin_mono inter_subset_left hbW) h₁ h₂
    exact (hbox (hρ.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL _ _ hb hΛ)
      (Scales.bondsWithin_mono (inter_subset_right.trans subset_union_left) hbW) h₁).trans
      (chainBoxData_of_notMem hi hΛ)
  have hcut {k : ℕ} (hk : k ≤ 3) {b : Fin 4 × Site (C.cellNum n)}
      (hb : b ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X k \ ℓ.componentInterior X 2)) :
      ℓ.chainCutData P ρ.treated (Data.averages 𝔟.hr Z.base) Z.cutReference n b.1 b.2 =
        Data.averages 𝔟.hr Z.base n b.1 b.2 := by
    rw [chainCutData, Data.piecewise_apply_of_notMem ℓ.ord_le
      (hρ.notMem_chainBoxBonds_of_mem_bodyDomain_sdiff hX hk hb),
      Data.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ (mem_chainCutTrivialBonds.1 h).1.false]
  have hT' := (hρ.isBodySeq_outerSeqOn hX 𝔟 hL (k := 2) (by decide)).bodyDomain_sdiff_subset_Ω hL
  have h₀ := hρ.chainOuterSeq_Ω_succ (hL := hL) 𝔟.M₁_le 𝔟.eMc_add_two_le
  have h₂' := isRegularData_realLinkData le_rfl hL h₀
    (hT'.trans (DomainSeq.localisedSeq_Ω_subset n)) (h₂.mono (hle.trans hle')) rfl
    H₂.two_mul_L_le H₂.hasCollar hF₃' fun b hb ↦ by
      have hb' := averages_top hL hρ.chainNewSeq_Ω_succ
        (hρ.isBodySeq_newSeqOn hX 𝔟 hL (k := 2) (by decide)) (DomainSeq.localisedSeq_Ω_subset n)
        (sdiff_subset.trans (subset_inter (bodyDomain_mono (by decide : 1 ≤ 2))
          (hρ.bodyDomain_subset_chainNewSupport hX (by decide : 1 ≤ 3)))) hF₃ hb
      exact (hcut (by decide : 1 ≤ 3) hb).trans (hb'.trans
        (Data.piecewise_apply_of_notMem ℓ.ord_le
          (hρ.notMem_chainBoxBonds_of_mem_bodyDomain_sdiff hX (by decide : 1 ≤ 3) hb))).symm
  obtain ⟨hF₂, hF₂'⟩ := averages_at_link h𝔟 H₂ H₁
    (DomainSeq.localisedSeq_Ω_mono (fun _ ↦ subset_rfl) (bodyDomain_mono (Nat.zero_le 1)))
    (inter_subset_inter (bodyDomain_mono (Nat.zero_le 1)) subset_rfl)
    ((ha.trans hle).trans hle') ha₂ hsmall h₂' (.mean _ 𝔟.hr 𝔟.hG) (F := Z.field₂)
    (by rw [hZ.field₂_eq, restrict_extend]; rfl)
  refine ⟨hF₂', fun b hb ↦ ?_⟩
  exact (averages_top hL h₀ (hρ.isBodySeq_outerSeqOn hX 𝔟 hL (k := 1) (by decide))
    (DomainSeq.localisedSeq_Ω_subset n) (hρ.bodyDomain_sdiff_subset_secondSupport hX
      (Nat.zero_le 1) (by decide)) hF₂ hb).trans (hcut (Nat.zero_le 3) hb)

/-- **The third data at the base of the Wilson tail** (Core, `lem:component-hypotheses`(ii),
`lem:wilson-configurations`, `lem:wilson-tail-complex`). There are `Λ ≥ 2` and `c > 0` depending
only on `G`, the log radius, `L` and the minimiser constant `B₃`. If `Λa_⋆ ≤ min(c,a₁ᵛ)`, the
data of `c₁` are regular with `Λa_⋆` on `𝖻_X ∩ W⁺`, the support of `c₁`, for the layers of the
label localised to `𝖻_X`, at the centre of the chain over any continuation of the new background.
The label contributes `2a_⋆`. The other part costs `2(2L²B₃)³a_⋆` times the constant of
`exists_isRegularData_labelSeqOn_bodyDomain`. This keeps the layer factor `L²` in the plaquette
estimate. -/
theorem IsChainRegularTerm.exists_isRegularData_bodyCentre {r : ℝ} {L : ℕ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) {B : ℝ} (hB : 1 ≤ B) :
    ∃ Λ c : ℝ, 2 ≤ Λ ∧ 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.cubeTest.r = r → ∀ {K : MinimiserConstants G 𝔫.cubeTest.r C.L},
      K.B₃ = B → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
        {hρ : ρ.TreatsSmallOld P.toOperationParams} {hL : 28 ≤ C.L}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {s B₃ ϑ εp εb α ε₁ α₀ c₉ B₈ ε εs : ℝ} {Kd : BackgroundFieldNumbers}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt Vn : GField G (C.cellNum n)}
        {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      Λ * P.aStar ≤ min c 𝔫.cubeTest.a₁v →
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α (2 * P.aStar) z Vt V K Kd ε₁ α₀ Θ v W₀ →
      ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ ρ.treated} {U : GField G C.size}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
      hρ.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U →
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd εs
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v)
        W₀ (ρ.boxesBackground 𝔫 R s P Vt) Vn (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2)
        (𝒵.chainAt (f X)) →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
        (AreSmallOld.bodyCentre ρ.treated 𝔫 X 𝒵 f).data (Λ * P.aStar) := by
  obtain ⟨c, Cr, hc, hCr, H⟩ := exists_isRegularData_labelSeqOn_bodyDomain hr hG L
  let Λ := Cr * (2 * (L : ℝ) ^ 2 * B) ^ 3 * 2
  have hΛ : 2 ≤ Λ := by
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact le_mul_of_one_le_left (by norm_num) (one_le_mul_of_one_le_of_one_le hCr
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hL')) hB)))
  refine ⟨Λ, c, hΛ, hc, ?_⟩
  intro C hCL 𝔫 hrr K hB' hK n ℓ P ρ hρ hL' R s B₃ ϑ εp εb α ε₁ α₀ c₉ B₈ ε εs Kd z Vt Vn V W₀
    v Θ ha Hreg hVn X hX U 𝒵 f h hZ
  have hI := (Hreg.chainInvariantHyp Vn hVn).gauge v Hreg.isGaugeOfBoxes.eq_one_of_notMem
  have hpos := P.aStar_pos
  set d := (2 * (C.L : ℝ) ^ 2 * K.B₃) ^ 3 * (2 * P.aStar)
  have hd : 0 ≤ d := by have := K.B₃_nonneg; positivity
  have he : Cr * d = Λ * P.aStar := by unfold d Λ; rw [hB', hCL]; ring
  have hsmall := (le_mul_of_one_le_left hd hCr).trans (he.le.trans ha)
  obtain ⟨h₂, htop⟩ := hZ.averages_field₂ hI.isOfMinimiser hK hX hI.newField_eq (by positivity)
    (hsmall.trans (min_le_right _ _)) (Hreg.isChainDataRegular Vn hVn)
  have hlabel := h.label.isRegularCentre.isRegularData 0 (hρ X hX).oldOrder_lt.le
  rw [(hρ X hX).stageLocalSeq_zero hL' 𝔫] at hlabel
  have hagree := h.wilsonTailDataAgree (R X) s
  refine H hCL hrr hI.isOfMinimiser hK hρ hL' hX hd (hsmall.trans (min_le_left _ _)) he.le
    (hlabel.mono (mul_le_mul_of_nonneg_right hΛ hpos.le)) h₂ ?_ ?_
  · intro i hi b hb hbI
    have hb' := DomainSeq.mem_layerBonds_of_localisedSeq (ℓ.Ω_of_lt _ n.lt_succ_self) hb
      (Scales.bondsWithin_mono ((componentInterior_subset_minimalDomain hL'
        𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le le_rfl).trans
          (minimalDomain_mono unionSites_subset_bodyDomain n)) hbI)
    exact (hagree.chain i hi b hb' (Scales.bondsWithin_mono
      ((componentInterior_subset X).trans unionSites_subset_bodyDomain) hbI)).trans
        (ite_eq_left hbI)
  · intro i hi b _ hbY hbI
    suffices (AreSmallOld.bodyCentre ρ.treated 𝔫 X 𝒵 f).data i b.1 b.2 =
        Data.averages 𝔫.cubeTest.hr (𝒵.chainAt (f X)).field₂ i b.1 b.2 by
      rw [bondDeviation_congr this rfl]
      exact (bondDeviation_self _ _).le.trans zero_le
    by_cases hb : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · have hbT : b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2) := by
        rw [Scales.mem_bondsMeeting, not_or] at hbI
        obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbY
        exact Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hx, hbI.1⟩, mem_sdiff.2 ⟨hy, hbI.2⟩⟩
      obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω (ℓ.Ω_of_lt _ n.lt_succ_self)
        ((hρ X hX).bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)) hb hbT
      refine (hagree.body_top hL' b hb hbY hbI).trans ((htop b hbT).trans ?_).symm
      exact congrArg (fun F ↦ Data.averages 𝔫.cubeTest.hr F i b.1 b.2) h.chain_base
    · exact Data.piecewise_apply_of_notMem hi hb

end RChoice

end CoreLean.WilsonLoop.Label
