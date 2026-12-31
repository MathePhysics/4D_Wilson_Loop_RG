module

public import CoreLean.WilsonLoop.Core.RegularFieldCentre

/-!
# The first two links at a regular gauge field

Core, `def:chain-base`(i), `prop:first-configuration`, `prop:second-configuration`: the hypotheses of the first two configurations on the reference field, for a chain which is centred at a gauge field in the axial gauge of the new sequence, regular on the domains of the two links. The gauge field need not be critical.

* `MinimiserConstants.exists_isFirstCentre`, `MinimiserConstants.exists_isSecondCentre`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceAverages RetainedGauge Label Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {cR CR : ℝ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {ν : FlowNumbers} {Y : Finset (C.pi n ℓ.ord_le).Idx}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Z : ℓ.ChainCentre G} {ε α : ℝ} {T : Finset (Site C.size)}

namespace MinimiserConstants

/-- **The hypotheses of `prop:first-configuration` on the reference field** (Core, `def:chain-base`(i)): let the gauge field of the centre be regular with the constant `α` on a set which contains the domain `Y₃^∼` of the first link, and in the axial gauge of the new sequence. Then the restriction of the gauge field is a
reference field with the constant `C_Rα`, and its averages have a centre with the numbers of the flow. -/
theorem exists_isFirstCentre (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hR : K.IsLocalReferenceConstants hG eMc cR CR) (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hn : 1 ≤ n) (hY : Y.Nonempty)
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hνr : ν.radius ≤ Kd.Cd * ε) (hνb : ν.bound = Kd.B₆) (hα : 0 ≤ α) (hαR : α ≤ cR) (hc : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r C.L) (hαε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ ε)
    (hT : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X ⊆ T) (hreg : SupportField.restrict T Z.base ∈ regularFields (h𝒳.chainNewSeq hL) T hG α)
    (hax : ∀ x ∈ (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, ∀ m < (h𝒳.chainNewSeq hL).toDomSeq.sc x, (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep 𝔫.cubeTest.hr
      ((SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base).extend 1) m x = 1)
    (hdata : IsRegularData 𝔫.cubeTest.hr (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data ε)
    (hcen : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).data (h𝒳.firstLink 𝔫.toBoundaryParams hL Z))
    (hbox : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, Z.boxField.toConfig b.1 b.2 = ℓ.boxPairBackgroundAt P X 𝔫 (R X) s (z X) (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig b.1 b.2) :
    ∃ Zr : MinimiserCentre G C.toScales,
      IsRegularData 𝔫.cubeTest.hr (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D' (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y Zr.data ε ∧
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε Zr.data Zr ∧
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z (CR * α) := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hO : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hM₁ : 0 < 𝔫.toBoundaryParams.M₁ := hO.M₁_eq.symm ▸ K.M₁_pos
  have hsupp : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsSupport K.eM₁ (hO.eM₁_le_eM.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))) K.R₂ :=
    isSupport_firstSetting (h𝒳 := h𝒳) (hL := hL) (Y := Y) (𝔟 := 𝔫.toBoundaryParams) hM₁ hO.eM₁_le_eM hO.R₂_mul_M₁_le
  have href : (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsRefinement K.M₁ n (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) :=
    hO.M₁_eq ▸ isRefinement_firstSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) (CubeGrid.unionSites_mem_nonemptyUnions hY)
  have hregX : SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base ∈
      regularFields (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X hG α := SupportField.restrict_mem_regularFields_of_subset hT hreg
  have hfit : K.Fits (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D' := K.fits_of_le (hL := rfl) (heMc := 𝔫.cubeTest.heMc) (hMc := hO.R₂_mul_M₁_le) (hR := by norm_num) (hle := le_rfl) _
  obtain ⟨Zr, h₁, h₂, h₃⟩ := LocalisedSetting.exists_isReferenceCentre_of_mem_regularFields (𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) hS hK rfl hsupp.toSupport rfl hfit hMc le_rfl hν₀ hν₁ hε hCd' hνr hνb hα hc hαε hregX
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen
  have hlink := DomainSeq.IsCentreAt.isRegularCentre (D := (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D') (W := hsupp.toSupport) hcen hS hK hfit hMc le_rfl hε hCd' hdata
  refine ⟨Zr, h₁, by rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq]; exact h₂, ?_⟩
  exact {
    nonneg := mul_nonneg hR.nonneg hα
    isReferenceField := hR.isReferenceField_restrict rfl (𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) 𝔫.toBoundaryParams.eMc_le_eM le_rfl ℓ.ord_le hn 𝔫.toBoundaryParams.eMc_add_two_le href ⟨_, hsupp⟩ hT
      (fun _ _ _ ↦ inter_subset_left) hα hαR hreg
    chainStep_eq_one := hax
    isReferenceCentre := h₃
    isRegularCentre := by
      rw [hν₀, hν₁]
      exact hlink
    radius_le := hνr.trans_eq hcen.radius_eq.symm
    bound_eq := hcen.bound_eq.trans hνb.symm
    boxField_eq := hbox }

omit [NeZero N] [CompactSpace G.carrier] in
/-- The support of the second link is that of the second configuration in `W'`. -/
private theorem secondSetting_Y_eq (𝔟 : BoundaryParams C G) : (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y = (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) := by
  change ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.chainNbhd P.toOperationParams 𝒳 2) ∩ ℓ.linkSupport = _
  ext x
  simp only [Label.chainOuterRegion, mem_inter, mem_sdiff, mem_compl, and_assoc]

/-- **The hypotheses of `prop:second-configuration` on the reference field** (Core, `def:chain-base`(i), (ii)), as in `exists_isFirstCentre`; the gauges of the boxes in which the field is small are given. -/
theorem exists_isSecondCentre (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hR : K.IsLocalReferenceConstants hG eMc cR CR) (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY : ℓ.IsConfigDomain 𝒳 Y) (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) (hνr : ν.radius ≤ Kd.Cd * ε) (hνb : ν.bound = Kd.B₆) (hα : 0 ≤ α) (hαR : α ≤ cR) (hc : (C.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r C.L)
    (hαε : 2 * ((C.L : ℝ) ^ 2 * α) ≤ ε) (hT : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X ⊆ T) (hreg : SupportField.restrict T Z.base ∈ regularFields (h𝒳.chainNewSeq hL) T hG α) {tΛ : ℝ}
    (hframe : ∀ X ∈ 𝒳, X ⊆ Y → ∃ v A, IsBoxFrame C.toScales G n ((1 + ν.βd) / 2) tΛ (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A)
    (hdata : IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε)
    (hcen : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
      (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z))
    (hbox : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, Z.cutReference.toComplex n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig n b.1 b.2) :
    ∃ Zr : MinimiserCentre G C.toScales,
      IsRegularData 𝔫.cubeTest.hr (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D' (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y Zr.data ε ∧
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D'.IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε Zr.data Zr ∧
      h𝒳.IsSecondCentre hL 𝔫 R s ν Y z Zr Z (CR * α) tΛ := by
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hO : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hM₁ : 0 < 𝔫.toBoundaryParams.M₁ := hO.M₁_eq.symm ▸ K.M₁_pos
  have hsupp : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsSupport K.eM₁ (hO.eM₁_le_eM.trans (C.eM_le_mT.trans (Nat.le_add_right _ _))) K.R₂ :=
    isSupport_outerSetting (isHoleRefinement_secondSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) h1 hn hY.nonempty hY.subset_of_nonempty_inter) hM₁ hO.eM₁_le_eM hO.R₂_mul_M₁_le
  have href : (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsRefinement K.M₁ n (C.pi n ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites Y) :=
    hO.M₁_eq ▸ isRefinement_secondSetting (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) h1 hn hY.nonempty hY.subset_of_nonempty_inter
  have hregX : SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base ∈
      regularFields (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X hG α :=
    restrict_mem_regularFields_of_inter_subset hT (fun j ↦ inter_subset_left.trans (chainOldΩ_subset_chainNewΩ j)) hreg
  have hfit : K.Fits (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D' := K.fits_of_le (hL := rfl) (heMc := 𝔫.cubeTest.heMc) (hMc := hO.R₂_mul_M₁_le) (hR := by norm_num) (hle := le_rfl) _
  obtain ⟨Zr, h₁, h₂, h₃⟩ := LocalisedSetting.exists_isReferenceCentre_of_mem_regularFields (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) hS hK rfl hsupp.toSupport rfl hfit hMc le_rfl hν₀ hν₁ hε hCd' hνr hνb hα hc hαε hregX
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq, ← secondSetting_Y_eq (h𝒳 := h𝒳) (hL := hL) (Y := Y) 𝔫.toBoundaryParams] at hcen
  rw [← secondSetting_Y_eq (h𝒳 := h𝒳) (hL := hL) (Y := Y) 𝔫.toBoundaryParams] at hdata
  have hlink := DomainSeq.IsCentreAt.isRegularCentre (D := (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).D') (W := hsupp.toSupport) hcen hS hK hfit hMc le_rfl hε hCd' hdata
  refine ⟨Zr, h₁, by rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq]; exact h₂, ?_⟩
  exact {
    isReferenceField := hR.isReferenceField_restrict rfl (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)) 𝔫.toBoundaryParams.eMc_le_eM le_rfl ℓ.ord_le (h1.trans hn.le) 𝔫.toBoundaryParams.eMc_add_two_le href ⟨_, hsupp⟩ hT
      (fun i _ _ ↦ inter_subset_left.trans (chainOldΩ_subset_chainNewΩ i)) hα hαR hreg
    isReferenceCentre := h₃
    exists_isBoxFrame := hframe
    isRegularCentre := by
      rw [hν₀, hν₁]
      exact hlink
    cutReference_eq := hbox }

end MinimiserConstants

end CoreLean.WilsonLoop

end
