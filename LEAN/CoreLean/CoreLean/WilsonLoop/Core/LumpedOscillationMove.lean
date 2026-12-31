module

public import CoreLean.WilsonLoop.Core.ThirdInsideConfig
public import CoreLean.WilsonLoop.Core.OldRegionLabelAction
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict

/-!
# The third configuration over the real point

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (4), `prop:third-inside` and Step 1 of
`prop:wilson-local-complex`. Use the chain at the real point as centre. On the
full domain of the link the estimate outside the old region need only be the
radius of the centre, since its contribution has exponential decay.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label GaugeGroup

namespace LumpedOscillation

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {Y : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}

/-- The rows at the bonds starting in `W_h^{∼3}`. A bond meeting `W_h^{∼1}`
reads the same field twice. Otherwise it belongs to layer `h` of stage zero,
so the estimate on the bonds meeting the box gains the factor `L⁻ᴺ`.
The data estimate is the conclusion of `exists_labelDataFamily_eq` at stage zero. -/
theorem norm_centredRows_near_old (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y)
    {t d K : ℝ}
    (hdata : ∀ i (hi : i ≤ C.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi,
      i < P.baseOrder C n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
      ∃ B : Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ K * (t * (C.spacing i / C.spacing n) + d) ∧
        A.labelData X i b.1 b.2 = expU (Complex.I • B) * (Z.labelData X).toComplex i b.1 b.2)
    (hb : 0 ≤ K * (t * ((C.L : ℝ) ^ P.depth)⁻¹ + d))
    (hb' : K * (t * ((C.L : ℝ) ^ P.depth)⁻¹ + d) < Real.log 2)
    (W : Finset (Site C.size)) (H : Form1 N C.size) (U : Config N C.size)
    (c : LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).toSeqDom)
    (hc : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).lbondCentre c ∈ ℓ.oldNbhd X (P.oldOrder n) 3) :
    ‖(ℓ.labelSeqOn 𝔫.toBoundaryParams Y).centredRows W (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y Z)
      (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y) H U) c‖ ≤
      K * (t * ((C.L : ℝ) ^ P.depth)⁻¹ + d) := by
  let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y
  let b := (c.1.2.2, D.lbondSite c)
  have hx := h𝒳 X hX
  have hb₃ : b ∈ C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 3) :=
    Scales.mem_bondsMeeting.2 (.inl hc)
  have hlabel := hx.mem_layerBonds_of_labelSeqOn hL hXY (D.mem_layerBonds_lbondSite c) hb₃
  have hle : c.scale ≤ P.oldOrder n + 1 := by
    by_contra! h
    exact hx.notMem_Ω_of_mem_oldNbhd_three hc (ℓ.toDomainSeq.Ω_anti (show P.oldOrder n + 1 ≤ c.scale - 1 by omega)
      (ℓ.toDomainSeq.bondCells_subset_Ω_pred C.two_mul_L_le_mul_pow_eM c.2.1 hlabel
        (C.centre_mem_bondCells_left c.2.1 b)))
  have hI : b ∈ C.bondsWithin c.scale c.2.1 (ℓ.componentInterior X) :=
    Scales.bondsWithin_mono (hx.oldNbhd_subset_componentInterior le_rfl hx.oldOrder_lt
      (by norm_num)) (bondsMeeting_oldNbhd_subset_bondsWithin c.2.1 hle 3 hb₃)
  let Z₁ := ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y Z
  let V := ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y) H U
  let V' := ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi W) V Z₁.data.toComplex
  change ‖layerRows (V'.toLayer D) (Z₁.data.toLayer D) c‖ ≤ _
  by_cases hW : b ∈ C.bondsWithin c.scale c.2.1 W
  · have hreal : Z₁.data.toLayer D c =
        (Z.realLabelData P.toOperationParams 𝒳 𝔫.toBoundaryParams.hr Y).toComplex c.scale b.1 b.2 :=
      congrArg Subtype.val (Data.piecewise_apply_of_mem c.2.1 hlabel)
    have hpair : V'.toLayer D c = Z.pairLabelData P.toOperationParams 𝒳 A Y c.scale b.1 b.2 :=
      (ComplexData.piecewise_apply_of_mem (B := fun i hi ↦ C.bondsWithin i hi W)
        (W := V) (W' := Z₁.data.toComplex) c.2.1 hW).trans (DomainSeq.linkData_of_mem c.2.1 hlabel)
    rw [Data.toComplex_apply, ChainCentre.realLabelData] at hreal
    rw [ChainCentre.pairLabelData] at hpair
    by_cases hF : b ∈ C.bondsMeeting c.scale c.2.1 (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y) 1)
    · rw [gluedLabelData_of_mem_chainNbhd hF] at hreal hpair
      rw [layerRows, hreal, hpair, Data.toComplex_apply, mul_inv_cancel, Average.logU_one,
        smul_zero, norm_zero]
      exact hb
    have hX' : X ∈ ℓ.componentsIn 𝒳 Y := mem_componentsIn.2 ⟨hX, hXY⟩
    rw [h𝒳.gluedLabelData_of_mem_componentInterior hX' hF hI] at hreal hpair
    have hs := hx.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hlabel hI
    have h₁ : b ∉ C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) :=
      fun h ↦ hF (Scales.bondsMeeting_mono (fun _ hx ↦ mem_chainNbhd.2 ⟨X, hX', hx⟩) h)
    have he := hx.eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero hL 𝔫 hs
      (oldNbhd_mono (by norm_num) hc) h₁
    obtain ⟨B, hB, hB'⟩ := hdata _ c.2.1 b hs (he.trans_lt hx.isActive.oldOrder_lt_baseOrder)
      (Scales.bondsMeeting_mono hx.oldNbhd_oldOrder_three_subset_treatedBox hb₃)
    change ‖B‖ ≤ K * (t * (C.spacing c.scale / C.spacing n) + d) at hB
    rw [he, hx.spacing_oldOrder_div] at hB
    have e : V'.toLayer D c = expU (Complex.I • B) * Z₁.data.toLayer D c := by
      rw [hpair, hreal]
      exact hB'
    exact (congrArg norm (layerRows_eq_of_eq_expU_mul (hB.trans_lt hb') e)).trans_le hB
  · have e : V'.toLayer D c = Z₁.data.toLayer D c :=
      ComplexData.piecewise_apply_of_notMem (B := fun i hi ↦ C.bondsWithin i hi W) c.2.1 hW
    rwa [layerRows, e, mul_inv_cancel, Average.logU_one, smul_zero, norm_zero]

/-- Compare the third configuration with the one over the real point on the
support of the link. The comparison field and the gauge transformation have
the factor `oldLayerDecay` throughout `Y_h^-`. The derivatives use the
restriction of the real configuration continued by one, as in `prop:third-inside`. -/
theorem exists_move_at_real_point [NeZero N] [ConnectedSpace G.carrier]
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ κ A₀ ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A₀ ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄
        ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        ⦃Y₁ Y₂ Y₃ : Finset (Site C.size)⦄, (C.pi n ℓ.ord_le).IsUnion Y₁ →
      ∀ ⦃X⦄ (hX : X ∈ 𝒳), (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      h𝒳.IsChainCentre 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z →
      let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁
      let S := Y₁ ∩ ℓ.linkSupport
      let Z₁ := ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z
      IsRegularData 𝔫.cubeTest.hr D S Z₁.data ε →
      D.IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG S 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε Z₁.data Z₁ →
      ∀ ⦃A : ℓ.ChainArguments N⦄, D.IsCentredMinimiserDefined 𝔫.cubeTest.hG S 𝔫.cubeTest.a₀v Z₁
        (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y₁) A.form₁
          (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z A)) →
      ∀ t d B : ℝ, (∀ i (hi : i ≤ C.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi,
        i < P.baseOrder C n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
        ∃ T : Matrix (Fin N) (Fin N) ℂ, ‖T‖ ≤ B * (t * (C.spacing i / C.spacing n) + d) ∧
          A.labelData X i b.1 b.2 = expU (Complex.I • T) * (Z.labelData X).toComplex i b.1 b.2) →
      let b := B * (t * ((C.L : ℝ) ^ P.depth)⁻¹ + d)
      0 ≤ b → b < Real.log 2 →
      let c₁ := h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z
      ∃ H w, IsFormMove G S (C.spacing 0) (c₁ Z.arguments) H w (c₁ A) ∧
        ∀ x ∈ ℓ.thirdInsideSites P.toOperationParams X 8,
          let l := D.toDomSeq.sc x
          let v := A₀ * ((b + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) *
            (Kd.Cd * ε)) * oldLayerDecay C.L (P.oldOrder n) l)
          comparisonFieldSize ((SupportField.restrict S Z.field₁).extend 1) H (C.spacing l) x ≤ v ∧
            ‖(w x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ v := by
  obtain ⟨κ, A₀, ϱ, c₀, hκ, hA, hc, H⟩ := hS.exists_move_thirdConfig hK
  refine ⟨κ, A₀, ϱ, c₀, hκ, hA, hc, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY X hX hXY Z ε hε hεc hz
    D S Z₁ hreg hcen A hdef t d B hdata b hb hb' c₁
  obtain ⟨J, w, hw, hdec⟩ := H hMc hϱ hL h𝔫 h𝒳 hY hX hXY hε hεc hreg hcen hdef hb
    (norm_centredRows_near_old h𝒳 hL 𝔫 hX hXY hdata hb hb' _ _ _)
  refine ⟨J, w, hw.congr ?_ (fun _ _ ↦ rfl), hdec⟩
  unfold c₁
  rw [AreSmallOld.thirdConfig_centre hz]
  exact SupportField.eqOnBondsIn_toConfig_extend_restrict S Z.field₁ 1

end LumpedOscillation

end CoreLean.WilsonLoop

end
