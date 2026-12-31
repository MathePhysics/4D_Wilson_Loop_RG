module

public import CoreLean.WilsonLoop.Core.AxialTransformUnique
public import CoreLean.WilsonLoop.Core.FlowBaseFamily
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily

/-!
# The transformation of the base of a flow is a function of its form

Core, `lem:frame-base`(ii), `lem:reference-field`(ii), `def:chain-base`(iii): the base `W₀ = e^{ia₀𝐒₀}U = U_{Y'}(𝖵_{W₀})^{g₀}` and the reference field `U` are given in the axial gauge of the determining set, and `g₀` is `1` there.  So `g₀⁻¹` is the transformation of the small move `W₀` of `U` into the axial gauge, which `def:gauged-move` gives explicitly by the form `𝐒₀`.  It is holomorphic in `𝐒₀`.

## Main statements

* `LocalisedSetting.exists_gauge_eq_moveGauge`: **the formula for `g₀`**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational RetainedAdmissiblePair PairConcrete LatticePaths AverageHolo RelativeAverage RetainedGaugedBound SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The transformation of the base of `lem:collar-flow` is a function of its form** (Core, `lem:frame-base`(ii)): there is `c > 0`, depending on `G`, `r` and `L` only, such that under the hypotheses of `exists_norm_gauge_sub_one_le` the transformation is `g₀(x) = w(x)⁻¹w(c(x))` on `Y'`, for the transformation `w` of the gauged move `𝒢(𝐒₀; U)` of the localised sequence and the
point `c(x)` of the determining set whose block contains `x`. -/
theorem exists_gauge_eq_moveGauge (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
      (ν : FlowNumbers) (B₃ : ℝ),
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v →
      ν.a₀v ≤ c → ∀ (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (t τ₀ : ℝ)
      (B : FlowBase N S), IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
        (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c →
      𝔖.IsFlowBase hG ν U Z τ₀ B → τ₀ ≤ c → ∀ x ∈ 𝔖.Y,
        B.gauge x = (𝔖.D'.moveGauge B.form (U.extend 1).toConfig x)⁻¹ * 𝔖.D'.moveGauge B.form (U.extend 1).toConfig (bc 𝔖.D'.toDomSeq x) := by
  obtain ⟨ρ₁, K, hρ₁, hK, h⟩ := DomainSeq.exists_axialOnBlock_gaugedMove_and_norm_le G L
  obtain ⟨ρ₂, hρ₂, h₂⟩ := DomainSeq.exists_moveChartAt G L
  obtain ⟨ρ, hρ, hρ₁', hρ₂'⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ := ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, min_le_left _ _, min_le_right _ _⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  refine ⟨min ρ (regAvgSmallConst G r L), lt_min hρ (regAvgSmallConst_pos G hr.pos hL), ?_⟩
  intro S hS e e' he he' R R' _ 𝔖 ν B₃ H hW ha₀ ha U Z t τ₀ B hU ht htc hax hZ hB₆ hBρ hB hτ x hx
  subst hS
  rw [le_min_iff] at ha htc hBρ hτ
  have hΩ := hW.Ω_one_subset
  have hYX := 𝔖.Y_subset_X
  set p := determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0) with hp_def
  obtain ⟨hs, hxp⟩ := 𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0))
  set T := (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p) with hT
  have hsc (z) (hz : z ∈ T) : 𝔖.D'.toDomSeq.sc z = p.val.1 :=
    (𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p ((𝔖.D'.ef_mem_Δy_iff p).2 hz)).1
  have hTΩ (z) (hz : z ∈ T) : z ∈ 𝔖.D'.Ω p.val.1 :=
    𝔖.D'.mem_toDomSeq_Ω.1 (hsc z hz ▸ 𝔖.D'.toDomSeq.mem_sc z)
  have hTY : T ⊆ 𝔖.Y := by
    have key : ∀ i (hi : i ≤ S.k), i = p.val.1 →
        (S.cells i hi).sites ((S.cells i hi).cubeOf x) = T := by
      rintro i hi rfl
      rw [CubeGrid.mem_sites.1 hxp]
    exact (key _ (𝔖.D'.toDomSeq.sc_le x) hs).symm.subset.trans
      (DomainSeq.isBlockUnion_of_Ω_one_subset hΩ x hx)
  -- the point of the determining set
  have hbc : bc 𝔖.D'.toDomSeq x ∈ T := by
    rw [bc, 𝔖.D'.toDomSeq_L, hs, ← S.centre_cubeOf_cells _ p.2.1, CubeGrid.mem_sites.1 hxp]
    exact CubeGrid.mem_sites.2 (CubeGrid.cubeOf_centre _)
  -- the bounds on the block
  have hUp (q) (hq : q ∈ plaquettesIn T) :
      (plaqDev (U.extend 1) q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2 := by
    have hq' := (mem_plaquettesIn.1 hq).2
    refine (hU.plaqDev_le ht p.2.1 (hq'.trans fun z hz ↦ mem_inter.2
      ⟨hYX (hTY hz), ?_⟩)).trans (mul_le_mul_of_nonneg_right htc.1 (sq_nonneg _))
    exact hTΩ z hz
  have hZp := hW.plaqDev_le_of_mem_regularFields (hZ.restrict_field ▸
    (H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hZ.isRegularData).1.1) p.2.1 hxp hs
  -- the reference field is in the axial gauge of the localised sequence
  have hUax : AxialOnBlock 𝔖.D'.toSeqDom p ((U.extend 1).toConfig.cast 𝔖.D'.size_eq_N0) := by
    have hch : 𝔖.D'.MeanChains hr (U.extend 1) := DomainSeq.meanChains_of_plaqDev_le ht htc.2
      fun i hi hik ↦ hU.hasSmallPlaquettes ht hΩ hi hik
    exact (hch.isAxialGauge_iff_axialOnBlock (hG := hG)).1 (𝔖.isAxialGauge_of_chainStep hΩ hax) p
  -- the minimiser at the data of the base is in the axial gauge
  have hdef := hB.isDefined
  have hMax := (h rfl 𝔖.D' Z.field _ _ (mul_nonneg hB₆ ((norm_nonneg _).trans
    hdef.layerRows_mem.2)) (hBρ.1.trans hρ₁') p (fun q hq ↦ (hZp q hq).trans (by gcongr; exact ha.1.trans hρ₁'))
    (fun b hb ↦ ⟨hdef.isSupportBackgroundBase.complexAxialForm_mem_lieC hdef.layerRows_mem _ _,
      hdef.isSupportBackgroundBase.mul_norm_complexAxialForm_le hdef.layerRows_mem
        (mul_le_mul_of_nonneg_left hdef.layerRows_mem.2 hB₆)
        (𝔖.D'.spacing_le_vectorBlockSpacing p.2.1
          (by simpa using hTΩ _ (mem_bondsIn.1 hb).1)) _⟩)
    (hZ.toIsRegularCentre.axialOnBlock H hΩ ha₀ ha.2 hTY)).1
  -- the base is a small move of the reference field
  have hS := hB.isBaseRep
  have hτ₀ : 0 ≤ τ₀ := (unitNorm_nonneg (S.spacing_pos _).le).trans (hS.unitNorm_le x hx)
  have hform : ∀ b ∈ bondsIn T, B.form b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖B.form b.1 b.2‖ ≤ τ₀ := fun b hb ↦ by
    have hbY := hTY (mem_bondsIn.1 hb).1
    refine ⟨hS.form_mem b (bondsIn_mono (hTY.trans hYX) hb), le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) ((mul_norm_le_unitNorm (S.spacing_pos _).le b.1).trans (hS.unitNorm_le b.2 hbY))⟩
    rw [← hsc _ (mem_bondsIn.1 hb).1]
    exact 𝔖.spacingAt_le _
  -- the transports of the base are in their charts
  have hchart := h₂ rfl 𝔖.D' (U.extend 1) 0 B.form p.val.1 p.2.1 (𝔖.D'.bptSite p) x hxp hs (fun q hq ↦ (hUp q hq).trans (mul_le_mul_of_nonneg_right hρ₂' (sq_nonneg _)))
    (fun b _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simpa using hρ₂.le⟩) fun b hb ↦ (hform b hb).2.trans (hτ.1.trans hρ₂')
  rw [smul_zero, AverageHolo.moveC_zero] at hchart
  have hWq : AxialOnBlock 𝔖.D'.toSeqDom p (((moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form)).gauge fun z ↦ (B.gauge z)⁻¹).cast 𝔖.D'.size_eq_N0) := by
    refine axialOnBlock_congr hMax (DomainSeq.agreesOnDeterminingBlock_cast fun b hb ↦ ?_)
    have h₁ := hS.eq b (bondsIn_mono (hTY.trans hYX) hb)
    have h₂ := hB.eq_gauge b (bondsIn_mono hTY hb)
    have h₃ : moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form) b.1 b.2 = B.config b.1 b.2 := by
      rw [h₁]
      simp only [expMul, moveC, Pi.smul_apply, smul_smul]
    rw [Config.gauge, h₃, h₂]
    change 𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config) b.1 b.2 = _
    simp only [Config.gauge]
    group
  have key := gauge_mul_inv_eq_of_axialOnBlock hUax (fun j hj ↦ (hchart j hj).2.2.2.2.1) (q := fun z ↦ (B.gauge (z.cast 𝔖.D'.size_eq_N0.symm))⁻¹) (fun z hz X ↦ (hB.norm_Ad_le _ (hTY ((𝔖.D'.ef_mem_Δy_iff p).1 (by simpa using hz))) X).2)
    (by have h₄ := hWq; rw [Config.cast_gauge] at h₄; exact h₄) ((𝔖.D'.ef_mem_Δy_iff p).2 hxp) ((𝔖.D'.ef_mem_Δy_iff p).2 hbc)
  simp only [Site.cast_cast, Site.cast_rfl, hB.gauge_bc x hx, _root_.inv_one, one_mul] at key
  rw [← DomainSeq.moveC_cast_aC_smul] at key
  have e : (B.gauge x)⁻¹ * (𝔖.D'.moveGauge B.form (U.extend 1).toConfig x)⁻¹ = (𝔖.D'.moveGauge B.form (U.extend 1).toConfig (bc 𝔖.D'.toDomSeq x))⁻¹ := key
  rw [← mul_inv_rev, inv_inj] at e
  rw [← e, inv_mul_cancel_left]

end CoreLean.WilsonLoop.LocalisedSetting

end
