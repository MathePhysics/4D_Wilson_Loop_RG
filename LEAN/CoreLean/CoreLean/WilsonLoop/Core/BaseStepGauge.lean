module

public import CoreLean.WilsonLoop.Core.AxialTransformUnique
public import CoreLean.WilsonLoop.Core.BaseGaugeBlock
public import CoreLean.WilsonLoop.Core.ComparisonAverages

/-!
# Distance of the gauge from the values of the form

Core, `lem:frame-base` and `lem:gauged-bound`. The small move on a
determining block uses only the values of the form in the block unit.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Finset Blocks SmallFieldBlocks Lattices SeqDom SequenceIndex RetainedGauge
  RetainedVariational LatticePaths AverageHolo RelativeAverage RetainedGaugedBound PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- The distance of the transformation of the input base in `lem:frame-base`. -/
theorem exists_norm_gauge_of_values (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
      (ν : FlowNumbers) (B₃ : ℝ),
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v →
      ν.a₀v ≤ c → ∀ (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (t τ₀ : ℝ)
      (B : FlowBase N S), IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
        (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c →
      𝔖.IsFlowBase hG ν U Z τ₀ B → ∀ {q : ℝ}, 0 ≤ q → q ≤ c →
      (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖B.form μ x‖ ≤ q) → ∀ x ∈ 𝔖.Y,
        ‖(B.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K * q ∧
          ‖(((B.gauge x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            K * q := by
  obtain ⟨ρ, K, hρ, hK, h⟩ := DomainSeq.exists_axialOnBlock_gaugedMove_and_norm_le G L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  refine ⟨min ρ (regAvgSmallConst G r L), K, lt_min hρ (regAvgSmallConst_pos G hr.pos hL), hK, ?_⟩
  intro S hS e e' he he' R R' _ 𝔖 ν B₃ H hW ha₀ ha U Z t τ₀ B hU ht htc hax hZ hB₆ hBρ hB q hq hτ hsize x hx
  subst hS
  rw [le_min_iff] at ha htc hBρ hτ
  have hΩ := hW.Ω_one_subset
  have hYX := 𝔖.Y_subset_X
  let p := determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0)
  obtain ⟨hs, hxp⟩ := 𝔖.D'.sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine 𝔖.D'.toSeqDom (x.cast 𝔖.D'.size_eq_N0))
  let T := (S.cells p.val.1 p.2.1).sites (𝔖.D'.bptSite p)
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
    hdef.layerRows_mem.2)) hBρ.1 p (fun q hq ↦ (hZp q hq).trans (by gcongr; exact ha.1))
    (fun b hb ↦ ⟨hdef.isSupportBackgroundBase.complexAxialForm_mem_lieC hdef.layerRows_mem _ _,
      hdef.isSupportBackgroundBase.mul_norm_complexAxialForm_le hdef.layerRows_mem
        (mul_le_mul_of_nonneg_left hdef.layerRows_mem.2 hB₆)
        (𝔖.D'.spacing_le_vectorBlockSpacing p.2.1
          (by simpa using hTΩ _ (mem_bondsIn.1 hb).1)) _⟩)
    (hZ.toIsRegularCentre.axialOnBlock H hΩ ha₀ ha.2 hTY)).1
  -- the base is a small move of the reference field
  have hS := hB.isBaseRep
  have key := (h rfl 𝔖.D' (U.extend 1) B.form q hq hτ.1 p hUp (fun b hb ↦ ?_) hUax).2
    (fun z ↦ (B.gauge z)⁻¹) (fun z hz X ↦ (hB.norm_Ad_le z (hTY hz) X).2)
    (axialOnBlock_congr hMax (DomainSeq.agreesOnDeterminingBlock_cast fun b hb ↦ ?_)) _ hbc
    (by rw [hB.gauge_bc x hx, _root_.inv_one]) x hxp
  · rw [inv_inv] at key
    exact key.symm
  · have hbY := hTY (mem_bondsIn.1 hb).1
    refine ⟨hS.form_mem b (bondsIn_mono (hTY.trans hYX) hb), ?_⟩
    rw [← hsc _ (mem_bondsIn.1 hb).1]
    exact hsize _ hbY b.1
  · have h₁ := hS.eq b (bondsIn_mono (hTY.trans hYX) hb)
    have h₂ := hB.eq_gauge b (bondsIn_mono hTY hb)
    have h₃ : moveC (U.extend 1).toConfig (((S.spacing 0 : ℝ) : ℂ) • B.form) b.1 b.2 =
        B.config b.1 b.2 := by
      rw [h₁]
      simp only [expMul, moveC, Pi.smul_apply, smul_smul]
    rw [Config.gauge, h₃, h₂]
    change 𝔖.D'.minimiserAt hG 𝔖.Y Z (S.complexAverages B.config) b.1 b.2 = _
    simp only [Config.gauge]
    group

/-- The transformation of the second link in `prop:third-configuration`.
The value bound for the base is independent of its Hölder constant. -/
theorem exists_flowGauge (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R')
      (ν : FlowNumbers) (B₃ : ℝ),
      𝔖.D'.MinimiserUniquenessHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 𝔖.D'.HasCollar 𝔖.Y → 0 ≤ ν.a₀v →
      ν.a₀v ≤ c → ∀ (U : SupportField G 𝔖.X) (Z : MinimiserCentre G S) (t τ₀ : ℝ)
      (I : FlowArgument N S), IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ c →
      (∀ x ∈ 𝔖.X, ∀ m < 𝔖.D.toDomSeq.sc x,
        (TransportRule.mean S hr hG).chainStep hr (U.extend 1) m x = 1) →
      𝔖.IsReferenceCentre hr hG ν U Z → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c →
      𝔖.IsFlowBase hG ν U Z τ₀ I.toFlowBase → ∀ {q : ℝ}, 0 ≤ q → q ≤ c →
      (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖I.form μ x‖ ≤ q) →
      ∀ {Cfl cg s : ℝ} {Cβ : ℝ → ℝ} {y : Form1 N S.size}
        {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g →
      𝔖.IsFlowSource ν.rate s U I.move I.exponent → 0 ≤ cg → 0 ≤ s →
      cg * s ≤ 1 → K * q ≤ 1 → ∀ x ∈ 𝔖.Y,
        ‖(g x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (cg * s) + K * q := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_gauge_of_values hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hSL e e' he he' R R' _ 𝔖 ν B₃ hmin hcol ha₀ ha U Z t τ₀ I hU ht htc hax hZ
    hB hrad hb q hq hqc hv Cfl cg s Cβ y g hfl hs hcg hs₀ hcgs hKq x hx
  have hg := (H hSL 𝔖 ν B₃ hmin hcol ha₀ ha U Z t τ₀ I.toFlowBase hU ht htc hax hZ hB
    hrad hb hq hqc hv x hx).1
  have h₁ := hfl.norm_gauge_sub_one_le x hx s (fun z hz _ ↦ hs.norm_le z hz)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hcg ((div_le_one (𝔖.D.spacingAt_pos _)).2
      (𝔖.spacingAt_le _))) hs₀)
  have H' := norm_mul_mul_sub_one_le_of_near
    (a := (1 : Matrix (Fin N) (Fin N) ℂ)) (x := 0) (by simp) h₂ hg hcgs hKq (by simp)
  simpa only [one_mul, ← Units.val_mul, inv_mul_cancel_right, mul_zero, zero_add] using H'

end CoreLean.WilsonLoop.LocalisedSetting

namespace CoreLean.WilsonLoop

/-- The bound of `a₀ᵛ` with which the transformation of a collar flow is estimated, everywhere (`LocalisedSetting.exists_flowGauge`) and block by block (`LocalisedSetting.exists_norm_gauge_block`). It depends on `G`, `r` and `L` only. -/
def flowGaugeRadius {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : ℝ :=
  min (LocalisedSetting.exists_flowGauge hr hG L).choose (LocalisedSetting.exists_norm_gauge_block hr hG L).choose

section FlowGaugeRadius

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)

theorem flowGaugeRadius_pos : 0 < flowGaugeRadius hr hG L :=
  lt_min (LocalisedSetting.exists_flowGauge hr hG L).choose_spec.choose_spec.1 (LocalisedSetting.exists_norm_gauge_block hr hG L).choose_spec.choose_spec.1

theorem flowGaugeRadius_le_flowGauge : flowGaugeRadius hr hG L ≤ (LocalisedSetting.exists_flowGauge hr hG L).choose :=
  min_le_left _ _

theorem flowGaugeRadius_le_gaugeBlock : flowGaugeRadius hr hG L ≤ (LocalisedSetting.exists_norm_gauge_block hr hG L).choose :=
  min_le_right _ _

end FlowGaugeRadius

end CoreLean.WilsonLoop

end
