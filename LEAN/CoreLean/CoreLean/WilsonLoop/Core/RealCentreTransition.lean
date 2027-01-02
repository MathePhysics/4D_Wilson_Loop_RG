module

public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.RealCentreCurrent

/-!
# The current of the real centre away from the old regions

Core, `lem:layer-gauge-condition`, `lem:third-gauge-regular`.

* `LayerCurrentHold.norm_current_thirdLink_le_of_ball`: the current of the third configuration at a bond of the layer `i ≥ 1` is bounded by its plaquettes in `W` within `5M_ca_i` of the bond.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedVariational RetainedSmallField LatticePaths SupportField Blocks Cubes SequenceIndex Label _root_.CoreLean.GaugeGroup

/-- **The current of the real third configuration at a bond** (Core, `lem:layer-gauge-condition`): if its plaquettes in `W ∩ Ω_j` within the distance `5M_ca_i` of `x` are at most `α_j(a₀/a_j)²`, with nondecreasing numbers `α_j`, then `a_i³|J(x)| ≤ K_cα_i` at every interior bond of `W` which starts at the point `x` of `Ω_i`, `i ≥ 1`.
The third configuration is critical also on the cubes around `x`, and only the plaquettes there enter. -/
theorem LayerCurrentHold.norm_current_thirdLink_le_of_ball {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) {c Kc : ℝ} (H : LayerCurrentHold (N := N) hG L c Kc)
    {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {Y₁ : Finset (Site C.size)} (hY : ∃ hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁)
    {Z : ℓ.ChainCentre G} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ K.a₁v)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε)
    (hcentre : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z))
    {i : ℕ} (hi₁ : 1 ≤ i) (hi : i ≤ n) {x : Site C.size} (hx : x ∈ ℓ.Ω i) (hball : siteNbhd {x} (5 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) ⊆ Y₁)
    {α : ℕ → ℝ} (hα : Monotone α) (hα₀ : 0 ≤ α 0) (hic : α i ≤ c)
    (hplaq : ∀ j ≤ n, ∀ (μ ν : Fin 4) (y : Site C.size), plaqCorners y μ ν ⊆ siteNbhd {x} (5 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) ∩ ℓ.support → plaqCorners y μ ν ⊆ ℓ.Ω j →
      (plaqDev Z.field₁ (y, μ, ν) : ℝ) ≤ α j * (C.spacing 0 / C.spacing j) ^ 2)
    {μ : Fin 4} (hb : (μ, x) ∈ innerBondsIn ℓ.support) :
    C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) hG Z.field₁.toConfig μ x‖ ≤ Kc * α i := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hB₃ : 0 ≤ K.B₃ := K.B₃_nonneg
  obtain ⟨hgY, hYu⟩ := hY
  -- the cubes around the bond
  obtain ⟨g, hgdef⟩ : ∃ g, g = C.grid (𝔫.toBoundaryParams.eMc + 1) hgY := ⟨_, rfl⟩
  have hside : g.side = C.L ^ (𝔫.toBoundaryParams.eMc + 1) := by rw [hgdef]; rfl
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = g.enlargeSites (4 * C.L ^ (i - 1)) {x} := ⟨_, rfl⟩
  have hYg : (C.grid (𝔫.toBoundaryParams.eMc + 1) hgY).IsUnion Y := by rw [hYdef, ← hgdef]; exact g.isUnion_enlargeSites _ _
  have hsk : g.side * (4 * C.L ^ (i - 1)) = 4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hside, Nat.add_sub_cancel]
    ring
  have hnear : ∀ z, dinf z x ≤ 4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i → z ∈ Y := fun z hz ↦ by
    rw [hYdef]
    refine g.siteNbhd_subset_enlargeSites _ _ (mem_siteNbhd.2 ⟨x, mem_singleton_self x, ?_⟩)
    rwa [hsk]
  have hYball : Y ⊆ siteNbhd {x} (5 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) := by
    rw [hYdef]
    refine (g.enlargeSites_subset_siteNbhd _ _).trans (siteNbhd_mono subset_rfl ?_)
    rw [hsk]
    have h₁ : g.side ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i := by
      rw [hside, pow_succ]
      exact Nat.mul_le_mul_left _ ((pow_one C.L).symm.le.trans (Nat.pow_le_pow_right C.L_pos hi₁))
    have e₁ : 4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i = 4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) := mul_assoc _ _ _
    have e₂ : 5 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i = 5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) := mul_assoc _ _ _
    rw [e₁, e₂]
    omega
  have hYY₁ : Y ⊆ Y₁ := hYball.trans hball
  have hof : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  -- the two supports
  obtain ⟨W₁, hW₁⟩ := hof.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) (hg := hgY) hYu
  obtain ⟨W, hW⟩ := hof.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hYg
  have hfit₁ : K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) := hS.fits le_rfl (by norm_num) _
  have hfit : K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y) := hS.fits le_rfl (by norm_num) _
  have hcol₁ := W₁.hasCollar hfit₁.two_le_R₂_mul
  have hcolW := W.hasCollar hfit.two_le_R₂_mul
  have hmin₁ := hK.minimiserHyp hfit₁ W₁
  rw [hW₁] at hcol₁ hmin₁
  rw [hW] at hcolW
  have hcol : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).HasCollar (Y ∩ ℓ.support) := fun z y hy hd ↦ by
    refine mem_inter.2 ⟨(mem_inter.1 (hcolW z y hy hd)).1, ℓ.mem_support_of_mem_Ω_one (mem_inter.1 hy).1 (hd.trans ?_)⟩
    have h : 2 ≤ C.L ^ C.eM := (show 2 ≤ C.L ^ 1 by rw [pow_one]; omega).trans (Nat.pow_le_pow_right C.L_pos ((Nat.le_add_left 1 (𝔫.toBoundaryParams.eMc + 1)).trans 𝔫.toBoundaryParams.eMc_add_two_le))
    exact Nat.mul_le_mul_right _ h
  have hTT : Y ∩ ℓ.support ⊆ Y₁ ∩ ℓ.linkSupport := inter_subset_inter hYY₁ ℓ.support_subset_linkSupport
  have hΩ : ∀ j, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).Ω j ⊆ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).Ω j := fun j z hz ↦
    mem_inter.2 ⟨(mem_inter.1 hz).1, minimalSeq_Ω_mono hYY₁ j (mem_inter.1 hz).2⟩
  -- the third configuration is critical, also for the smaller sequence
  have hU := hcentre.restrict_field
  rw [hS.a₀v_eq, hS.a₁v_eq] at hU
  have hcrit₁ : IsCritical 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (K.B₃ * ε)
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (restrict (Y₁ ∩ ℓ.linkSupport) Z.field₁) :=
    (congrArg (IsCritical 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.hG (K.B₃ * ε) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data) hU).mpr
      (hmin₁.toMinimiserUniquenessHyp.isCritical_axialMinimiser_of_le _ hε hεa hreg le_rfl)
  have hcrit := hcrit₁.restrict_averages_of_Ω_subset hΩ hfit₁.two_mul_L_le hfit.two_mul_L_le hcol₁ hcol hTT
  obtain ⟨D, hD⟩ : ∃ D, D = ℓ.labelSeqOn 𝔫.toBoundaryParams Y := ⟨_, rfl⟩
  have hlay : IsLayerCritical 𝔫.cubeTest.hG (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).toSeqDom α n (Site.cast (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).size_eq_N0 '' ((Y ∩ ℓ.support : Finset (Site C.size)) : Set (Site C.size)))
      (Z.field₁.toConfig.cast (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).size_eq_N0) := by
    rw [← hD] at hcrit hcol ⊢
    refine ⟨ℓ.ord_le, DomainSeq.supportCollar_iff.2 hcol, (LatticeKappa.isGField_cast D.size_eq_N0).2 Z.field₁.isGField_toConfig, ?_, ?_⟩
    · intro j hj μ ν y hp
      obtain ⟨z, rfl⟩ : ∃ z : Site C.size, z.cast D.size_eq_N0 = y := Site.cast_surjective D.size_eq_N0 y
      have hcorn : plaqCorners z μ ν ⊆ (Y ∩ ℓ.support) ∩ D.Ω j := by
        apply plaqIn_coe_iff.1
        apply (plaqIn_image_cast D.size_eq_N0).1
        exact hp.mono fun w hw ↦ Site.mem_image_cast.2 (Finset.mem_inter.2 ⟨Site.mem_image_cast.1 hw.1, D.mem_toSeqDom_toDomSeq_Ω.1 hw.2⟩)
      rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
      have h := hplaq j hj μ ν z (hcorn.trans (inter_subset_left.trans (inter_subset_inter_right hYball))) fun w hw ↦ by
        have hw' : w ∈ D.Ω j := (mem_inter.1 (hcorn hw)).2
        rw [hD] at hw'
        exact DomainSeq.localisedSeq_Ω_subset _ hw'
      rwa [coe_plaqDev] at h
    · rw [← toSupported_restrict D.toSeqDom D.size_eq_N0 (D := Y ∩ ℓ.support)]
      exact hcrit.supportedCriticalField
  -- the depth of the layer
  have hd : DistGE (minimalDepth C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ i) Yᶜ {x} := by
    refine distGE_singleton_right_iff.2 fun z hz ↦ ?_
    have hdepth : minimalDepth C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ i ≤ 4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i := minimalDepth_le_four_mul (S := C.toScales) (by omega : 11 ≤ C.L) 𝔫.toBoundaryParams.M₁_le i
    by_contra h
    exact Finset.mem_compl.1 hz (hnear z (by omega))
  have hRM : 4 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := by
    have h₁ : C.L ^ 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := Nat.pow_le_pow_right C.L_pos 𝔫.one_le_eMc
    rw [pow_one] at h₁
    omega
  have hpos : 1 ≤ 4 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
  have hbY : (μ, x) ∈ innerBondsIn (Y ∩ ℓ.support) := mem_innerBondsIn_of_local (S := C.toScales) (X := ℓ.support) (X₁ := Y ∩ ℓ.support) (x := x) (ρ := 1) le_rfl
    (fun z hz hzx ↦ mem_inter.2 ⟨hnear z (by
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hzx
      rw [mem_singleton.1 hw] at hzw
      omega), hz⟩) hb
  exact H.label ℓ 𝔫.toBoundaryParams Y (Y ∩ ℓ.support) rfl hRM hlay hα hα₀ hi hic hx hd hbY

end CoreLean.WilsonLoop

end
