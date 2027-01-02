module

public import CoreLean.WilsonLoop.Core.CentreCurrentHold
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.GluedPair
public import CoreLean.WilsonLoop.Core.RealCentreInside

/-!
# The current of the real third configuration around the old region

Core (`BALABAN_CORE.tex`), `lem:last-test-background`(ii) "The current", `lem:layer-gauge-condition`. The real third configuration is critical, so its current is bounded by its plaquettes
(`LayerCurrentHold`). Its plaquettes are small around the old region only, where they are compared with those of the background of the term. So the bound is used for the sequence of the label localised to
a union `Y` of blocks around `W_h^{∼2}`, inside `Y_h^-`: the restriction of a critical configuration to a sequence with smaller domains is critical for its averages.

## Main statements

* `Label.IsSmallOld.exists_nearRegion`: the region `Y`.
* `LayerCurrentHold.norm_current_thirdLink_le`: the bound of the current.

## References

* Core `lem:last-test-background`, `lem:layer-gauge-condition`, `prop:comparison`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedVariational RetainedSmallField LatticePaths SupportField Blocks Cubes SequenceIndex Label _root_.CoreLean.GaugeGroup

/-- **A union of blocks around the old region** (Core, the proof of `prop:third-inside`, the sets `W_h^{∼2} ⊆ Y_h^-`): it contains the sites within `15M_ca_h` of `W_h^{∼2}` and lies in `Y_h^-`. -/
theorem Label.IsSmallOld.exists_nearRegion {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) :
    ∃ (Y : Finset (Site C.size)) (hg : 𝔟.eMc + 1 ≤ C.mT + C.k), (C.grid (𝔟.eMc + 1) hg).IsUnion Y ∧
      siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) (15 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) ⊆ Y ∧ Y ⊆ ℓ.thirdInsideSites P X 8 := by
  have heM : 𝔟.eMc + 2 ≤ C.eM := 𝔟.eMc_add_two_le
  have hmT : C.eM ≤ C.mT := C.eM_le_mT
  have hg : 𝔟.eMc + 1 ≤ C.mT + C.k := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : CubeGrid C.size, g = C.grid (𝔟.eMc + 1) hg := ⟨_, rfl⟩
  have hA₁ : 1 ≤ C.L ^ P.oldOrder n := Nat.one_le_pow _ _ C.L_pos
  have hside : g.side ≤ C.L * A := by
    have h₁ : g.side = C.L * C.L ^ 𝔟.eMc := by
      rw [hgd]
      exact pow_succ' C.L 𝔟.eMc
    have h₂ : C.L * A = C.L * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := by rw [hA]; ring
    rw [h₁, h₂]
    exact Nat.le_mul_of_pos_right _ hA₁
  have hσA : C.L ^ 3 * A ≤ σ := by
    have h₁ : C.L ^ 3 * A = C.L ^ (𝔟.eMc + 2) * C.L ^ (P.oldOrder n + 1) := by rw [hA]; ring
    rw [h₁, hσ]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right C.L_pos heM).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
  have hL₃ : 784 * (C.L * A) ≤ σ := by
    have h₁ : 784 * (C.L * A) ≤ C.L ^ 3 * A := by
      have h₂ : 28 ^ 2 ≤ C.L ^ 2 := Nat.pow_le_pow_left hL 2
      calc 784 * (C.L * A) = 28 ^ 2 * (C.L * A) := by norm_num
        _ ≤ C.L ^ 2 * (C.L * A) := Nat.mul_le_mul_right _ h₂
        _ = C.L ^ 3 * A := by ring
    exact h₁.trans hσA
  have hLA : 28 * A ≤ C.L * A := Nat.mul_le_mul_right _ hL
  have hAp : 0 < A := hA ▸ Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hr : 15 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n = 15 * A := by rw [hA, mul_assoc]
  refine ⟨g.enlargeSites 0 (siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) (15 * C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), hg, ?_, g.subset_enlargeSites 0 _, fun x hx ↦ ?_⟩
  · rw [← hgd]
    exact g.isUnion_enlargeSites 0 _
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (g.enlargeSites_subset_siteNbhd 0 _ hx)
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
  have hxz : dinf x z ≤ 15 * A + C.L * A := by
    have h₁ : dinf x z ≤ dinf x y + dinf y z := dinf_triangle x y z
    rw [hr] at hyz
    omega
  have hfar : ∀ w ∉ ℓ.oldNbhd X (P.oldOrder n) 3, σ ≤ dinf z w := fun w hw ↦ by
    have h := distGE_oldNbhd hX.oldOrder_lt 2 1 z hz w (mem_compl.2 hw)
    rw [one_mul] at h
    rw [hσ]
    exact h.trans (Nat.sub_le _ _)
  refine mem_filter.2 ⟨?_, fun w hw ↦ ?_⟩
  · by_contra h
    have h₁ := hfar x h
    rw [dinf_comm z x] at h₁
    omega
  · have h₁ := hfar w hw
    have h₂ : dinf z w ≤ dinf z x + dinf x w := dinf_triangle z x w
    rw [dinf_comm z x] at h₂
    rw [← hσ]
    omega

/-- **The current of the real third configuration around the old region** (Core, `lem:last-test-background`(ii) "The current", `lem:layer-gauge-condition`): if the plaquettes of the third configuration
in `Y_h^- ∩ W' ∩ Ω_i` are at most `α_i(a₀/a_i)²`, with nondecreasing numbers `α_i`, then `a_i³|J(x)| ≤ K_cα_i` at every interior bond of `W'` which starts in `Ω_i` and within `10M_ca_h` of `W_h^{∼2}`. -/
theorem LayerCurrentHold.norm_current_thirdLink_le {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) {c Kc : ℝ} (H : LayerCurrentHold (N := N) hG L c Kc)
    {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {Y₁ : Finset (Site C.size)} (hY : ∃ hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    {Z : ℓ.ChainCentre G} {ε : ℝ} (hε : 0 ≤ ε) (hεa : ε ≤ K.a₁v)
    (hreg : IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε)
    (hcentre : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
      (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z))
    {α : ℕ → ℝ} (hα : Monotone α) (hα₀ : 0 ≤ α 0)
    (hplaq : ∀ i ≤ n, ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ ℓ.thirdInsideSites P.toOperationParams X 8 ∩ ℓ.linkSupport → plaqCorners x μ ν ⊆ ℓ.Ω i →
      (plaqDev Z.field₁ (x, μ, ν) : ℝ) ≤ α i * (C.spacing 0 / C.spacing i) ^ 2)
    {i : ℕ} (hi : i ≤ n) (hic : α i ≤ c) {μ : Fin 4} {x : Site C.size} (hx : x ∈ ℓ.Ω i)
    (hxX : x ∈ siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) (10 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)) (hb : (μ, x) ∈ innerBondsIn ℓ.linkSupport) :
    C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) hG Z.field₁.toConfig μ x‖ ≤ Kc * α i := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hsm : ℓ.IsSmallOld P.toOperationParams X := h𝒳 X hX
  have hB₃ : 0 ≤ K.B₃ := K.B₃_nonneg
  obtain ⟨Y, hg, hYg, hYn, hYi⟩ := hsm.exists_nearRegion hL 𝔫.toBoundaryParams
  have hY₃ : Y ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 := hYi.trans (filter_subset _ _)
  have hYY₁ : Y ⊆ Y₁ := hY₃.trans (hsm.oldNbhd_oldOrder_three_subset_unionSites.trans hXY)
  have hof : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨hS.cubeTest_eq, hMc⟩
  -- the two supports
  obtain ⟨hgY, hYu⟩ := hY
  obtain ⟨W₁, hW₁⟩ := hof.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) (hg := hgY) hYu
  obtain ⟨W, hW⟩ := hof.exists_support_labelSeqOn_linkSupport (ℓ := ℓ) hYg
  have hfit₁ : K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) := hS.fits le_rfl (by norm_num) _
  have hfit : K.Fits (ℓ.labelSeqOn 𝔫.toBoundaryParams Y) := hS.fits le_rfl (by norm_num) _
  have hcol₁ := W₁.hasCollar hfit₁.two_le_R₂_mul
  have hcol := W.hasCollar hfit.two_le_R₂_mul
  have hmin₁ := hK.minimiserHyp hfit₁ W₁
  have hmin := hK.minimiserHyp hfit W
  rw [hW₁] at hcol₁ hmin₁
  rw [hW] at hcol hmin
  have hTT : Y ∩ ℓ.linkSupport ⊆ Y₁ ∩ ℓ.linkSupport := inter_subset_inter_right hYY₁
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
  have hlay : IsLayerCritical 𝔫.cubeTest.hG (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).toSeqDom α n (Site.cast (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).size_eq_N0 '' ((Y ∩ ℓ.linkSupport : Finset (Site C.size)) : Set (Site C.size)))
      (Z.field₁.toConfig.cast (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).size_eq_N0) := by
    rw [← hD] at hcrit hmin ⊢
    refine ⟨ℓ.ord_le, hmin.supportCollar, (LatticeKappa.isGField_cast D.size_eq_N0).2 Z.field₁.isGField_toConfig, ?_, ?_⟩
    · intro j hj μ ν y hp
      obtain ⟨z, rfl⟩ : ∃ z : Site C.size, z.cast D.size_eq_N0 = y := Site.cast_surjective D.size_eq_N0 y
      have hcorn : plaqCorners z μ ν ⊆ (Y ∩ ℓ.linkSupport) ∩ D.Ω j := by
        apply plaqIn_coe_iff.1
        apply (plaqIn_image_cast D.size_eq_N0).1
        exact hp.mono fun w hw ↦ Site.mem_image_cast.2 (Finset.mem_inter.2 ⟨Site.mem_image_cast.1 hw.1, D.mem_toSeqDom_toDomSeq_Ω.1 hw.2⟩)
      rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
      have h := hplaq j hj μ ν z (hcorn.trans (inter_subset_left.trans (inter_subset_inter_right hYi))) fun w hw ↦ by
        have hw' : w ∈ D.Ω j := (mem_inter.1 (hcorn hw)).2
        rw [hD] at hw'
        exact DomainSeq.localisedSeq_Ω_subset _ hw'
      rwa [coe_plaqDev] at h
    · rw [← toSupported_restrict D.toSeqDom D.size_eq_N0 (D := Y ∩ ℓ.linkSupport)]
      exact hcrit.supportedCriticalField
  -- the depth of the layer
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hxX
  have hA₁ : 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [mul_assoc] at hxy
  have hball : ∀ z, dinf z x ≤ 5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) → z ∈ Y := fun z hz ↦ hYn (mem_siteNbhd.2 ⟨y, hy, by
    have h : dinf z y ≤ dinf z x + dinf x y := dinf_triangle z x y
    rw [mul_assoc]
    omega⟩)
  have hxY : x ∈ Y := hball x (by rw [dinf_self]; exact Nat.zero_le _)
  have hih : i ≤ P.oldOrder n := by
    by_contra h
    exact hsm.notMem_Ω_of_mem_oldNbhd_three (hY₃ hxY) (DomainSeq.Ω_anti ℓ.toDomainSeq (by omega : P.oldOrder n + 1 ≤ i) hx)
  have hdepth : minimalDepth C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ i ≤ 4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n) :=
    (minimalDepth_le_four_mul (S := C.toScales) (by omega : 11 ≤ C.L) 𝔫.toBoundaryParams.M₁_le i).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hih))
  have hd : DistGE (minimalDepth C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ i) Yᶜ {x} := by
    refine distGE_singleton_right_iff.2 fun z hz ↦ ?_
    by_contra h
    exact Finset.mem_compl.1 hz (hball z (by omega))
  have hRM : 4 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := by
    have h₁ : C.L ^ 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc := Nat.pow_le_pow_right C.L_pos 𝔫.one_le_eMc
    rw [pow_one] at h₁
    omega
  have hbY : (μ, x) ∈ innerBondsIn (Y ∩ ℓ.linkSupport) := mem_innerBondsIn_of_local (S := C.toScales) (X := ℓ.linkSupport) (X₁ := Y ∩ ℓ.linkSupport) (x := x) (ρ := 1) le_rfl
    (fun z hz hzx ↦ mem_inter.2 ⟨hball z (by
      obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hzx
      rw [mem_singleton.1 hw] at hzw
      omega), hz⟩) hb
  exact H.label ℓ 𝔫.toBoundaryParams Y (Y ∩ ℓ.linkSupport) rfl hRM hlay hα hα₀ hi hic hx hd hbY

end CoreLean.WilsonLoop

end
