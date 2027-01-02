module

public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Core.OldRegionField
public import CoreLean.WilsonLoop.Core.PlaquetteIncrement
public import CoreLean.WilsonLoop.Core.ThirdInsideBox

/-!
# The plaquettes of a minimiser around the old region

Core (`BALABAN_CORE.tex`), `lem:last-test-background`(i), (ii) "The condition (E1)", with `cor:moved-plaquette`. Two minimisers whose data agree around the old region are both moves of the
configuration `U_{h,1/2}` of the last test (`exists_axialMinimiser_eq_spacingMove_boxHalf`), by forms of the order of their data on the bonds of the layer `h` next to `W_h^{∼1}`. So their plaquettes
differ from those of `U_{h,1/2}`, and from each other, by the size of these forms.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_abs_plaqDev_sub_boxHalf_le`: the plaquettes of one minimiser against those of `U_{h,1/2}`.
* `MinimiserConstants.IsMinimalOrbit.exists_plaqDev_thirdLink_le_background`: the plaquettes of the real third configuration against those of the background of data of the label.

## References

* Core `lem:last-test-background`, `prop:third-inside`, `cor:moved-plaquette`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex Label _root_.CoreLean.GaugeGroup

/-- **The plaquettes of a minimiser around the old region against those of the configuration of the last test** (Core, `lem:last-test-background`, `cor:moved-plaquette`), in the setting of
`exists_axialMinimiser_eq_spacingMove_boxHalf`: at a plaquette of `Y_h^- ∩ W'` with its corners in layers of an index of at least `i`, at which the form of the move is at most `ρ ≤ 1/512`, the two
deviations differ by at most `10ρ(a₀/a_i)²`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_abs_plaqDev_sub_boxHalf_le {N : ℕ} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ κ A Cs ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 1 ≤ Cs ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄ (hL : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃X : Finset (C.pi n ℓ.ord_le).Idx⦄
        (hsm : ℓ.IsSmallOld P.toOperationParams X) ⦃e : ℕ⦄ ⦃he : e ≤ C.mT⦄ ⦃R : ℕ⦄ [NeZero R]
        ⦃D : DomainSeq C.toScales e he R⦄, K.Fits D →
      ∀ ⦃heM₁ : K.eM₁ ≤ C.mT + C.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂),
      ℓ.boxLinkSites P X ⊆ W.sites →
      D.AgreeIn (hsm.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) →
      ∀ ⦃V₁ F : Data G C.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ → IsRegularData hr D W.sites V₁ ε →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₁ i b.1 b.2 = F i b.1 b.2) →
      P.aStar ≤ c₀ → ℓ.IsBoxHalfRegular P X 𝔫 F →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c₀ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖((V₁ (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      ∀ ⦃U : SupportField G W.sites⦄,
      U = axialMinimiser hr D W.sites hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v V₁ →
      ∀ ⦃μ ν : Fin 4⦄ ⦃x : Site C.size⦄, plaqCorners x μ ν ⊆ ℓ.thirdInsideSites P.toOperationParams X 8 ∩ ℓ.linkSupport →
      ∀ ⦃i : ℕ⦄, i ≤ C.k → ∀ ⦃ρ : ℝ⦄, ρ ≤ 1 / 512 →
      (∀ z ∈ plaqCorners x μ ν, i ≤ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc z ∧
        A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
          oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc z)) ≤ ρ) →
      |(plaqDev (U.extend 1) (x, μ, ν) : ℝ) - (plaqDev ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1) (x, μ, ν) : ℝ)| ≤
        10 * ρ * (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain ⟨κ, A, Cs, ϱ, c, hκ, hA, hCs, hc, hmain⟩ := hK.exists_axialMinimiser_eq_spacingMove_boxHalf hQ
  have hB₃ : 0 ≤ K.B₃ := K.B₃_nonneg
  obtain ⟨c₀, ⟨h₁, h₂, h₃⟩, hc₀⟩ : ∃ d : ℝ, (1 * d ≤ c ∧ 1 * d ≤ K.a₁v ∧ Real.sqrt N * K.B₃ * d ≤ 1 / 512) ∧ d ∈ Set.Ioi 0 :=
    (((eventually_mul_le_nhdsGT 1 hc).and ((eventually_mul_le_nhdsGT 1 K.a₁v_pos).and (eventually_mul_le_nhdsGT (Real.sqrt N * K.B₃) (by norm_num : (0 : ℝ) < 1 / 512)))).and self_mem_nhdsWithin).exists
  rw [one_mul] at h₁ h₂
  replace hc₀ : 0 < c₀ := hc₀
  refine ⟨κ, A, Cs, ϱ, c₀, hκ, hA, hCs, hc₀, ?_⟩
  intro eMc hϱ C hL 𝔫 hS h𝔱 n ℓ P X hsm e he R _ D hfitD heM₁ W hYW hagree V₁ F ε hε hεc hreg hF haS hbox ϖ hϖ hϖc hdat U hU μ ν x hxp i hi ρ hρ hsize
  obtain ⟨H, hH, w, hEq, hbd⟩ := hmain hϱ hL hS h𝔱 hsm hfitD W hYW hagree hε (hεc.trans h₁) hreg hF (haS.trans h₁) hbox hϖ (hϖc.trans h₁) hdat hU
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hins : ℓ.thirdInsideSites P.toOperationParams X 8 ∩ ℓ.linkSupport ⊆ ℓ.boxLinkSites P X := inter_subset_inter_right (filter_subset _ _)
  have hxb : plaqCorners x μ ν ⊆ ℓ.boxLinkSites P X := hxp.trans hins
  -- the base of the move
  obtain ⟨V, hV⟩ : ∃ V : GField G C.size, V = (SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1)).extend 1 := ⟨_, rfl⟩
  rw [← hV] at hEq hbd
  have hVe : (plaqDev V (x, μ, ν) : ℝ) = (plaqDev ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1) (x, μ, ν) : ℝ) := by
    refine congrArg NNReal.toReal (plaqDev_congr fun b hb ↦ ?_)
    rw [hV]
    exact congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (SupportField.extend_of_mem 1 (SupportField.restrict (ℓ.boxLinkSites P X) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend 1)) (bondsIn_mono hxb hb))
  have hUe : (plaqDev (U.extend 1) (x, μ, ν) : ℝ) = (plaqDev (V.move ((C.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH (C.spacing 0))) (x, μ, ν) : ℝ) := by
    refine congrArg NNReal.toReal (plaqDev_eq_of_eqOnBondsIn_gauge w fun b hb ↦ ?_)
    exact congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (congrFun hEq ⟨b, bondsIn_mono hxb hb⟩)
  -- the plaquettes of `U_{h,1/2}`
  have hα₀ : 0 ≤ K.B₃ * P.aStar := mul_nonneg hB₃ P.aStar_pos.le
  have hαN : Real.sqrt N * (K.B₃ * P.aStar) ≤ 1 / 512 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left haS (mul_nonneg (Real.sqrt_nonneg _) hB₃)).trans h₃
  have hminH : (ℓ.boxHalfSeq P X 𝔫).MinimiserHyp hr (ℓ.boxHalfSites P X) hG K.a₀v K.a₁v K.B₃ :=
    hK.minimiserHyp (hS.fits le_rfl (by norm_num) _) (hS.boxHalfSupport hsm)
  have hU₀ : ℓ.boxHalfMinimiser P X 𝔫 F = axialMinimiser hr (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) hG (TransportRule.mean C.toScales hr hG) K.a₀v K.a₁v
        (ℓ.boxHalfData P X F) := by
    have h := congrFun ((hS.boxHalfMinimal hsm).measurableAxialMinimiser_eq 𝔫.𝔱)
      (ℓ.boxHalfData P X F)
    rw [hS.a₀v_eq, hS.a₁v_eq, h𝔱] at h
    rw [Label.boxHalfMinimiser, hS.a₀v_eq, hS.a₁v_eq, h𝔱]
    exact h
  have hregU : ℓ.boxHalfMinimiser P X 𝔫 F ∈ regularFields (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) hG (K.B₃ * P.aStar) := by
    rw [hU₀]
    exact hminH.toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields (TransportRule.mean C.toScales hr hG) P.aStar_pos.le (haS.trans h₂) hbox.1
  have hp : (plaqDev V (x, μ, ν) : ℝ) ≤ K.B₃ * P.aStar * (C.spacing 0 / C.spacing i) ^ 2 := by
    rw [hVe]
    refine plaqDev_extend_le_of_mem_regularFields (ℓ.boxHalfSeq P X 𝔫) hG hα₀ hregU 1 hi fun z hz ↦ mem_inter.2 ⟨Label.boxLinkSites_subset_boxHalfSites (hxb hz), ?_⟩
    exact (DomainSeq.mem_toDomSeq_Ω _).1 ((Blocks.DomSeq.mem_iff _ z i).2 (hsize z hz).1)
  -- the form of the move at the corners
  have ha : 0 ≤ C.spacing i := (C.spacing_pos i).le
  have hz (z : Site C.size) (hz : z ∈ plaqCorners x μ ν) : comparisonFieldSize V H (C.spacing i) z ≤ ρ :=
    (comparisonFieldSize_mono V H ha (C.spacing_monotone (hsize z hz).1) z).trans ((hbd z (mem_inter.1 (hxp hz)).1).1.trans (hsize z hz).2)
  obtain ⟨m₀, m₁, m₂, -⟩ := plaqCorners_subset_iff.1 (Finset.Subset.refl (plaqCorners x μ ν))
  have hρ₀ : 0 ≤ ρ := (mul_nonneg ha (norm_nonneg (H μ x))).trans ((mul_norm_le_comparisonFieldSize V H ha x μ).trans (hz x m₀))
  have h := MovedPlaquette.moved_plaquette G (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) V.toConfig
    V.isGField_toConfig H μ ν x (C.spacing_pos 0) (C.spacing_monotone i.zero_le) hα₀ hρ₀ (by rw [← coe_plaqDev V (x, μ, ν)]; exact hp)
    ((mul_norm_le_comparisonFieldSize V H ha x μ).trans (hz x m₀)) ((mul_norm_le_comparisonFieldSize V H ha _ ν).trans (hz _ m₁))
    ((mul_norm_le_comparisonFieldSize V H ha _ μ).trans (hz _ m₂)) ((mul_norm_le_comparisonFieldSize V H ha x ν).trans (hz x m₀))
    ((sq_mul_norm_Dfw_le_comparisonFieldSize V H ha x μ ν).trans (hz x m₀)) ((sq_mul_norm_Dfw_le_comparisonFieldSize V H ha x ν μ).trans (hz x m₀)) hαN hρ
  rw [hUe, ← hVe, coe_plaqDev, coe_plaqDev, GField.toConfig_move_smul_eq_move V hH (C.spacing 0)]
  refine (abs_hs_sub_hs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact h.1.trans h.2

/-- **The sequence of the label agrees on `W_h^{∼3}` with that of the last stage** (Core, the proof of `prop:third-inside`): there the domains of the orders `i ≤ h` are those of the label, and those of the orders `i > h` are empty. -/
theorem Label.IsSmallOld.toDomainSeq_agreeIn_depth {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) :
    ℓ.toDomainSeq.AgreeIn (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.oldNbhd X (P.oldOrder n) 3) := by
  refine DomainSeq.AgreeIn.trans (fun i ↦ ?_) (hX.labelSeqOn_agreeIn_depth hL 𝔫 (Finset.Subset.refl ((C.pi n ℓ.ord_le).unionSites X)))
  ext x
  simp only [mem_inter]
  refine and_congr_left fun hx ↦ ⟨fun h ↦ ?_, fun h ↦ DomainSeq.localisedSeq_Ω_subset _ h⟩
  obtain hi | hi := le_or_gt i (P.oldOrder n)
  · refine mem_inter.2 ⟨h, ?_⟩
    cases i with
    | zero => exact mem_univ x
    | succ i =>
      rw [minimalSeq_Ω_of_le (hi.trans (P.oldOrder_le n))]
      exact hX.oldNbhd_subset_minimalDomain (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le
        le_rfl hX.oldOrder_lt (Nat.le_of_succ_le hi) hx
  · exact absurd (DomainSeq.Ω_anti _ hi h) (hX.notMem_Ω_of_mem_oldNbhd_three hx)

/-- **The layers of the sequence of the last test are those of the label** at the sites of `Y_h^-` (Core, the proof of `prop:third-inside`, the third of the facts on `{Ω^h_i}`). -/
theorem Label.IsSmallOld.sc_boxHalfSeq_eq {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {x : Site C.size} (hx : x ∈ ℓ.thirdInsideSites P.toOperationParams X 8) :
    (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x := by
  have hx₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := (mem_filter.1 hx).1
  have hnot : x ∉ ℓ.toDomainSeq.Ω (P.oldOrder n + 1) := hX.notMem_Ω_of_mem_oldNbhd_three hx₃
  by_cases hx₀ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
    have hjx : x ∈ ℓ.toDomainSeq.Ω j \ ℓ.toDomainSeq.Ω (j + 1) := ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.2 hj
    have hjh : j ≤ P.oldOrder n := by
      by_contra h
      exact hnot (DomainSeq.Ω_anti _ (by omega : P.oldOrder n + 1 ≤ j) (mem_sdiff.1 hjx).1)
    rw [← hj]
    exact hX.sc_boxHalfSeq_of_mem_oldLayer hL (𝔫 := 𝔫) hjh (mem_oldLayer.2 ⟨hx₀, (mem_sdiff.1 hjx).1, (mem_sdiff.1 hjx).2⟩)
  · have h := (hX.hasOldLayers_boxHalfSeq hL 𝔫).mem x hx hx₀
    have h₁ : P.oldOrder n = (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x :=
      (ℓ.boxHalfSeq P X 𝔫).mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨h, fun h' ↦ hnot (DomainSeq.localisedSeq_Ω_subset _ h')⟩)
    have h₂ : P.oldOrder n = ℓ.toDomainSeq.toDomSeq.sc x :=
      ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨DomainSeq.localisedSeq_Ω_subset _ h, hnot⟩)
    exact h₁.symm.trans h₂

/-- **The plaquettes of the real third configuration against those of the background of the term** (Core, `lem:last-test-background`(i), (ii) "The condition (E1)"): let `V₂` be data of the label which are
regular on `W⁺`, equal to the field of the term on the bonds with an end in `W_h^{∼1}`, and within `ϖ` of `1` on the bonds of `T^{(h)}` with their blocks in `W_h^{∼3} ∖ W_h^{∼1}`, as the data of the
third configuration are. Then at a plaquette of `Y_h^- ∩ W'` with its corners in layers of an index of at least `i` the deviation of the third configuration is at most that of the background of `V₂` plus
`20ρ(a₀/a_i)²`, if the number `A(ϖ + e^{-κLMR_{h+1}}(C_sε + ϖ))λ_j` is at most `ρ ≤ 1/512` at the corners. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plaqDev_thirdLink_le_background {N : ℕ} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ κ A Cs ϱ c₀ : ℝ, 0 < κ ∧ 0 ≤ A ∧ 1 ≤ Cs ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄,
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ ⦃C : CubeSystem⦄, 28 ≤ C.L → ∀ ⦃𝔫 : StageNumbers C G⦄,
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄
        ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄, ℓ.AreSmallOld P.toOperationParams 𝒳 →
      ∀ ⦃Y₁ : Finset (Site C.size)⦄,
        (∃ hg : 𝔫.toBoundaryParams.eMc + 1 ≤ C.mT + C.k, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃X⦄, X ∈ 𝒳 → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport)
        (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
          (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data
            (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      P.aStar ≤ c₀ → ℓ.IsBoxHalfRegular P X 𝔫 Z.oldField →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c₀ →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖(((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (P.oldOrder n) b.1 b.2 :
            (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      -- the data of the term
      ∀ ⦃V₂ : Data G C.toScales⦄, IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V₂ ε →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₂ i b.1 b.2 = Z.oldField i b.1 b.2) →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))),
        C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 →
          ‖((V₂ (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      ∀ ⦃μ ν : Fin 4⦄ ⦃x : Site C.size⦄, plaqCorners x μ ν ⊆ ℓ.thirdInsideSites P.toOperationParams X 8 ∩ ℓ.linkSupport →
      ∀ ⦃i : ℕ⦄, i ≤ C.k → ∀ ⦃ρ : ℝ⦄, ρ ≤ 1 / 512 →
      (∀ z ∈ plaqCorners x μ ν, i ≤ ℓ.toDomainSeq.toDomSeq.sc z ∧
        A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
          oldLayerDecay C.L (P.oldOrder n) (ℓ.toDomainSeq.toDomSeq.sc z)) ≤ ρ) →
      (plaqDev Z.field₁ (x, μ, ν) : ℝ) ≤ (plaqDev (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₂) (x, μ, ν) : ℝ) +
        20 * ρ * (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain ⟨κ, A, Cs, ϱ, c, hκ, hA, hCs, hc, hmain⟩ := hK.exists_abs_plaqDev_sub_boxHalf_le hQ
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  refine ⟨κ, A, Cs, ϱ, min c K.a₁v, hκ, hA, hCs, lt_min hc ha₁, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 Y₁ ⟨hgY, hY⟩ X hX hXY Z ε hε hεc hreg hcentre haS hbox ϖ hϖ hϖc hdat V₂ hreg₂ hF₂ hdat₂ μ ν x hxp i hi ρ hρ hsize
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hsm : ℓ.IsSmallOld P.toOperationParams X := h𝒳 X hX
  have hεc₁ : ε ≤ c := hεc.trans (min_le_left _ _)
  have haS₁ : P.aStar ≤ c := haS.trans (min_le_left _ _)
  have hϖc₁ : ϖ ≤ c := hϖc.trans (min_le_left _ _)
  have hxb : plaqCorners x μ ν ⊆ ℓ.boxLinkSites P X := hxp.trans (inter_subset_inter_right (filter_subset _ _))
  have hsize' : ∀ z ∈ plaqCorners x μ ν, i ≤ (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc z ∧
      A * ((ϖ + Real.exp (-(κ * (C.L * C.M * C.R (P.oldOrder n + 1)))) * (Cs * ε + ϖ)) *
        oldLayerDecay C.L (P.oldOrder n) ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc z)) ≤ ρ := fun z hz ↦ by
    rw [hsm.sc_boxHalfSeq_eq hL 𝔫 (mem_inter.1 (hxp hz)).1]
    exact hsize z hz
  -- the third configuration
  have h₁ : |(plaqDev Z.field₁ (x, μ, ν) : ℝ) - (plaqDev ((ℓ.boxHalfMinimiser P X 𝔫 Z.oldField).extend 1) (x, μ, ν) : ℝ)| ≤
      10 * ρ * (C.spacing 0 / C.spacing i) ^ 2 := by
    obtain ⟨W, hW⟩ := (show 𝔫.toBoundaryParams.IsOfMinimiser K from
      ⟨hS.cubeTest_eq, hMc⟩).exists_support_labelSeqOn_linkSupport (ℓ := ℓ)
        (hg := hgY) hY
    have hYW : ℓ.boxLinkSites P X ⊆ Y₁ ∩ ℓ.linkSupport :=
      inter_subset_inter_right (hsm.oldNbhd_oldOrder_three_subset_unionSites.trans hXY)
    have hU := hcentre.restrict_field
    rw [hS.a₀v_eq, hS.a₁v_eq] at hU
    rw [← hW] at hYW hreg hU
    have h := hmain hϱ hL hS h𝔱 hsm (hS.fits le_rfl (by norm_num) _) W hYW
      (hsm.labelSeqOn_agreeIn_depth hL 𝔫 hXY) hε hεc₁ hreg
        (fun i hi b hb hbW ↦ h𝒳.thirdLink_data_apply_of_mem_bondsMeeting hL hX hXY hb hbW) haS₁ hbox hϖ
          hϖc₁ hdat hU hxp hi hρ hsize'
    have he : plaqDev ((SupportField.restrict W.sites Z.field₁).extend 1) (x, μ, ν) = plaqDev Z.field₁ (x, μ, ν) :=
      plaqDev_congr fun b hb ↦ congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (SupportField.extend_of_mem 1 (SupportField.restrict W.sites Z.field₁) (bondsIn_mono (hxb.trans hYW) hb))
    rw [← he]
    exact h
  -- the background of the term
  have h₂ : |(plaqDev (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₂) (x, μ, ν) : ℝ) - (plaqDev ((ℓ.boxHalfMinimiser P X 𝔫 Z.oldField).extend 1) (x, μ, ν) : ℝ)| ≤
      10 * ρ * (C.spacing 0 / C.spacing i) ^ 2 := by
    obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
    have hYW : ℓ.boxLinkSites P X ⊆ ℓ.supportPlus := inter_subset_right.trans (Label.linkSupport_subset_supportPlus ℓ)
    have hn : n ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt hsm.oldOrder_lt)
    have hU : ℓ.background 𝔫.cubeTest 𝔫.𝔱 V₂ = axialMinimiser 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) K.a₀v K.a₁v V₂ := by
      rw [Label.background_of_ord_ne_zero _ _ hn, (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, hS.a₀v_eq, hS.a₁v_eq, h𝔱]
    have he : plaqDev ((ℓ.background 𝔫.cubeTest 𝔫.𝔱 V₂).extend 1) (x, μ, ν) = plaqDev (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₂) (x, μ, ν) :=
      plaqDev_congr ((SupportField.eqOnBondsIn_extend 1 V₂.background (ℓ.background 𝔫.cubeTest 𝔫.𝔱 V₂)).mono (hxb.trans hYW))
    rw [← he]
    clear he
    generalize ℓ.background 𝔫.cubeTest 𝔫.𝔱 V₂ = U₂ at hU ⊢
    revert U₂
    rw [← hW] at hYW hreg₂ ⊢
    intro U₂ hU
    exact hmain hϱ hL hS h𝔱 hsm (hS.fits hS.eMc_le_eM (by norm_num) _) W hYW (hsm.toDomainSeq_agreeIn_depth hL 𝔫) hε hεc₁ hreg₂ hF₂ haS₁ hbox hϖ hϖc₁ hdat₂ hU hxp hi hρ hsize'
  have h₃ := (abs_le.1 h₁).2
  have h₄ := (abs_le.1 h₂).1
  linarith only [h₃, h₄]

end CoreLean.WilsonLoop

end
