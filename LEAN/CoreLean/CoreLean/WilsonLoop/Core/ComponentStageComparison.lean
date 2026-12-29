module

public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.ComponentConfigurations
public import CoreLean.WilsonLoop.Core.FarPlaquetteDistance
public import CoreLean.WilsonLoop.Core.StageBoundaryRegion
public import CoreLean.WilsonLoop.Core.StageStepComparison

/-!
# The configurations of a small and old component against the configuration of the first stage

Core (`BALABAN_CORE.tex`), `lem:stage-test-action`, step (1) of the proof: a configuration `U ∈ 𝒦_X` at the data of the term and the configuration `U^{(0)}` of the first stage are minimal configurations of one sequence, the label localised to `X`.
Their averages agree on the bonds of the layers which are layers of the label; on the other bonds, near the complement of `X`, they differ by at most `C_s B₃ ε`.
So the actions of the plaquettes far from the complement of `X` and outside the old region differ by an exponentially small amount.

* `Label.IsSmallOld.mem_Ω_of_notMem_layerBonds`: the bonds of the localised sequence which are not bonds of the layers of the label lie in `Ω_n`, near the complement of `X`.
* `Label.IsSmallOld.exists_isTwoMinimisersSetting_componentConfigs`: the setting of `lem:two-minimisers`(ii).
* `Label.IsSmallOld.quarter_le_siteDist_of_mem_wilsonInnerSites`: the distance of the inner sites from the bonds which are not bonds of the layers of the label.
* `Label.IsSmallOld.abs_plaqDev_sub_le_of_mem_componentConfigs`: the comparison of the plaquettes.
* `Label.IsSmallOld.abs_far_action_sub_le`: the comparison of the actions.

The data of `𝒦_X` equal the data of the term on all the bonds of the layers of the label with an end in `X`, the bonds of `T^{(n)}` in `Ω_n` included (`Label.IsComponentData`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid GaugeGroup LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace Label.IsSmallOld

/-- **The bonds near the complement of `X`** (Core, `lem:stage-test-action`, step (1) of the proof): a bond in `X` of a layer of the label localised to `X` which is not a bond of a layer of the label has both ends in `Ω_n`, at a distance of at most `21 M_c a_n` from the complement of `X`. -/
theorem mem_Ω_of_notMem_layerBonds (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi)
    (h₁ : (C.cells i hi).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites X) (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ (C.pi n ℓ.ord_le).unionSites X) :
    i < n ∧ ∀ y ∈ bondEnds b, (C.cells i hi).centre y ∈ ℓ.Ω n ∧ ∃ w ∉ (C.pi n ℓ.ord_le).unionSites X, dinf ((C.cells i hi).centre y) w ≤ 21 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n := by
  have hΩ : ∀ j x, x ∈ (hX.stageLocalSeq hL 𝔫 0).Ω j → x ∈ ℓ.Ω j := fun j x h ↦ by
    rcases Nat.lt_or_ge n j with hj | hj
    · rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt hj] at h
      exact (notMem_empty _ h).elim
    · have := ((hX.mem_stageLocalSeq_Ω hL 𝔫 hj).1 h).1
      rwa [stageΩ_zero] at this
  have hd := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  rw [DomainSeq.mem_layerBonds] at hb hbℓ
  -- one end lies in `Ω_{i+1}` of the label
  obtain ⟨x, hxb, hxΩ⟩ : ∃ x ∈ bondEnds b, (C.cells i hi).centre x ∈ ℓ.Ω (i + 1) := by
    by_contra! h
    exact hbℓ ⟨hb.1.imp (hΩ _ _) (hΩ _ _), h _ (mem_bondEnds.2 (Or.inl rfl)), h _ (mem_bondEnds.2 (Or.inr rfl))⟩
  have hin : i < n := by
    by_contra h
    rw [ℓ.Ω_of_lt _ (by omega)] at hxΩ
    exact notMem_empty _ hxΩ
  have hxX : (C.cells i hi).centre x ∈ (C.pi n ℓ.ord_le).unionSites X := by
    rcases mem_bondEnds.1 hxb with rfl | rfl
    exacts [h₁, h₂]
  have hxD : (C.cells i hi).centre x ∉ (hX.stageLocalSeq hL 𝔫 0).Ω (i + 1) := by
    rcases mem_bondEnds.1 hxb with rfl | rfl
    exacts [hb.2.1, hb.2.2]
  -- so it is near the complement of `X`
  obtain ⟨w, hw, hxw⟩ : ∃ w ∉ (C.pi n ℓ.ord_le).unionSites X, dinf ((C.cells i hi).centre x) w ≤ 20 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n := by
    by_contra! h
    refine hxD ((hX.mem_stageLocalSeq_Ω hL 𝔫 (by omega)).2 ⟨by rwa [stageΩ_zero], 𝔫.mem_minimalDomain_of_distGE (by omega) ℓ.ord_le (distGE_singleton_right_iff.2 fun z hz ↦ ?_)⟩)
    have := h z (mem_compl.1 hz)
    rw [dinf_comm] at this
    omega
  have hside : (C.cells i hi).side ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ n :=
    (Nat.pow_le_pow_right C.L_pos hin.le).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
  have hwidth := 𝔫.twenty_mul_pow_le_M_mul_R hL n
  have hpos : 0 < C.L ^ 𝔫.cubeTest.eMc * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [mul_assoc] at hxw hwidth
  refine ⟨hin, fun y hy ↦ ?_⟩
  have hyx : dinf ((C.cells i hi).centre y) ((C.cells i hi).centre x) ≤ (C.cells i hi).side := by
    rcases mem_bondEnds.1 hxb with rfl | rfl <;> rcases mem_bondEnds.1 hy with rfl | rfl
    · rw [dinf_self]; exact Nat.zero_le _
    · rwa [dinf_comm]
    · exact hd
    · rw [dinf_self]; exact Nat.zero_le _
  have hyw := dinf_triangle ((C.cells i hi).centre y) ((C.cells i hi).centre x) w
  have hyX : (C.cells i hi).centre y ∈ (C.pi n ℓ.ord_le).unionSites X := by
    rcases mem_bondEnds.1 hy with rfl | rfl
    exacts [h₁, h₂]
  rw [mul_assoc]
  exact ⟨hX.mem_Ω_of_dinf_lt hyX hw (by omega), w, hw, by omega⟩

variable [NeZero N] [CompactSpace G.carrier] {κ : DensityConstants C G} {g : ℕ → ℝ} {heM₁ : κ.minimiser.eM₁ ≤ C.mT + C.k} {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {Cs cs ε : ℝ}

/-- **The configurations of `𝒦_X` and the configuration of the first stage** (Core, `lem:stage-test-action`, step (1) of the proof): the restriction of `U ∈ 𝒦_X` to `X ∩ W⁺` and `U^{(0)}` are a pair of `lem:two-minimisers`(ii) for the label localised to `X`.
Their data differ only on the bonds in `X ∩ W⁺` which are not bonds of the layers of the label. -/
theorem exists_isTwoMinimisersSetting_componentConfigs (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) {W : Data G C.toScales}
    (hV : IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 W) ε) {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε W) :
    ∃ B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → LieSpace κ.hG, κ.minimiser.IsTwoMinimisersSetting κ.hr κ.hG κ.eMc Kd (hS.stageSupport hX hL 0) (hX.stageLocalData hL (κ.stageNumbers g) 0 W) (Data.averages κ.hr U)
        (hX.stageMinimiser hL (κ.stageNumbers g) 0 W) (SupportField.restrict (ℓ.componentSupport X) U) B (fun i ↦ {b | ∃ hi : i ≤ C.k, b ∉ ℓ.toDomainSeq.layerBonds i hi ∧ (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X}) 0 (2 * (Cs * (κ.minimiser.B₃ * ε))) ∧
      SupportField.restrict (ℓ.componentSupport X) U ∈ regularFields (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) κ.hG (κ.minimiser.B₃ * ε) := by
  classical
  obtain ⟨e, he, D₂, W₂, V₂, U₂, hMc, hW₂, hagree, hreg₂, hdata, hmin₂, hax₂, rfl⟩ := hU
  set D := hX.stageLocalSeq hL (κ.stageNumbers g) 0 with hD
  have hε := hsm.ε_nonneg
  have hBε : 0 ≤ κ.minimiser.B₃ * ε := mul_nonneg κ.minimiser.B₃_nonneg hε
  have hδ := hsm.δ_nonneg
  have H := hS.minimiserHyp_stageLocalSeq hX hL 0
  have H₂ := hS.minimiserHyp hMc D₂ W₂
  have hε' : ε ≤ (κ.stageNumbers g).cubeTest.a₁v := hsm.ε_le.trans hS.a₁v_eq.ge
  have hn : 1 ≤ n := by have := hX.oldOrder_lt; omega
  -- the support and the domains
  have hWW : ℓ.componentSupport X ⊆ W₂.sites := (inter_subset_inter (ℓ.unionSites_subset_componentNbhd X) subset_rfl).trans hW₂
  have hiff : ∀ j, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ D₂.Ω j ↔ x ∈ ℓ.Ω j := fun j x hx ↦ by
    have hx' : x ∈ ℓ.componentNbhd X 1 := ℓ.unionSites_subset_componentNbhd X hx
    have h := Finset.ext_iff.1 (hagree j) x
    rwa [mem_inter, mem_inter, and_iff_left hx', and_iff_left hx'] at h
  have hΩ : ∀ j, D.Ω j ⊆ D₂.Ω j := fun j x hx ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [D₂.Ω_zero]; exact mem_univ x
    rcases Nat.lt_or_ge n j with hjn | hjn
    · rw [hD, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt hjn] at hx
      exact (notMem_empty _ hx).elim
    · obtain ⟨h₁, h₂⟩ := (hX.mem_stageLocalSeq_Ω hL (κ.stageNumbers g) hjn).1 hx
      rw [stageΩ_zero] at h₁
      exact (hiff j x (minimalDomain_subset hj h₂)).2 h₁
  -- `U` is regular on its support, and on `X ∩ W⁺`
  have hU₂reg := H₂.minimalOrbit.mem_regularFields_of_isMinimal hε hε' hreg₂ hmin₂
  have hUreg : ∀ x μ ν, ∀ j, j ≤ C.k → plaqCorners x μ ν ⊆ W₂.sites ∩ D₂.Ω j → (plaqDev (U₂.extend V₂.background) (x, μ, ν) : ℝ) ≤ κ.minimiser.B₃ * ε * (C.spacing 0 / C.spacing j) ^ 2 := fun x μ ν j hj h ↦
    plaqDev_extend_le_of_mem_regularFields D₂ κ.hG hBε hU₂reg _ hj h
  have hresreg : SupportField.restrict (ℓ.componentSupport X) (U₂.extend V₂.background) ∈ regularFields D (ℓ.componentSupport X) κ.hG (κ.minimiser.B₃ * ε) := by
    refine DomainSeq.regularFields_subset_of_Ω_subset _ _ hΩ _ _ _ (restrict_mem_regularFields_of_subset hWW ?_)
    rwa [SupportField.restrict_extend]
  have havg : IsRegularData κ.hr D (ℓ.componentSupport X) (Data.averages κ.hr (U₂.extend V₂.background)) (2 * ((C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * ε))) :=
    isRegularData_averages_extend_of_mem_regularFields κ.hr D H.two_mul_L_le H.hasCollar D₂ hΩ hWW κ.hG hBε hsm.isOperationClass.le_regAvgSmallConst hU₂reg _
  -- `U` is minimal for its own averages
  have hres : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X → ∀ B : GField G C.size,
      fieldAverage C.toScales κ.hr i hi ((SupportField.restrict (ℓ.componentSupport X) (U₂.extend V₂.background)).extend B) b.1 b.2 = Data.averages κ.hr (U₂.extend V₂.background) i b.1 b.2 := fun i hi b hb h₁ h₂ B ↦ by
    have := (H.containsLayerBlocks.averages_extend_eqOnLayers (hr := κ.hr) Subset.rfl (SupportField.restrict (ℓ.componentSupport X) (U₂.extend V₂.background)) B (U₂.extend V₂.background)).layer i hi b hb h₁ h₂
    rwa [SupportField.extend_restrict, Data.averages_apply_of_le _ _ hi] at this
  have hmin : IsMinimal κ.hr D (ℓ.componentSupport X) κ.hG (κ.stageNumbers g).cubeTest.a₀v (Data.averages κ.hr (U₂.extend V₂.background)) (SupportField.restrict (ℓ.componentSupport X) (U₂.extend V₂.background)) :=
    H₂.minimalOrbit.isMinimal_restrict_extend_of_Ω_subset H.minimalOrbit.criticalOrbit hΩ H₂.two_mul_L_le H.two_mul_L_le H₂.hasCollar H.hasCollar hWW H.containsLayerBlocks
      (ε₁ := max ε (2 * ((C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * ε)))) (hε.trans (le_max_left _ _)) (max_le hε' (hsm.averages_le.trans hS.a₁v_eq.ge)) (hreg₂.mono (le_max_left _ _)) (havg.mono (le_max_right _ _)) hmin₂
      fun i hi b hb h₁ h₂ ↦ hres i hi b hb h₁ h₂ _
  -- the averages of `U` on the bonds of the layers of the label are the data of the term
  have hℓbond : ∀ i (hi : i ≤ n), ∀ b ∈ ℓ.toDomainSeq.layerBonds i (hi.trans ℓ.ord_le), (C.cells i (hi.trans ℓ.ord_le)).centre b.2 ∈ ℓ.componentSupport X → (C.cells i (hi.trans ℓ.ord_le)).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X →
      fieldAverage C.toScales κ.hr i (hi.trans ℓ.ord_le) (U₂.extend V₂.background) b.1 b.2 = W i b.1 b.2 := fun i hi b hb h₁ h₂ ↦ by
    have hb₂ : b ∈ D₂.layerBonds i (hi.trans ℓ.ord_le) := by
      rw [DomainSeq.mem_layerBonds] at hb ⊢
      have hx := (mem_componentSupport.1 h₁).1
      have hy := (mem_componentSupport.1 h₂).1
      rwa [hiff _ _ hx, hiff _ _ hy, hiff _ _ hx, hiff _ _ hy]
    exact (hmin₂.1.2 i _ b hb₂ (hWW h₁) (hWW h₂)).trans (hdata i hi b (mem_inter.2 ⟨hb, Scales.mem_bondsMeeting.2 (Or.inl (mem_componentSupport.1 h₁).1)⟩))
  -- the averages of `U` against the data of `U^{(0)}`
  have hdev : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X →
      bondDeviation (Data.averages κ.hr (U₂.extend V₂.background) i) (hX.stageLocalData hL (κ.stageNumbers g) 0 W i) b ≤ ENNReal.ofReal (if b ∈ ℓ.toDomainSeq.layerBonds i hi then 0 else Cs * (κ.minimiser.B₃ * ε)) := fun i hi b hb h₁ h₂ ↦ by
    rw [Data.averages_apply_of_le _ _ hi]
    split_ifs with hbℓ
    · -- a bond of a layer of the label
      have hin : i ≤ n := by
        by_contra h
        rcases (ℓ.toDomainSeq.mem_layerBonds.1 hbℓ).1 with h' | h' <;>
        · rw [toDomainSeq_Ω, ℓ.Ω_of_lt i (by omega)] at h'
          exact notMem_empty _ h'
      have hbs : (b.1, b.2) ∈ (hX.stageSeq hL 0).layerBonds i hi := by
        rw [DomainSeq.mem_layerBonds] at hbℓ ⊢
        simpa only [stageSeq_Ω, stageΩ_zero, toDomainSeq_Ω] using hbℓ
      rw [bondDeviation_congr (hℓbond i hin b hbℓ h₁ h₂) (hX.stageLocalData_of_mem hL (κ.stageNumbers g) hi hbs), bondDeviation_self]
      exact bot_le
    · -- a bond near the complement of `X`, in `Ω_n`
      obtain ⟨hin, hends⟩ := hX.mem_Ω_of_notMem_layerBonds hL (κ.stageNumbers g) hb hbℓ (mem_componentSupport.1 h₁).1 (mem_componentSupport.1 h₂).1
      have hbs : (b.1, b.2) ∉ (hX.stageSeq hL 0).layerBonds i hi := by
        rw [DomainSeq.mem_layerBonds] at hbℓ ⊢
        simpa only [stageSeq_Ω, stageΩ_zero, toDomainSeq_Ω] using hbℓ
      set Y := (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.Ω n with hY
      have hYu : (C.cells n ℓ.ord_le).IsUnion Y := ((CubeGrid.isUnion_unionSites X).inter (ℓ.isUnion_Ω n le_rfl)).of_dvd (C.cells_side_dvd_pi _)
      have hYW : Y ⊆ ℓ.componentSupport X := fun x hx ↦ mem_componentSupport.2 ⟨(mem_inter.1 hx).1, ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support hn (ℓ.toDomainSeq.Ω_anti hn (mem_inter.1 hx).2))⟩
      have hYΩ : Y ⊆ D₂.Ω n := fun x hx ↦ (hiff n x (mem_inter.1 hx).1).2 (mem_inter.1 hx).2
      have hbY : b ∈ C.bondsWithin i hi Y := Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨(mem_componentSupport.1 h₁).1, (hends _ (mem_bondEnds.2 (Or.inl rfl))).1⟩, mem_inter.2 ⟨(mem_componentSupport.1 h₂).1, (hends _ (mem_bondEnds.2 (Or.inr rfl))).1⟩⟩
      have hst : hX.stageLocalData hL (κ.stageNumbers g) 0 W i b.1 b.2 = fieldAverage C.toScales κ.hr i hi (straightExt C.toScales n ℓ.ord_le (W n)) b.1 b.2 := by
        rw [hX.stageLocalData_of_notMem hL (κ.stageNumbers g) hi hbs, cubeData, dite_eq_left hi]
        rfl
      have ht : TransportRule.ofRetained C.toScales κ.hr κ.hG .mean = κ.𝔱 := by
        rw [TransportRule.ofRetained_mean]
        exact h𝔱.symm
      rw [bondDeviation_congr rfl hst, bondDeviation_comm, ← add_zero (Cs * _)]
      refine hs.bondDeviation_straightExt_le .mean hYu hBε hacs (fun x μ ρ hx ↦ hUreg x μ ρ n ℓ.ord_le (hx.trans (subset_inter (hYW.trans hWW) hYΩ))) (fun x hx k hk ↦ ?_) le_rfl (fun c hc ↦ ?_) hin.le hbY
      · rw [ht]
        exact hax₂ x k (hk.trans_le ((D₂.toDomSeq.mem_iff x n).1 (hYΩ hx)))
      · obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hc
        have hcℓ : c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le := ℓ.toDomainSeq.mem_layerBonds.2 ⟨Or.inl (mem_inter.1 hc₁).2, by rw [toDomainSeq_Ω, ℓ.Ω_of_lt _ n.lt_succ_self]; exact notMem_empty _, by rw [toDomainSeq_Ω, ℓ.Ω_of_lt _ n.lt_succ_self]; exact notMem_empty _⟩
        rw [bondDeviation_congr (hℓbond n le_rfl c hcℓ (hYW hc₁) (hYW hc₂)).symm rfl, bondDeviation_self]
        exact bot_le
  have hdevs : (Data.averages κ.hr (U₂.extend V₂.background)).DeviationOnLayersLe D (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 W) (Cs * (κ.minimiser.B₃ * ε)) := fun i hi b hb h₁ h₂ ↦
    (hdev i hi b hb h₁ h₂).trans (ENNReal.ofReal_le_ofReal (by split_ifs <;> [exact hδ; exact le_rfl]))
  obtain ⟨B, hB, hB₁, hB₂, hB₃⟩ := hdevs.exists_eqOnLayers_expMul_bondDeviation κ.hr κ.hG hδ hsm.δ_le
  have hπ := Real.pi_le_four
  have hV' := hV.mono hε'
  refine ⟨B, { fits := hS.fits hS.eMc_eq.ge (by norm_num) _, eMc_le := hS.eMc_eq.ge, twentySeven_le := le_rfl
               isCritical_left := ?_
               isCritical_right := hS.a₀v_eq ▸ H.minimalOrbit.isCritical_of_isMinimal (by positivity) (hsm.averages_le.trans hS.a₁v_eq.ge) havg hmin
               isRegularData := hV.mono hsm.ε_le_εStar, b₁_nonneg := le_rfl, b₂_nonneg := by positivity, eqOnLayers := hB
               norm_le_of_notMem := fun i hi b hb hbS ↦ ?_, norm_le_of_mem := fun i hi b _ _ ↦ (hB₁ i b).trans (mul_le_mul_of_nonneg_right (by linarith) hδ) }, hresreg⟩
  · rw [hX.stageMinimiser_eq hL _ H.toMinimiserUniquenessHyp, ← hS.a₀v_eq]
    exact H.minimalOrbit.isCritical_of_isMinimal hε hε' hV (H.isMinimal_axialMinimiser _ hV')
  · by_cases hbW : (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X
    · have hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi := by_contra fun h ↦ hbS ⟨hi, h, hbW⟩
      have h₀ := hdev i hi b hb hbW.1 hbW.2
      rw [ite_eq_left hbℓ, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h₀
      refine (hB₂ i b).trans_eq ?_
      rw [h₀]
      simp
    · rw [hB₃ i hi b hbW]
      simp

/-- **The weight of the far plaquettes** (Core, `lem:stage-test-action`, step (3) of the proof). -/
def _root_.CoreLean.WilsonLoop.CubeSystem.farWeight (C : CubeSystem) (δ₂ : ℝ) (m h n : ℕ) : ℝ :=
  6 * (C.L : ℝ) ^ 4 * (2 * m * (100 * (C.L * C.M * C.R (h + 1)) : ℝ) ^ 4) * Real.exp (-(δ₂ / 2 * (C.M * C.R n / 4)))

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The distance of the far plaquettes from the bonds which are not bonds of the layers of the label** (Core, `lem:stage-test-action`, step (3) of the proof): it is at least a quarter of the side of the cubes of `𝗋_n`, in the units of the layers. -/
theorem quarter_le_siteDist_of_mem_wilsonInnerSites (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) (hbase : p.1 ∈ ℓ.wilsonInnerSites X)
    {z : Site C.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi) (hbℓ : b ∉ ℓ.toDomainSeq.layerBonds i hi)
    (hbW₁ : (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X) (hbW₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X) {y : Site (C.cellNum i)} (hy : y ∈ bondEnds b) :
    (C.M * C.R n : ℝ) / 4 ≤ (hX.stageLocalSeq hL 𝔫 0).siteDist (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 0).toDomSeq z) ((C.cells i hi).centre y) := by
  set D := hX.stageLocalSeq hL 𝔫 0 with hD
  have hDn : D.Ω (n + 1) = ∅ := by rw [hD, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
  have hwidth : 784 * (C.L ^ 𝔫.cubeTest.eMc * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
    calc 784 * C.L ^ 𝔫.cubeTest.eMc ≤ C.L ^ 2 * C.L ^ 𝔫.cubeTest.eMc := Nat.mul_le_mul_right _ (by nlinarith only [hL])
      _ = C.L ^ (𝔫.cubeTest.eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos 𝔫.eMc_add_two_le
  obtain ⟨w, hw, hyw⟩ := ((hX.mem_Ω_of_notMem_layerBonds hL 𝔫 hb hbℓ (mem_componentSupport.1 hbW₁).1 (mem_componentSupport.1 hbW₂).1).2 y hy).2
  have h₁ := (mem_wilsonInnerSites.1 hbase).2 w (mem_compl.2 hw)
  have h₂ := dinf_le_one_of_mem_plaqCorners hp (mem_plaqCorners_self _ _ _) hz
  have h₃ : dinf z (SmallFieldBlocks.bc D.toDomSeq z) < C.L ^ D.toDomSeq.sc z := SmallFieldBlocks.dinf_bc_lt (S := D.toDomSeq) z
  have h₄ : C.L ^ D.toDomSeq.sc z ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos (D.le_of_mem_Ω hDn ((D.toDomSeq.mem_iff z _).2 le_rfl))
  have h₅ := dinf_triangle p.1 z w
  have h₆ := dinf_triangle z (SmallFieldBlocks.bc D.toDomSeq z) w
  have h₇ := dinf_triangle (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y) w
  have h₈ : C.L ^ n ≤ C.L ^ 𝔫.cubeTest.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have h₉ := pow_pos C.L_pos n
  rw [mul_assoc] at hyw
  have hd : C.M * C.R n * C.L ^ n ≤ 4 * dinf (SmallFieldBlocks.bc D.toDomSeq z) ((C.cells i hi).centre y) := by omega
  refine le_trans ?_ (D.dinf_div_pow_le_siteDist hDn _ _)
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast C.L_pos) _), div_mul_eq_mul_div, div_le_iff₀ (by norm_num), mul_comm _ (4 : ℝ)]
  exact_mod_cast hd

/-- **The plaquettes of a configuration of `𝒦_X` and of the first stage away from the complement of `X`** (Core, `lem:stage-test-action`, step (1) of the proof): at a plaquette based at an inner site, whose corners lie in layers of indices at least `j`, they differ by at most
`10C_c·2C_sB₃ε·e^{-δ₂MR_n/8}(a₀/a_j)²`. -/
theorem abs_plaqDev_sub_le_of_mem_componentConfigs (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hQ : κ.minimiser.TwoMinimisersComparison κ.hr κ.hG κ.eMc Kd Q) (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) {W : Data G C.toScales}
    (hV : IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 W) ε) {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε W)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn (ℓ.componentSupport X)) (hbase : p.1 ∈ ℓ.wilsonInnerSites X) {j : ℕ} (hj : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, j ≤ (hX.stageLocalSeq hL (κ.stageNumbers g) 0).toDomSeq.sc z) (E : GField G C.size) :
    |(plaqDev ((hX.stageMinimiser hL (κ.stageNumbers g) 0 W).extend E) p : ℝ) - plaqDev U p| ≤
      10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4))) * (2 * (Cs * (κ.minimiser.B₃ * ε)))) * (C.spacing 0 / C.spacing j) ^ 2 := by
  obtain ⟨B, hB, hreg⟩ := hX.exists_isTwoMinimisersSetting_componentConfigs hL hS h𝔱 hs hacs hsm hV hU
  have hreg₁ : hX.stageMinimiser hL (κ.stageNumbers g) 0 W ∈ regularFields (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) κ.hG (κ.minimiser.B₃ * ε) := by
    have H := hS.minimiserHyp_stageLocalSeq hX hL 0
    rw [hX.stageMinimiser_eq hL _ H.toMinimiserUniquenessHyp]
    exact (H.axialMinimiser_mem_constraintSet _ hsm.ε_nonneg (hsm.ε_le.trans hS.a₁v_eq.ge) hV).1
  have key := hQ.abs_plaqDev_sub_le hB (by rw [zero_add]; exact hsm.δ_le_room) hsm.isOperationClass hreg₁ hreg hp hj (d := C.M * C.R n / 4) (fun z hz i hi b hb hbS y hy ↦ by
    obtain ⟨_, hbℓ, hbW₁, hbW₂⟩ := hbS
    exact hX.quarter_le_siteDist_of_mem_wilsonInnerSites hL (κ.stageNumbers g) (mem_plaquettesIn.1 hp).1.ne hbase hz hb hbℓ hbW₁ hbW₂ hy) E U
  rw [zero_add] at key
  exact (congrArg (fun F : GField G C.size ↦ |(plaqDev ((hX.stageMinimiser hL (κ.stageNumbers g) 0 W).extend E) p : ℝ) - plaqDev F p|) (SupportField.extend_restrict (D := ℓ.componentSupport X) U).symm).le.trans key

/-- **The actions of a configuration of `𝒦_X` and of the first stage on the far plaquettes** (Core, `lem:stage-test-action`, steps (1) and (3) of the proof): on plaquettes based in `X` outside `W_h`, at a distance of at least half the side of the cubes of `𝗋_n` from the complement of `X`. -/
theorem abs_far_action_sub_le (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hS : (κ.stageNumbers g).MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc) (h𝔱 : (κ.stageNumbers g).UsesMeanTransports)
    (hQ : κ.minimiser.TwoMinimisersComparison κ.hr κ.hG κ.eMc Kd Q) (hs : IsAxialStraightConstants κ.hr κ.hG Cs cs) (hacs : κ.minimiser.B₃ * ε ≤ cs) (hsm : κ.minimiser.IsStageComparison Kd Q κ.eMc ε (Cs * (κ.minimiser.B₃ * ε))) {W : Data G C.toScales}
    (hV : IsRegularData κ.hr (hX.stageLocalSeq hL (κ.stageNumbers g) 0) (ℓ.componentSupport X) (hX.stageLocalData hL (κ.stageNumbers g) 0 W) ε) {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X κ heM₁ ε W)
    {Pl : Finset (Site C.size × Fin 4 × Fin 4)} (hPl : Pl ⊆ plaquettesIn (ℓ.componentSupport X)) (hPl' : ∀ p ∈ Pl, p.1 ∉ ℓ.nearSites X P.toOperationParams) (E : GField G C.size) :
    |regionAction (fun _ ↦ 1) Pl ((hX.stageMinimiser hL (κ.stageNumbers g) 0 W).extend E).toConfig - regionAction (fun _ ↦ 1) Pl U.toConfig| ≤
      10 * Q.Cc * (κ.minimiser.B₃ * ε) * (2 * (Cs * (κ.minimiser.B₃ * ε))) * C.farWeight Q.δ₂ P.depth (P.oldOrder n) n := by
  classical
  obtain ⟨B, hB, hreg⟩ := hX.exists_isTwoMinimisersSetting_componentConfigs hL hS h𝔱 hs hacs hsm hV hU
  set D := hX.stageLocalSeq hL (κ.stageNumbers g) 0 with hD
  have hBε : 0 ≤ κ.minimiser.B₃ * ε := mul_nonneg κ.minimiser.B₃_nonneg hsm.ε_nonneg
  have hreg₁ : hX.stageMinimiser hL (κ.stageNumbers g) 0 W ∈ regularFields D (ℓ.componentSupport X) κ.hG (κ.minimiser.B₃ * ε) := by
    have H := hS.minimiserHyp_stageLocalSeq hX hL 0
    rw [hX.stageMinimiser_eq hL _ H.toMinimiserUniquenessHyp]
    exact (H.axialMinimiser_mem_constraintSet _ hsm.ε_nonneg (hsm.ε_le.trans hS.a₁v_eq.ge) hV).1
  have hDn : D.Ω (n + 1) = ∅ := by rw [hD, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self]
  -- the bases of the plaquettes
  have hbase : ∀ p ∈ Pl, p.1 ∈ ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0 := fun p hp ↦ by
    have hpX := (mem_componentSupport.1 ((mem_plaquettesIn.1 (hPl hp)).2 (mem_plaqCorners_self _ _ _))).1
    have h := hPl' p hp
    simp only [nearSites, mem_filter, not_and, not_or, not_not] at h
    exact mem_sdiff.2 ⟨(h hpX).2, (h hpX).1⟩
  have key := hQ.abs_action_sub_le_sum hB (by rw [zero_add]; exact hsm.δ_le_room) hsm.isOperationClass hreg₁ hreg (Pl := Pl) hPl (fun _ ↦ 1) (j := D.plaqMinLayer) (fun p _ z hz ↦ DomainSeq.plaqMinLayer_le_sc _ hz)
    (d := fun _ ↦ C.M * C.R n / 4) (fun p hp z hz i hi b hb hbS y hy ↦ by
      obtain ⟨_, hbℓ, hbW₁, hbW₂⟩ := hbS
      exact hX.quarter_le_siteDist_of_mem_wilsonInnerSites hL (κ.stageNumbers g) (mem_plaquettesIn.1 (hPl hp)).1.ne (mem_sdiff.1 (hbase p hp)).1 hz hb hbℓ hbW₁ hbW₂ hy) E U
  refine (congrArg (fun F : GField G C.size ↦ |regionAction (fun _ ↦ 1) Pl ((hX.stageMinimiser hL (κ.stageNumbers g) 0 W).extend E).toConfig - regionAction (fun _ ↦ 1) Pl F.toConfig|) (SupportField.extend_restrict (D := ℓ.componentSupport X) U).symm).le.trans (key.trans ?_)
  have hc : 0 ≤ 10 * Q.Cc * (κ.minimiser.B₃ * ε) := mul_nonneg (mul_nonneg (by norm_num) Q.Cc_nonneg) hBε
  have hE := (Real.exp_pos (-(Q.δ₂ / 2 * (C.M * C.R n / 4 : ℝ)))).le
  have hcount : ∑ p ∈ Pl, |(1 : ℝ)| * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 4 ≤ 6 * (C.L : ℝ) ^ 4 * (2 * P.depth * (100 * (C.L * C.M * C.R (P.oldOrder n + 1)) : ℝ) ^ 4) :=
    (D.sum_abs_mul_plaqMinLayer_le (fun p hp ↦ (mem_plaquettesIn.1 (hPl hp)).1) (ζ := fun _ ↦ 1) (fun _ _ ↦ abs_one.le) (W := ℓ.wilsonInnerSites X \ ℓ.oldNbhd X (P.oldOrder n) 0) fun p hp _ ↦ hbase p hp).trans
      (mul_le_mul_of_nonneg_left (hX.scaledSiteCount_sdiff_oldNbhd_le hL (κ.stageNumbers g) Subset.rfl) (by positivity))
  calc _ = 10 * Q.Cc * (κ.minimiser.B₃ * ε) * (2 * (Cs * (κ.minimiser.B₃ * ε))) * ((∑ p ∈ Pl, |(1 : ℝ)| * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 4) * Real.exp (-(Q.δ₂ / 2 * (C.M * C.R n / 4 : ℝ)))) := by
        rw [mul_assoc _ (2 * (Cs * (κ.minimiser.B₃ * ε))), sum_mul]
        refine congrArg _ ((sum_congr rfl fun p _ ↦ ?_).trans (mul_sum _ _ _).symm)
        rw [abs_one]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount hE) (mul_nonneg hc (mul_nonneg zero_le_two hsm.δ_nonneg))

end Label.IsSmallOld

end CoreLean.WilsonLoop

end
