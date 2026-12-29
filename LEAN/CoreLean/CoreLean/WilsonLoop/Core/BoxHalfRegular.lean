module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.LastTestsSupports
public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.BoxLayerPoints

/-!
# The regularity of the data near the old region

The data `D_h` of `def:box-fluctuation`(v) are the data of the last stage on the bonds with an end in `W_h^{∼1}`, and `1` on the others. They are regular if those of the last stage are, and these are near `1` on
the bonds of the box next to `W_h^{∼1}` (Core, the proof of `prop:operation-failures`, (h)).

* `Label.IsSmallOld.isRegularData_boxHalfData_of_norm_le`: the bound.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The data `D_h` are regular** (Core, the proof of `prop:operation-failures`, (h)): let the data of the last stage of `W'` be regular with `ε₁`, and let `W'` be within `t` of `1` on the bonds of
the scale `h` in `W_h^{∼2}` with no end in `W_h^{∼1}`. Then `D_h` is regular with `ε₁ + 4t`. -/
theorem Label.IsSmallOld.isRegularData_boxHalfData_of_norm_le (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {W' : Data G C.toScales} {ε₁ t : ℝ} (hε₁ : 0 ≤ ε₁) (ht : 0 ≤ t)
    (h : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (hX.stageLocalData hL 𝔫 P.depth W') ε₁)
    (hW' : ∀ (hh : P.oldOrder n ≤ C.k), ∀ b ∈ C.bondsWithin (P.oldOrder n) hh (ℓ.oldNbhd X (P.oldOrder n) 2), b ∉ C.bondsMeeting (P.oldOrder n) hh (ℓ.oldNbhd X (P.oldOrder n) 1) →
      bondDeviation (W' (P.oldOrder n)) 1 b ≤ ENNReal.ofReal t) :
    IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X W') (ε₁ + 4 * t) := by
  have hhn := hX.oldOrder_lt
  have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc := 𝔫.two_mul_L_le_mul_pow_eMc
  intro j hj p hp hpS
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  have hjh : j ≤ P.oldOrder n := by
    by_contra hlt'
    rw [show (ℓ.boxHalfSeq P X 𝔫).Ω j = ∅ from DomainSeq.localisedSeq_Ω_of_lt (not_le.1 hlt')] at hzΩ
    exact notMem_empty _ hzΩ
  -- the regions are unions of cells
  have hU : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ P.oldOrder n + 1 → ∀ k, (C.cells i hi).IsUnion (ℓ.oldNbhd X (P.oldOrder n) k) := fun i hi hih k =>
    (isUnion_oldNbhd hhn k).of_dvd (by
      rw [CubeSystem.r_side]
      exact (pow_dvd_pow C.L hih).trans (Nat.dvd_mul_left _ _))
  have hcor : ∀ {y : Site (C.cellNum j)}, y ∈ plaqCorners p.1 p.2.1 p.2.2 → (C.cells j hj).centre y ∈ DomainSeq.plaqCornerSites j hj p := fun hy => DomainSeq.centre_mem_plaqCornerSites_of_mem hj hy
  by_cases hQ : ∃ x ∈ DomainSeq.plaqCornerSites j hj p, x ∈ ℓ.oldNbhd X (P.oldOrder n) 1
  · obtain ⟨x₀, hx₀, hx₀Q⟩ := hQ
    have h2 : ∀ x ∈ DomainSeq.plaqCornerSites j hj p, x ∈ ℓ.oldNbhd X (P.oldOrder n) 2 := fun x hx => hX.mem_oldNbhd_two_of_dinf_le hx₀Q
      ((Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne (C.plaqCornerSites_subset_plaqCells hj p hx) (C.plaqCornerSites_subset_plaqCells hj p hx₀)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hjh)))
    -- the domains near the old region
    have hΩ : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, ∀ i ≤ P.oldOrder n + 1, (x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω i ↔ x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i) ∧
        (x ∈ (hX.stageSeq hL P.depth).Ω i ↔ x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i) := fun x hx i hi => by
      have hx3 := oldNbhd_mono (show 2 ≤ 3 by norm_num) hx
      rcases hi.eq_or_lt with rfl | hi
      · have h1 : x ∉ (hX.stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n + 1) := disjoint_left.1 (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫) hx3
        have h3 : x ∉ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n + 1) := by rw [boxHalfSeq_Ω_succ_oldOrder]; exact notMem_empty _
        have h4 : x ∉ (hX.stageSeq hL P.depth).Ω (P.oldOrder n + 1) := fun h => by
          rw [stageSeq_Ω, stageΩ_depth hX.depth_le] at h
          exact (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) (hX.oldNbhd_subset_unionSites le_rfl hhn (by norm_num) hx3)).1 h (hX.reducedRegion_oldOrder_add_one ▸ hx3)
        exact ⟨iff_of_false h3 h1, iff_of_false h4 h1⟩
      · have hi := Nat.lt_succ_iff.1 hi
        rw [hX.mem_boxHalfSeq_Ω_iff_mem_reducedΩ hL 𝔫 hi hx, stageSeq_Ω, stageΩ_depth hX.depth_le, reducedΩ_of_le_oldOrder hi, hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 hi hx3]
        exact ⟨Iff.rfl, Iff.rfl⟩
    have hp' : p ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerPlaquettes j hj := (DomainSeq.mem_layerPlaquettes _).2
      ⟨hlt, ⟨z, hz, ((hΩ z (h2 z hz) j (by omega)).1).1 hzΩ⟩, fun x hx hxΩ => hno x hx (((hΩ x (h2 x hx) (j + 1) (by omega)).1).2 hxΩ)⟩
    have hpX : DomainSeq.plaqCornerSites j hj p ⊆ ℓ.componentSupport X := fun x hx =>
      mem_componentSupport.2 ⟨hX.oldNbhd_subset_unionSites le_rfl hhn (by norm_num) (h2 x hx), (mem_inter.1 (hpS hx)).2⟩
    refine (GField.plaqDev_le_add_of_bondDeviation_le ht fun b hb => ?_).trans (add_le_add (h j hj p hp' hpX) le_rfl)
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have hc₁ := hcor hb₁
    have hc₂ := hcor hb₂
    have hstage : ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ P.oldOrder n → ∀ c ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre c.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 2 →
        (C.cells i hi).centre (c.2 + unit _ c.1) ∈ ℓ.oldNbhd X (P.oldOrder n) 2 → hX.stageLocalData hL 𝔫 P.depth W' i c.1 c.2 = W' i c.1 c.2 := fun i hi hih c hc h₁ h₂ => by
      obtain ⟨e₁, e₂, e₃⟩ := (DomainSeq.mem_layerBonds _).1 hc
      refine Data.piecewise_apply_of_mem hi ((DomainSeq.mem_layerBonds _).2 ⟨?_, fun h => e₂ (((hΩ _ h₁ (i + 1) (by omega)).2).1 h), fun h => e₃ (((hΩ _ h₂ (i + 1) (by omega)).2).1 h)⟩)
      exact e₁.imp ((hΩ _ h₁ i (by omega)).2).2 ((hΩ _ h₂ i (by omega)).2).2
    by_cases hbΩ : (C.cells j hj).centre b.2 ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j ∨ (C.cells j hj).centre (b.2 + unit _ b.1) ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j
    · have hbΩ' : (C.cells j hj).centre b.2 ∈ (ℓ.boxHalfSeq P X 𝔫).Ω j ∨ (C.cells j hj).centre (b.2 + unit _ b.1) ∈ (ℓ.boxHalfSeq P X 𝔫).Ω j :=
        hbΩ.imp ((hΩ _ (h2 _ hc₁) j (by omega)).1).2 ((hΩ _ (h2 _ hc₂) j (by omega)).1).2
      have hbl : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj := (DomainSeq.mem_layerBonds _).2
        ⟨hbΩ, fun h => hno _ hc₁ (((hΩ _ (h2 _ hc₁) (j + 1) (by omega)).1).2 h), fun h => hno _ hc₂ (((hΩ _ (h2 _ hc₂) (j + 1) (by omega)).1).2 h)⟩
      have e₁ := dataPlaqField_apply_of_mem 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfData P X W') hj hbΩ'
      have e₂ := (dataPlaqField_apply_of_mem 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (hX.stageLocalData hL 𝔫 P.depth W') hj hbΩ).trans (hstage j hj hjh b hbl (h2 _ hc₁) (h2 _ hc₂))
      by_cases hbQ : b ∈ C.bondsMeeting j hj (ℓ.oldNbhd X (P.oldOrder n) 1)
      · have e₃ : ℓ.boxHalfData P X W' j b.1 b.2 = W' j b.1 b.2 := boxHalfData_of_mem hj hbQ
        rw [bondDeviation, e₁, e₂, e₃]
        exact (bondDeviation_self (W' j) b).trans_le zero_le
      · have e₃ : ℓ.boxHalfData P X W' j b.1 b.2 = 1 := boxHalfData_of_notMem hj hbQ
        -- the scale is `h`
        have hjeq : j = P.oldOrder n := by
          refine hjh.antisymm (not_lt.1 fun hlt' => hbQ (Scales.mem_bondsMeeting.2 (Or.inl ?_)))
          have h3 : (C.cells j hj).centre b.2 ∉ ℓ.Ω (j + 1) := fun h => ((DomainSeq.mem_layerBonds _).1 hbl).2.1
            ((hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 (Nat.succ_le_of_lt hlt') (oldNbhd_mono (by norm_num) (h2 _ hc₁))).2 h)
          exact oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
            ⟨hX.oldNbhd_subset_unionSites le_rfl hhn (by norm_num) (h2 _ hc₁), fun h => h3 (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hlt') h)⟩))
        subst hjeq
        have h4 := hW' hj b (Scales.mem_bondsWithin.2 ⟨h2 _ hc₁, h2 _ hc₂⟩) hbQ
        rw [bondDeviation_comm] at h4
        rw [bondDeviation, e₁, e₂, e₃]
        exact h4
    · -- the averages are those of the same data
      cases j with
      | zero => exact absurd (Or.inl (by rw [DomainSeq.Ω_zero]; exact mem_univ _)) hbΩ
      | succ i =>
        have hbΩ' : ¬ ((C.cells (i + 1) hj).centre b.2 ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (i + 1) ∨ (C.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (i + 1)) := fun h =>
          hbΩ (h.imp ((hΩ _ (h2 _ hc₁) (i + 1) (by omega)).1).1 ((hΩ _ (h2 _ hc₂) (i + 1) (by omega)).1).1)
        obtain ⟨y, μ, ν⟩ := p
        obtain ⟨q, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hz
        have hsub := (hX.stageLocalSeq hL 𝔫 P.depth).bondCells_subset_sdiff hRM hj (not_or.1 hbΩ).1 (not_or.1 hbΩ).2 (((hΩ _ (h2 _ hz) (i + 1) (by omega)).1).1 hzΩ)
          (DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₁ hz) (DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₂ hz)
        have hc2 : ∀ x ∈ C.toScales.bondCells hj b, x ∈ ℓ.oldNbhd X (P.oldOrder n) 2 := fun x hx => by
          refine ((hU (i + 1) hj (by omega) 2).mem_iff_centre x).2 ?_
          rcases Scales.mem_bondCells.1 hx with e | e
          · rw [e]; exact h2 _ hc₁
          · rw [e]; exact h2 _ hc₂
        have key : dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.boxHalfData P X W') (i + 1) hj b.1 b.2 =
            dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (hX.stageLocalData hL 𝔫 P.depth W') (i + 1) hj b.1 b.2 := by
          refine dataPlaqField_succ_apply_congr_of_notMem 𝔫.cubeTest.hr _ hj (C.toScales.isUnion_bondCells hj b) hbΩ (C.toScales.centre_mem_bondCells_left hj b)
            (C.toScales.centre_mem_bondCells_right hj b) (eqOnBondsIn_toConfig_iff.2 fun c hc => ?_)
          obtain ⟨hc₁', hc₂'⟩ := mem_bondsIn.1 hc
          rw [CubeGrid.mem_pointsIn] at hc₁' hc₂'
          have g₁ := mem_sdiff.1 (hsub hc₁')
          have g₂ := mem_sdiff.1 (hsub hc₂')
          have g₃ : (C.cells i (by omega)).centre c.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := by
            have h3 : (C.cells i (by omega)).centre c.2 ∉ ℓ.Ω (i + 1) := fun h => g₁.2 ((hX.mem_stageLocalSeq_depth_Ω_iff hL 𝔫 hjh (oldNbhd_mono (by norm_num) (hc2 _ hc₁'))).2 h)
            exact oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
              ⟨hX.oldNbhd_subset_unionSites le_rfl hhn (by norm_num) (hc2 _ hc₁'), fun h => h3 (ℓ.toDomainSeq.Ω_anti hjh h)⟩))
          exact (boxHalfData_of_mem (by omega) (Scales.mem_bondsMeeting.2 (Or.inl g₃))).trans
            (hstage i (by omega) (by omega) c ((DomainSeq.mem_layerBonds _).2 ⟨Or.inl g₁.1, g₁.2, g₂.2⟩) (hc2 _ hc₁') (hc2 _ hc₂')).symm
        have e₁ : dataPlaqField 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfData P X W') (i + 1) hj b.1 b.2 =
            dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (hX.stageLocalData hL 𝔫 P.depth W') (i + 1) hj b.1 b.2 := by
          rw [← key, dataPlaqField_succ_apply_of_not_mem _ _ _ hj hbΩ', dataPlaqField_succ_apply_of_not_mem _ _ _ hj hbΩ]
        rw [bondDeviation, e₁]
        exact (bondDeviation_self (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (hX.stageLocalData hL 𝔫 P.depth W') (i + 1) hj) b).trans_le zero_le
  · -- no corner in `W_h^{∼1}`: the data are `1`
    push Not at hQ
    have h1 : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) univ (1 : Data G C.toScales) 0 := isRegularData_one _ _ _
    have hfield : EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfData P X W') j hj)
        (dataPlaqField 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (1 : Data G C.toScales) j hj) := fun b hb => by
      obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
      by_cases hbΩ : (C.cells j hj).centre b.2 ∈ (ℓ.boxHalfSeq P X 𝔫).Ω j ∨ (C.cells j hj).centre (b.2 + unit _ b.1) ∈ (ℓ.boxHalfSeq P X 𝔫).Ω j
      · rw [dataPlaqField_apply_of_mem _ _ _ hj hbΩ, dataPlaqField_apply_of_mem _ _ _ hj hbΩ]
        exact boxHalfData_of_notMem hj fun h => (Scales.mem_bondsMeeting.1 h).elim (hQ _ (hcor hb₁)) (hQ _ (hcor hb₂))
      · cases j with
        | zero => exact absurd (Or.inl (by rw [DomainSeq.Ω_zero]; exact mem_univ _)) hbΩ
        | succ i =>
          have hc2 : ∀ x ∈ C.toScales.bondCells hj b, x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun x hx h => by
            have h3 := ((hU (i + 1) hj (by omega) 1).mem_iff_centre x).1 h
            rcases Scales.mem_bondCells.1 hx with e | e
            · rw [e] at h3; exact hQ _ (hcor hb₁) h3
            · rw [e] at h3; exact hQ _ (hcor hb₂) h3
          refine dataPlaqField_succ_apply_congr_of_notMem 𝔫.cubeTest.hr _ hj (C.toScales.isUnion_bondCells hj b) hbΩ (C.toScales.centre_mem_bondCells_left hj b)
            (C.toScales.centre_mem_bondCells_right hj b) (eqOnBondsIn_toConfig_iff.2 fun c hc => ?_)
          obtain ⟨hc₁', hc₂'⟩ := mem_bondsIn.1 hc
          rw [CubeGrid.mem_pointsIn] at hc₁' hc₂'
          exact boxHalfData_of_notMem (by omega) fun h => (Scales.mem_bondsMeeting.1 h).elim (hc2 _ hc₁') (hc2 _ hc₂')
    rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 hfield)]
    exact (h1 j hj p hp (subset_univ _)).trans (by positivity)

end CoreLean.WilsonLoop
