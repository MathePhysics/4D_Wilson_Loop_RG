module

public import CoreLean.WilsonLoop.Core.OuterNearSource
public import CoreLean.WilsonLoop.Core.ThirdOuterRows

/-!
# The layers of the sequences of the links in a component

Core, `def:reduced-regions`, `lem:third-sequence`: how the layers of the old sequence, of the refinement on `Y₁ ∖ 𝒲₂`, and of the label are related in the components and next to the old region, for the comparison of the averages of the second and of the third configuration.

* `Label.AreSmallOld.sc_chainOldSeq_le_of_sc_le`: at a site of a component in a layer `≤ h` of the label the layer of the old sequence is at most `h + 1`.
* `Label.AreSmallOld.sc_le_oldOrder_of_sc_commonSeqOn_le`: in the interior of a component the layer `h` of the refinement lies in the layers `≤ h` of the label.
* `Label.AreSmallOld.notMem_outerSeqOn_of_notMem_commonSeqOn`: next to the old region the domains of the second link are those of the refinement.
* `Label.IsSmallOld.le_baseOrder_of_mem_boxBonds`: a bond of the box which meets the domain of its layer in the label is of a layer `≤ n₀`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Label Cubes Blocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- **The old layers next to the old region** (Core, `def:reduced-regions`): the reduced region of the layer `h + 2` contains the sites of the component which lie outside `Ω_{h+1}`. -/
theorem Label.AreSmallOld.sc_chainOldSeq_le_of_sc_le (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hsc : ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n) :
    (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ P.oldOrder n + 1 := by
  have hX' := h𝒳 X hX
  have hb := hX'.isActive.oldOrder_lt_baseOrder
  have hbn := hX'.isActive.baseOrder_add_one_lt
  refine DomainSeq.sc_le_of_notMem fun h ↦ ?_
  have h₁ : x ∈ ℓ.chainOldΩ P 𝒳 (P.oldOrder n + 1 + 1) := h
  rw [mem_chainOldΩ_iff h𝒳 hX hx, mem_reducedΩ_iff_of_mem_unionSites (by omega) hx] at h₁
  have hxΩ : x ∉ ℓ.Ω (P.oldOrder n + 1) := fun h' ↦ by
    have := (ℓ.le_sc_iff).2 h'
    omega
  have h₂ : x ∈ ℓ.oldNbhd X (P.oldOrder n) 8 := by
    rw [← hX'.sdiff_Ω (P.oldOrder n) le_rfl hX'.oldOrder_lt]
    exact mem_sdiff.2 ⟨hx, hxΩ⟩
  have h₃ : x ∈ ℓ.oldNbhd X (P.oldOrder n + 1) 0 := hX'.oldNbhd_subset_oldNbhd_succ le_rfl (by omega) (by norm_num) h₂
  rcases Nat.lt_or_ge (P.oldOrder n + 1) (P.baseOrder C n) with h' | h'
  · rw [reducedRegion_of_le_baseOrder (by omega) (by omega) (by omega)] at h₁
    exact h₁ (oldNbhd_mono (Nat.zero_le 3) h₃)
  · have e : P.oldOrder n + 1 = P.baseOrder C n := by omega
    rw [e, hX'.reducedRegion_baseOrder_add_one, ← e] at h₁
    exact h₁ (oldNbhd_mono (Nat.zero_le 1) h₃)

/-- **The layer `h` of the refinement in the interior of a component** (Core, `lem:third-sequence`): above the order `h` the refinement has the domains of the label there. -/
theorem Label.AreSmallOld.sc_le_oldOrder_of_sc_commonSeqOn_le (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔫 : StageNumbers C G) (hL : 28 ≤ C.L) {Y₁ : Finset (Site C.size)} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {x : Site C.size}
    (hx : x ∈ ℓ.componentInterior X) (hsc : (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.sc x ≤ P.oldOrder n) : ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n := by
  by_contra! h
  have hxΩ : x ∈ ℓ.Ω (P.oldOrder n + 1) := (ℓ.le_sc_iff).1 h
  have hin : P.oldOrder n + 1 ≤ n := (h𝒳 X hX).oldOrder_lt
  have hmin : x ∈ minimalΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ Y₁ n (P.oldOrder n + 1) := by
    rw [minimalΩ_of_le hin]
    refine C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.toBoundaryParams.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (fun w hw ↦ ?_) hin
    have := distGE_componentInterior X 1 x hx w (mem_compl.2 fun h' ↦ mem_compl.1 hw (hXY h'))
    omega
  have hcut : x ∈ cutΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ ℓ.Ω (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n) (P.oldOrder n + 1) := by
    rw [cutΩ_of_gt (Nat.lt_succ_self _)]
    exact hxΩ
  have hcom : x ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω (P.oldOrder n + 1) := mem_inter.2 ⟨hcut, hmin⟩
  have := ((h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq.mem_iff x _).1 hcom
  omega

/-- **Next to the old region the domains of the second link are those of the refinement** (Core, `lem:third-sequence`), up to the order `h`. -/
theorem Label.AreSmallOld.notMem_outerSeqOn_of_notMem_commonSeqOn (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔫 : StageNumbers C G) (hL : 28 ≤ C.L) {Y₁ Y₂ : Finset (Site C.size)} (hYX : ∀ X ∈ 𝒳, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) {i : ℕ} (hih : i < P.oldOrder n)
    {z : Site C.size} (hz : z ∉ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω (i + 1)) (hzY : z ∈ Y₁) (hzn : z ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n))) : z ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (i + 1) := by
  intro h
  obtain ⟨hcut, hm⟩ : z ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (i + 1) ∧ z ∈ minimalΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ Y₂ n (i + 1) := mem_inter.1 h
  have hin : i + 1 ≤ n := by
    by_contra h'
    rw [minimalΩ_of_lt (not_le.1 h')] at hm
    exact notMem_empty z hm
  obtain ⟨X, hX, hzX⟩ := mem_chainNbhd.1 (h𝒳.siteNbhd_chainNbhd_subset_chainNbhd hL 𝔫.eMc_add_two_le (siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 9)) hzn))
  have hbox := (h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox hzX
  have hXY := hYX X hX ⟨z, mem_inter.2 ⟨(h𝒳 X hX).oldNbhd_subset_unionSites le_rfl (h𝒳 X hX).oldOrder_lt (by norm_num) hzX, hzY⟩⟩
  refine hz (mem_inter.2 ⟨?_, ?_⟩)
  · have h₁ : z ∈ cutΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ (ℓ.chainOldΩ P 𝒳) (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n) (i + 1) := hcut
    change z ∈ cutΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ ℓ.Ω (ℓ.chainOuterRegion P 𝒳) ∅ (P.oldOrder n) (i + 1)
    rw [cutΩ_of_le (by omega)] at h₁ ⊢
    rwa [chainOldΩ_of_le_oldOrder (by omega)] at h₁
  · change z ∈ minimalΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ Y₁ n (i + 1)
    rw [minimalΩ_of_le hin]
    exact C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.toBoundaryParams.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (fun w hw ↦ by have := (h𝒳 X hX).distGE_treatedBox_compl z hbox w (mem_compl.2 fun h' ↦ mem_compl.1 hw (hXY h')); omega) hin

/-- **The bonds of the box in the layers of the label** (Core, `def:reduced-regions`): the box is `W_{n₀}^{∼4}`, and `X ∖ Ω_{n₀+1} = W_{n₀}^{∼8}`. -/
theorem Label.IsSmallOld.le_baseOrder_of_mem_boxBonds {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ hX.boxBonds hL i hi) (hbΩ : b ∈ C.bondsMeeting i hi (ℓ.Ω i)) : i ≤ P.baseOrder C n := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  obtain ⟨w, hw, hwΩ⟩ : ∃ w, (w = b.2 ∨ w = b.2 + unit _ b.1) ∧ (C.cells i hi).centre w ∈ ℓ.Ω i := by
    rcases Scales.mem_bondsMeeting.1 hbΩ with h | h
    · exact ⟨b.2, .inl rfl, h⟩
    · exact ⟨b.2 + unit _ b.1, .inr rfl, h⟩
  have hin : i ≤ n := by
    by_contra h
    rw [ℓ.Ω_of_lt _ (not_le.1 h)] at hwΩ
    exact notMem_empty _ hwΩ
  refine not_lt.1 fun hlt ↦ ?_
  obtain ⟨u, hu, huB⟩ : ∃ u, (u = b.2 ∨ u = b.2 + unit _ b.1) ∧ (C.cells i hi).centre u ∈ ℓ.treatedBox P X := by
    rcases Scales.mem_bondsMeeting.1 ((hX.mem_boxBonds hL).1 hb).2.1 with h | h
    · exact ⟨b.2, .inl rfl, (mem_sdiff.1 h).1⟩
    · exact ⟨b.2 + unit _ b.1, .inr rfl, (mem_sdiff.1 h).1⟩
  have hd : dinf ((C.cells i hi).centre u) ((C.cells i hi).centre w) ≤ C.L ^ i := by
    have h := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · rw [dinf_self]; exact Nat.zero_le _
    · exact h
    · rw [dinf_comm]; exact h
    · rw [dinf_self]; exact Nat.zero_le _
  have hside : C.L ^ i ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hin
  have hM : C.L ^ n < C.M * C.L ^ n := by
    have h₁ : 2 ≤ C.M := by
      have k₁ : C.eM ≠ 0 := by have := C.eM₂_add_two_le; omega
      have k₂ : C.L ≤ C.L ^ C.eM := Nat.le_self_pow k₁ C.L
      rw [CubeSystem.M]
      omega
    have h₂ : 0 < C.L ^ n := pow_pos C.L_pos _
    calc C.L ^ n < 2 * C.L ^ n := by omega
      _ ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ h₁
  have hw8 : (C.cells i hi).centre w ∈ ℓ.oldNbhd X (P.baseOrder C n) 8 := by
    by_contra h
    have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := P.baseOrder C n) (by omega) 4 4 _ huB _ (mem_compl.2 h)
    rw [hX.M_mul_R_mul_pow_baseOrder_succ_eq] at h₁
    omega
  rw [← hX.sdiff_Ω (P.baseOrder C n) h1.le (by omega)] at hw8
  exact (mem_sdiff.1 hw8).2 (ℓ.toDomainSeq.Ω_anti hlt hwΩ)

end CoreLean.WilsonLoop

end
