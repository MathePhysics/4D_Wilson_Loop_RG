module

public import CoreLean.WilsonLoop.Core.ChainPairSource
public import CoreLean.WilsonLoop.Core.ComplexAveragesOne
public import CoreLean.WilsonLoop.Core.GluedSidesNear

/-!
# The averages of the glued configuration of the third field

Core, `eq:third-constraint`, "The averages of `𝖢₂`". The configuration of the pair of the third field is the second configuration `c₂` on the bonds of `𝒴` and the configuration `U₂` of the fields of the term on the other bonds, with values in `GL_N(ℂ)`. On a bond of the layers of the label in a component its average is the datum
of the inner problem, that is the field of the term next to the old region and `1` next to the surface `∂𝒲₂`, or the blocks of the bond lie outside `𝒲₂` and it is the average of `c₂`.

## Main statements

* `Label.AreSmallOld.complexAverages_cutPairConfig_eq_one`: the averages on the layers of the cut sequence next to `∂𝒲₂`.
* `Label.AreSmallOld.complexAverages_cutPairConfig_cases`: **the two cases**.

## References

* Core, `eq:third-constraint`, `prop:chain-identities`(iii), `lem:chain-sequences`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hL : 28 ≤ C.L)
  {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {c₂ U₂ : Config N C.size} {F : Data G C.toScales}

omit h𝒳 in
/-- On a bond with its blocks outside `𝒲₂` the averages of the glued configuration are those of `c₂`. -/
theorem complexAverages_cutPairConfig_of_subset_chainOuterRegion {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : C.bondCells hi b ⊆ ℓ.chainOuterRegion P 𝒳) :
    C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2 := by
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  exact Scales.complexAverage_congr (eqOnBondsIn_cutPairConfig.mono hb)

omit h𝒳 in
/-- On a bond with its blocks in `𝒲₂` the averages of the glued configuration are those of `U₂`. -/
theorem complexAverages_cutPairConfig_of_subset_chainNbhd {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : C.bondCells hi b ⊆ ℓ.chainNbhd P 𝒳 2) :
    C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) i b.1 b.2 = C.complexAverages U₂ i b.1 b.2 := by
  rw [Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi]
  exact Scales.complexAverage_congr fun d hd ↦ ite_eq_right fun h ↦ mem_compl.1 (mem_bondsIn.1 h).1 (hb (mem_bondsIn.1 hd).1)

include h𝒳 hL in
/-- **The averages of the glued configuration are `1` on the layers of the cut sequence next to `∂𝒲₂`** (Core, `lem:chain-sequences`(iii)): on either side of the surface the data are `1`, and a bond across the surface is a bond of `T^{(0)}`, where the glued configuration is `1`. -/
theorem complexAverages_cutPairConfig_eq_one (hM₁₀ : 0 < M₁) (heMc₁ : 1 ≤ eMc) (hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P 𝒳 2), U₂ b.1 b.2 = 1)
    (hin : ∀ j (hj : j ≤ C.k), ∀ b ∈ (h𝒳.chainInnerSeq hL M₁ (by omega : eMc ≤ C.eM)).layerBonds j hj, b ∈ C.bondsWithin j hj (ℓ.chainNbhd P 𝒳 2) → C.complexAverages U₂ j b.1 b.2 = (ℓ.chainInnerData P 𝒳 F).toComplex j b.1 b.2)
    (hout : ∀ j (hj : j ≤ C.k), j ≤ P.oldOrder n → ∀ b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj, b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) → C.bondCells hj b ⊆ ℓ.chainOuterRegion P 𝒳 → C.complexAverages c₂ j b.1 b.2 = 1)
    {j : ℕ} (hj : j ≤ C.k) (hjh : j ≤ P.oldOrder n) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).layerBonds j hj) (hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) j b.1 b.2 = 1 := by
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  have hU : (C.cells j hj).IsUnion (ℓ.chainNbhd P 𝒳 2) := h𝒳.isUnion_chainNbhd_of_le (e := j) (by omega) _ 2
  obtain ⟨hb₀, hb₁, hb₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  rw [chainCutSeq_Ω] at hb₀ hb₁ hb₂
  by_cases hiff : (C.cells j hj).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2 ↔ (C.cells j hj).centre (b.2 + unit _ b.1) ∈ ℓ.chainNbhd P 𝒳 2
  · by_cases h₁ : (C.cells j hj).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2
    · have h₂ := hiff.1 h₁
      rw [complexAverages_cutPairConfig_of_subset_chainNbhd hj (C.bondCells_subset hj hU h₁ h₂)]
      have hmem {x : Site C.size} (hx : x ∈ ℓ.chainNbhd P 𝒳 2) (hxj : x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j) : x ∈ (h𝒳.chainInnerSeq hL M₁ (by omega : eMc ≤ C.eM)).Ω j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h, DomainSeq.Ω_zero]
          exact mem_univ x
        · rw [chainInnerSeq_Ω h𝒳 hL (by omega) h]
          exact mem_inter.2 ⟨hxj, hx⟩
      have hnot {x : Site C.size} (hxj : x ∉ ℓ.chainCutΩ P 𝒳 eMc M₁ (j + 1)) : x ∉ (h𝒳.chainInnerSeq hL M₁ (by omega : eMc ≤ C.eM)).Ω (j + 1) := fun h ↦ by
        rw [chainInnerSeq_Ω h𝒳 hL (by omega) (by omega)] at h
        exact hxj (mem_inter.1 h).1
      refine (hin j hj b ((DomainSeq.mem_layerBonds _).2 ⟨hb₀.imp (hmem h₁) (hmem h₂), hnot hb₁, hnot hb₂⟩) (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)).trans ?_
      have h₃ : ℓ.chainInnerData P 𝒳 F j b.1 b.2 = 1 := chainInnerData_of_notMem hj fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 (mem_inter.1 hc₁).1).2 (mem_chainCollar.1 (mem_inter.1 hc₂).1).2
      exact congrArg Subtype.val h₃
    · have h₂ := mt hiff.2 h₁
      have hcell : C.bondCells hj b ⊆ ℓ.chainOuterRegion P 𝒳 := C.bondCells_subset hj hU.compl (mem_compl.2 h₁) (mem_compl.2 h₂)
      rw [complexAverages_cutPairConfig_of_subset_chainOuterRegion hj hcell]
      have hmem {x : Site C.size} (hx : x ∉ ℓ.chainNbhd P 𝒳 2) (hxj : x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j) : x ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h, DomainSeq.Ω_zero]
          exact mem_univ x
        · rw [chainOuterSeq_Ω h𝒳 hL hM₁ heMc h]
          exact mem_inter.2 ⟨hxj, mem_compl.2 hx⟩
      have hnot {x : Site C.size} (hxj : x ∉ ℓ.chainCutΩ P 𝒳 eMc M₁ (j + 1)) : x ∉ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).Ω (j + 1) := fun h ↦ by
        rw [chainOuterSeq_Ω h𝒳 hL hM₁ heMc (by omega)] at h
        exact hxj (mem_inter.1 h).1
      exact hout j hj hjh b ((DomainSeq.mem_layerBonds _).2 ⟨hb₀.imp (hmem h₁) (hmem h₂), hnot hb₁, hnot hb₂⟩) hbc hcell
  -- a bond across the surface is one of `T^{(0)}`
  obtain rfl : j = 0 := by
    by_contra hj₀
    have hbd := (C.cells j hj).dinf_centre_add_unit_le b.2 b.1
    rcases hb₀ with hx | hx
    · exact hiff (h𝒳.mem_chainNbhd_two_iff_of_dinf_le hL hM₁₀ heMc₁ heMc (Nat.pos_of_ne_zero hj₀) hx (by rw [Blocks.dinf_comm]; exact hbd))
    · exact hiff (h𝒳.mem_chainNbhd_two_iff_of_dinf_le hL hM₁₀ heMc₁ heMc (Nat.pos_of_ne_zero hj₀) hx hbd).symm
  obtain ⟨μ, z⟩ := b
  obtain ⟨w, hw⟩ : ∃ w : Site C.size, w = z.cast C.cellNum_zero := ⟨_, rfl⟩
  have hz : w.cast C.cellNum_zero.symm = z := by rw [hw]; exact Site.cast_cast_symm ..
  have e₁ : (C.cells 0 hj).centre z = w := (congrArg (C.cells 0 hj).centre hz).symm.trans (C.centre_cells_zero_cast _)
  have e₂ : (C.cells 0 hj).centre (z + unit _ μ) = w + unit _ μ := (congrArg (fun y ↦ (C.cells 0 hj).centre (y + unit _ μ)) hz).symm.trans (C.centre_cells_zero_cast_add_unit _ μ)
  rw [e₁, e₂] at hiff
  have havg : C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) 0 μ z = ℓ.cutPairConfig P 𝒳 c₂ U₂ μ w := by
    rw [Scales.complexAverages_of_le _ hj, ← hz]
    change (ℓ.cutPairConfig P 𝒳 c₂ U₂).cast C.size_eq_nn μ ((w.cast C.cellNum_zero.symm).cast (Scales.cellNum_eq_nn hj)) = _
    rw [Site.cast_cast, Config.cast_apply_cast]
  refine havg.trans ((ite_eq_right fun h ↦ hiff (iff_of_false (mem_compl.1 (mem_bondsIn.1 h).1) (mem_compl.1 (mem_bondsIn.1 h).2))).trans ?_)
  exact hU₂ (μ, w) fun h ↦ hiff (iff_of_true (mem_bondsIn.1 h).1 (mem_bondsIn.1 h).2)

include h𝒳 hX in
/-- **The averages of the glued configuration on the bonds of the label in a component** (Core, `eq:third-constraint`, "The averages of `𝖢₂`"): a bond of a layer `i` with both ends in `X^{∼-1}` has a scale `i ≤ h`, both ends in `𝒲₃` and none in `Ω''_{i+1}`, and the average of the glued configuration is the datum of the inner
problem, the field of the term on the bonds with an end in `𝒲₁` and `1` on the others; or its blocks lie outside `𝒲₂`, it has an end in the domain `Ω^c_i` of the cut sequence, and the average is that of `c₂`. -/
theorem complexAverages_cutPairConfig_cases [CompactSpace G.carrier] (𝔫 : StageNumbers C G) (hM₁₀ : 0 < 𝔫.cubeTest.M₁) (heMc₁ : 1 ≤ 𝔫.cubeTest.eMc) (hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P 𝒳 2), U₂ b.1 b.2 = 1)
    (hin : ∀ j (hj : j ≤ C.k), ∀ b ∈ (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).layerBonds j hj, b ∈ C.bondsWithin j hj (ℓ.chainNbhd P 𝒳 2) → C.complexAverages U₂ j b.1 b.2 = (ℓ.chainInnerData P 𝒳 F).toComplex j b.1 b.2)
    (hout : ∀ j (hj : j ≤ C.k), j ≤ P.oldOrder n → ∀ b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj, b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) → C.bondCells hj b ⊆ ℓ.chainOuterRegion P 𝒳 → C.complexAverages c₂ j b.1 b.2 = 1)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    (i ≤ P.oldOrder n ∧ b ∈ C.bondsWithin i hi (ℓ.chainNbhd P 𝒳 3) ∧ b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) ∧ C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) i b.1 b.2 = (ℓ.chainInnerData P 𝒳 F).toComplex i b.1 b.2) ∨
      (C.bondCells hi b ⊆ ℓ.chainOuterRegion P 𝒳 ∧ b ∈ C.bondsMeeting i hi (cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i) ∧ C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) i b.1 b.2 = C.complexAverages c₂ i b.1 b.2) := by
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hbΩ, hbΩ₁, hbΩ₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  have heMc := 𝔫.eMc_add_two_le
  -- next to the surface
  have hcollar (hih : i ≤ P.oldOrder n) (hbY : b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) (hbn : b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1))) :
      i ≤ P.oldOrder n ∧ b ∈ C.bondsWithin i hi (ℓ.chainNbhd P 𝒳 3) ∧ b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) ∧ C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) i b.1 b.2 = (ℓ.chainInnerData P 𝒳 F).toComplex i b.1 b.2 := by
    have hY : (C.cells (P.oldOrder n) hh).IsUnion (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
      (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _).inter ((CubeGrid.isUnion_unionSites X).of_dvd ((Scales.cells_side_dvd_cells hh ℓ.ord_le (h𝒳 X hX).oldOrder_lt.le).trans (C.cells_side_dvd_pi ℓ.ord_le)))
    obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbY
    have h₁ := Scales.complexAverages_eq_one_of_layerBonds cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] hh hY (U := ℓ.cutPairConfig P 𝒳 c₂ U₂)
      (fun j hj hjh c hc hcY ↦ h𝒳.complexAverages_cutPairConfig_eq_one hL 𝔫.toBoundaryParams.M₁_le heMc hM₁₀ heMc₁ hU₂ hin hout hj hjh hc hcY) i hi hih b hbY fun h ↦ hbn (Scales.bondsMeeting_mono (chainCutΩ_subset_chainOldΩ _) h)
    have h₃ : ℓ.chainInnerData P 𝒳 F i b.1 b.2 = 1 := chainInnerData_of_notMem hi fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 (mem_inter.1 hc₁).1).2 (mem_chainCollar.1 (mem_inter.1 hc₂).1).2
    exact ⟨hih, Scales.mem_bondsWithin.2 ⟨(mem_chainCollar.1 (mem_inter.1 hc₁).1).1, (mem_chainCollar.1 (mem_inter.1 hc₂).1).1⟩, hbn, h₁.trans (congrArg Subtype.val h₃).symm⟩
  obtain hbc | ⟨hih, hbY, hbn⟩ := h𝒳.mem_bondsMeeting_cutSeqOn_or_mem_chainCollar hL 𝔫 hb hbI
  swap
  · exact .inl (hcollar hih hbY hbn)
  have hbc' : b ∈ C.bondsMeeting i hi (cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i) := Scales.bondsMeeting_mono (DomainSeq.localisedSeq_Ω_subset i) hbc
  obtain hbW | hbY | ⟨hih, hbY, hbn⟩ := h𝒳.bondCells_subset_or_mem_chainCollar hL hX heMc hb hbX
  · -- inside `𝒲₂`
    have hW₁ := hbW (C.centre_mem_bondCells_left hi b)
    have hW₂ := hbW (C.centre_mem_bondCells_right hi b)
    -- the scale is at most `h`, and the next domain of the old sequence is missed
    have hfar {x : Site C.size} (hx : x ∈ ℓ.chainNbhd P 𝒳 2) {j : ℕ} (hj : P.oldOrder n < j) : x ∉ ℓ.chainOldΩ P 𝒳 j := fun h ↦ h𝒳.notMem_chainNbhd_two_of_dinf_le hL hj h (by simp) hx
    have hih : i ≤ P.oldOrder n := by
      by_contra! h
      exact hbΩ.elim (fun h' ↦ hfar hW₁ h (h𝒳.Ω_subset_chainOldΩ i h')) fun h' ↦ hfar hW₂ h (h𝒳.Ω_subset_chainOldΩ i h')
    have hnext {x : Site C.size} (hx : x ∈ ℓ.chainNbhd P 𝒳 2) (hxΩ : x ∉ ℓ.Ω (i + 1)) : x ∉ ℓ.chainOldΩ P 𝒳 (i + 1) := by
      rcases hih.eq_or_lt with h | h
      · exact hfar hx (by omega)
      · rwa [chainOldΩ_of_le_oldOrder (by omega)]
    have hmem {x : Site C.size} (hx : x ∈ ℓ.chainNbhd P 𝒳 2) (hxj : x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i) : x ∈ (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).Ω i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, DomainSeq.Ω_zero]
        exact mem_univ x
      · rw [chainInnerSeq_Ω h𝒳 hL _ h]
        exact mem_inter.2 ⟨hxj, hx⟩
    have hnot {x : Site C.size} (hxj : x ∉ ℓ.chainOldΩ P 𝒳 (i + 1)) : x ∉ (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).Ω (i + 1) := fun h ↦ hxj (DomainSeq.localisedSeq_Ω_subset (i + 1) h)
    refine .inl ⟨hih, Scales.mem_bondsWithin.2 ⟨chainNbhd_mono (by norm_num) hW₁, chainNbhd_mono (by norm_num) hW₂⟩, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hnext hW₁ hbΩ₁) (hnext hW₂ hbΩ₂), ?_⟩
    rw [complexAverages_cutPairConfig_of_subset_chainNbhd hi hbW]
    exact hin i hi b ((DomainSeq.mem_layerBonds _).2 ⟨(Scales.mem_bondsMeeting.1 hbc').imp (hmem hW₁) (hmem hW₂), hnot (hnext hW₁ hbΩ₁), hnot (hnext hW₂ hbΩ₂)⟩) (Scales.mem_bondsWithin.2 ⟨hW₁, hW₂⟩)
  · exact .inr ⟨hbY, hbc', complexAverages_cutPairConfig_of_subset_chainOuterRegion hi hbY⟩
  · exact .inl (hcollar hih hbY hbn)

end CoreLean.WilsonLoop.Label.AreSmallOld

end
