module

public import CoreLean.WilsonLoop.Core.GluedConfigAverages
public import CoreLean.WilsonLoop.Core.StageOuterBox
public import CoreLean.WilsonLoop.Core.ThirdOuterBox

/-!
# The data of the last stage against the averages of the glued configuration

Core, `eq:third-constraint`, the quotients (A) to (D). Let `b` be a bond of a layer of the label in the set `X^{∼-1}` of a component, which is a bond of the same layer of the last stage. Next to the old region both the datum of the last stage and the average of the glued configuration are the field of the term; on the bonds `𝐁₀` of the
box the datum is `e^{iB'}V₀`, and the average is `1` below the layer `n` and `V₀` on it; on the other bonds both are the average of the pair.

## Main statements

* `Label.AreSmallOld.complexAverages_eq_one_of_secondLink`: the averages of the second configuration are `1` next to `∂𝒲₂`.
* `Label.AreSmallOld.exists_row_lastStageData`: **the row of a bond of the last stage**.

## References

* Core, `eq:third-constraint`, `def:label-data`, `def:chain-pair`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {Y₂ : Finset (Site C.size)} {c₂ U U₁ U₂ : Config N C.size} {H₂ : Form1 N C.size} {W₀ V₀ F' : ComplexData N C.toScales} {F : Data G C.toScales} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}

omit [CompactSpace G.carrier] in
/-- A bond of the outer part of the cut sequence with both ends in `X^{∼-1}` is one of its localisation to every `Y₂ ⊇ X`. -/
theorem mem_layerBonds_outerSeqOn_of_componentInterior (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂) {j : ℕ} {hj : j ≤ C.k} (hjn : j ≤ n) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj) (hbI : b ∈ C.bondsWithin j hj (ℓ.componentInterior X)) :
    b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds j hj := by
  obtain ⟨h₀, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  have hmono := DomainSeq.localisedSeq_Ω_mono (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) (D' := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) (eMc := 𝔫.toBoundaryParams.eMc) (M₁ := 𝔫.toBoundaryParams.M₁) (heMc := 𝔫.toBoundaryParams.heMc) (hle := le_rfl) (hle' := le_rfl)
    (hR := le_rfl) (hR' := le_rfl) (hn := ℓ.ord_le) (fun _ ↦ subset_rfl) hXY j
  have hin {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) (hxj : x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j) : x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω j :=
    hmono (mem_inter.2 ⟨hxj, (minimalΩ_of_le hjn).ge (componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hjn hx)⟩)
  have hout (x : Site C.size) (hx : x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (j + 1)) : x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (j + 1) := DomainSeq.localisedSeq_Ω_subset (j + 1) hx
  exact (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (hin hI₁) (hin hI₂), fun h ↦ h₁ (hout _ h), fun h ↦ h₂ (hout _ h)⟩

omit [CompactSpace G.carrier] in
/-- **The averages of the second configuration are `1` next to `∂𝒲₂`** (Core, `lem:chain-sequences`(iii)), in a component in `Y₂`: they are the data of the second link, and these are `1`. -/
theorem complexAverages_eq_one_of_secondLink (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂)
    (hav : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) → C.complexAverages c₂ i b.1 b.2 = outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₁ i b.1 b.2)
    {j : ℕ} (hj : j ≤ C.k) (hjh : j ≤ P.oldOrder n) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj) (hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) (hcell : C.bondCells hj b ⊆ ℓ.chainOuterRegion P 𝒳) :
    C.complexAverages c₂ j b.1 b.2 = 1 := by
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbc
  have hjn : j < n := hjh.trans_lt (h𝒳 X hX).oldOrder_lt
  have hint {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.componentInterior X :=
    (h𝒳 X hX).treatedBox_subset_componentInterior (by norm_num) (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2
      ⟨h𝒳.chainReducedRegion_subset_treatedBoxRegion (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainCollar.1 (mem_inter.1 hx).1).1), (mem_inter.1 hx).2⟩)
  have hW {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) (hxO : x ∈ ℓ.chainOuterRegion P 𝒳) : x ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) :=
    mem_inter.2 ⟨hXY (mem_inter.1 hx).2, mem_inter.2 ⟨hxO, h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain (mem_inter.1 hx).2, mem_compl.1 hxO⟩)⟩⟩
  rw [hav j hj b (mem_layerBonds_outerSeqOn_of_componentInterior hXY hjn.le hb (Scales.mem_bondsWithin.2 ⟨hint hc₁, hint hc₂⟩))
    (Scales.mem_bondsWithin.2 ⟨hW hc₁ (hcell (C.centre_mem_bondCells_left hj b)), hW hc₂ (hcell (C.centre_mem_bondCells_right hj b))⟩), DomainSeq.linkData_of_mem hj hb]
  refine pairCutData_of_mem_chainCutTrivialBonds (mem_chainCutTrivialBonds.2 ⟨hjn, Scales.mem_bondsMeeting.2 (.inl (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_chainCollar.1 (mem_inter.1 hc₁).1).1)), fun h ↦ ?_⟩)
  exact (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 (mem_inter.1 hc₁).1).2 (mem_chainCollar.1 (mem_inter.1 hc₂).1).2

/-- **The row of a bond of the last stage** (Core, `eq:third-constraint`, the quotients (A) to (D)): let `X ⊆ Y₂` be a component, the averages of `c₂` those of the second link, and `U₂` the configuration of the inner problem. Let the reference field `V₀` be a move of `1` by at most `ϑ` on the bonds of `𝐁₀` below the layer `n` and
equal to that of the second link on the layer `n`, let `B'` be at most `δ` in `𝔤^c`, and let the fields of the last stage next to the old region be those of the inner problem. Then the datum of the last stage at a bond with both ends in `X^{∼-1}` which keeps its layer is `e^{il}` times the average of the glued configuration, with
`l` in `𝔤^c` and `‖l‖ ≤ (3/2)(ϑ + δ)`. -/
theorem exists_row_lastStageData (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂) (hM₁₀ : 0 < 𝔫.cubeTest.M₁) (heMc₁ : 1 ≤ 𝔫.cubeTest.eMc) (hU₂ : ∀ b ∉ bondsIn (ℓ.chainNbhd P 𝒳 2), U₂ b.1 b.2 = 1)
    (hin : ∀ j (hj : j ≤ C.k), ∀ b ∈ (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).layerBonds j hj, b ∈ C.bondsWithin j hj (ℓ.chainNbhd P 𝒳 2) → C.complexAverages U₂ j b.1 b.2 = (ℓ.chainInnerData P 𝒳 F).toComplex j b.1 b.2)
    (hav : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) → C.complexAverages c₂ i b.1 b.2 = outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₁ i b.1 b.2)
    {ϑ : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hϑ : ∀ i, 0 ≤ ϑ i) (hs : ∀ i ≤ n, ϑ i + δ ≤ 1 / 16)
    (hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, (i < n → G.IsMoveOn {b} 1 (ϑ i) (V₀ i)) ∧ (i = n → W₀ i b.1 b.2 = V₀ i b.1 b.2) ∧ B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ δ)
    (hF : ∀ i (hi : i ≤ C.k), i ≤ n → ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1), F' i b.1 b.2 = F.toComplex i b.1 b.2)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbN : b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi) (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    ∃ l ∈ G.lieC, ‖l‖ ≤ 3 / 2 * (ϑ i + δ) ∧ (h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) V₀ B' F' i b.1 b.2 = expU (Complex.I • l) * C.complexAverages (ℓ.cutPairConfig P 𝒳 c₂ U₂) i b.1 b.2 := by
  have hX' := h𝒳 X hX
  have hG := 𝔫.cubeTest.hG
  have hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  have hin' : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  have hϑδ : 0 ≤ 3 / 2 * (ϑ i + δ) := by linarith only [hϑ i, hδ]
  -- equal values, and a value `e^{iB'}V₀` against `1`
  have hzero {v w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : v = w) : ∃ l ∈ G.lieC, ‖l‖ ≤ 3 / 2 * (ϑ i + δ) ∧ v = expU (Complex.I • l) * w :=
    ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; exact hϑδ, by rw [h, smul_zero, expU_zero, one_mul]⟩
  have hone (hbB : b ∈ hX'.boxBonds hL i hi) (hlt : i < n) : ∃ l ∈ G.lieC, ‖l‖ ≤ 3 / 2 * (ϑ i + δ) ∧ expU (Complex.I • B' i b) * V₀ i b.1 b.2 = expU (Complex.I • l) * 1 := by
    obtain ⟨hV₀, -, hBl, hBn⟩ := hbox i hi b hbB
    have hm : G.IsMoveOn {b} (V₀ i) δ fun μ y ↦ expU (Complex.I • B' i (μ, y)) * V₀ i μ y := fun d hd ↦ by
      rw [mem_singleton.1 hd]
      exact ⟨B' i b, hBl, hBn, rfl⟩
    obtain ⟨Y, hY, hYn, e⟩ := (hV₀ hlt).trans hG hm (hs i hin') b (mem_singleton_self b)
    exact ⟨Y, hY, hYn, e⟩
  have hcases := h𝒳.complexAverages_cutPairConfig_cases (F := F) (c₂ := c₂) (U₂ := U₂) hX hL 𝔫 hM₁₀ heMc₁ hU₂ hin (fun j hj hjh c hc hcY hcell ↦ complexAverages_eq_one_of_secondLink (W₀ := W₀) (U := U) (H₂ := H₂) (U₁ := U₁) hX hXY hav hj hjh hc hcY hcell) hi hb hbI
  rcases hcases with ⟨hih, hb₃, hbn, e⟩ | ⟨hcell, hbc, e⟩
  · -- next to the old region and to `∂𝒲₂`
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb₃
    have hlt : i < n := hih.trans_lt hX'.oldOrder_lt
    rw [e]
    have hst : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := by
      obtain ⟨k₀, k₁, k₂⟩ := (DomainSeq.mem_layerBonds _).1 hbN
      have hloc {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) (hxi : x ∈ (hX'.stageSeq hL P.depth).Ω i) : x ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).Ω i :=
        mem_inter.2 ⟨hxi, (minimalΩ_of_le hin').ge (componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hin' hx)⟩
      exact (DomainSeq.mem_layerBonds _).2 ⟨k₀.imp (hloc hI₁) (hloc hI₂), fun h ↦ k₁ (DomainSeq.localisedSeq_Ω_subset (i + 1) h), fun h ↦ k₂ (DomainSeq.localisedSeq_Ω_subset (i + 1) h)⟩
    have hsd : b ∈ hX'.stageDataBonds hL 𝔫 P.depth i hi := mem_inter.2 ⟨hst, hbX⟩
    have hnb {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.chainNbhd P 𝒳 1 ↔ x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hx
    by_cases hW₁ : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    · -- the fields of the term
      have hW₁' : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1) := Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hW₁).imp (hnb hX₁).2 (hnb hX₂).2)
      have hnB : b ∉ hX'.boxBonds hL i hi := fun h ↦ ((hX'.mem_boxBonds hL).1 h).2.2 hW₁
      refine hzero ?_
      rw [IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hsd, ComplexData.piecewise_apply_of_notMem hi hnB, ComplexData.piecewise_apply_of_mem hi hW₁, hF i hi hin' b hW₁]
      exact (congrArg Subtype.val (chainInnerData_of_mem hi hW₁' : ℓ.chainInnerData P 𝒳 F i b.1 b.2 = F i b.1 b.2)).symm
    · -- the bonds of `𝐁₀` in `𝒲₃`
      have hW₁' : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1) := fun h ↦ hW₁ (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 h).imp (hnb hX₁).1 (hnb hX₂).1))
      have hbox₁ : (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P X := h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h𝒳.chainReducedRegion_subset_treatedBoxRegion (h𝒳.chainNbhd_three_subset_chainReducedRegion h₁), hX₁⟩
      have hbB : b ∈ hX'.boxBonds hL i hi := (hX'.mem_boxBonds hL).2 ⟨hbN, Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.2 ⟨hbox₁, fun h ↦ hW₁ (Scales.mem_bondsMeeting.2 (.inl h))⟩)), hW₁⟩
      have h₃ : (ℓ.chainInnerData P 𝒳 F).toComplex i b.1 b.2 = 1 := congrArg Subtype.val (chainInnerData_of_notMem hi hW₁' : ℓ.chainInnerData P 𝒳 F i b.1 b.2 = 1)
      rw [h₃, IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hsd, ComplexData.piecewise_apply_of_mem hi hbB]
      exact hone hbB hlt
  · -- outside `𝒲₂`
    have hO₁ := hcell (C.centre_mem_bondCells_left hi b)
    have hO₂ := hcell (C.centre_mem_bondCells_right hi b)
    have hbXO : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P 𝒳) := Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hX₁, hO₁⟩, mem_inter.2 ⟨hX₂, hO₂⟩⟩
    have hout : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi := by
      obtain ⟨-, k₁, k₂⟩ := (DomainSeq.mem_layerBonds _).1 hbN
      have hcut (j) : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j ⊆ ℓ.chainOldΩ P 𝒳 j := cutΩ_subset j
      have hiff {x : Site C.size} (hx : x ∈ ℓ.chainOuterRegion P 𝒳) := h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔫.toBoundaryParams.M₁_le 𝔫.eMc_add_two_le hx i
      exact (DomainSeq.mem_layerBonds _).2 ⟨(Scales.mem_bondsMeeting.1 hbc).imp (hiff hO₁).2 (hiff hO₂).2, fun h ↦ k₁ ((h𝒳.mem_stageSeq_Ω_iff hX hL hX₁).2 (hcut _ h)), fun h ↦ k₂ ((h𝒳.mem_stageSeq_Ω_iff hX hL hX₂).2 (hcut _ h))⟩
    have hW {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxO : x ∈ ℓ.chainOuterRegion P 𝒳) : x ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) :=
      mem_inter.2 ⟨hXY hx, mem_inter.2 ⟨hxO, h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨unionSites_subset_bodyDomain hx, mem_compl.1 hxO⟩)⟩⟩
    rw [e, hav i hi b (mem_layerBonds_outerSeqOn_of_componentInterior hXY hin' hout hbI) (Scales.mem_bondsWithin.2 ⟨hW hX₁ hO₁, hW hX₂ hO₂⟩)]
    rcases lastStageData_of_mem_layerBonds (W₀ := W₀) (V₀ := V₀) (F := F') (U := U) (U₂ := U₁) (H₂ := H₂) (B' := B') hX subset_rfl (mem_layerBonds_outerSeqOn_of_componentInterior subset_rfl hin' hout hbI) hbN hbXO with ⟨hbB, d₁, ⟨hlt, d₂⟩ | ⟨heq, d₂⟩⟩ | ⟨-, -, d₁, d₂⟩
    · rw [d₁, d₂]
      exact hone hbB hlt
    · obtain ⟨-, hW₀, hBl, hBn⟩ := hbox i hi b hbB
      exact ⟨B' i b, hBl, by linarith only [hBn, hϑ i, hδ], by rw [d₁, d₂, hW₀ heq]⟩
    · exact hzero (d₁.trans d₂.symm)

end CoreLean.WilsonLoop.Label.AreSmallOld

end
