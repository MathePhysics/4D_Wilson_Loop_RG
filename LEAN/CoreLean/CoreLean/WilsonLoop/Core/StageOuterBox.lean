module

public import CoreLean.WilsonLoop.Core.StageOuterMove
public import CoreLean.WilsonLoop.Core.ThirdOuterBox

/-!
# The data of the last stage and of the second link on the bonds which keep their layer

Core, `prop:third-configuration`, `def:label-data`(i), `def:chain-pair`(i): outside `𝒲₂` a bond of the outer part of the cut sequence, localised to a component `X`, which is a bond of the same layer of the last stage, either lies in `𝐁₀` or is a bond of the layer `n` with no end in the box.
In the first case the last stage has the datum `e^{iB'}V₀` and the second link `1` below the layer `n` and the reference field on it; in the second case both have the average of the argument.

* `Label.AreSmallOld.mem_layerBonds_outerSeq_of_stageSeq`: the bond is one of the layers of both sequences.
* `Label.AreSmallOld.lastStageData_of_mem_layerBonds`: **the data of both**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Blocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L}
  {X X₀ : Finset (C.pi n ℓ.ord_le).Idx} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **A bond which keeps its layer** (Core, the proof of `prop:third-configuration`): a bond in `X` of the layer `i` of the outer part of the cut sequence localised to a part `X₀` of `X`, which is a bond of the layer `i` of the last stage, is one of the outer part of the cut sequence, of the latter localised to every
`Y₂ ⊇ X₀`, and of the last stage localised to `X`. -/
theorem mem_layerBonds_outerSeq_of_stageSeq (hX : X ∈ 𝒳) (hX₀ : X₀ ⊆ X) (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi) (hbN : b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi ∧
      (∀ Y₂, (C.pi n ℓ.ord_le).unionSites X₀ ⊆ Y₂ → b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi) ∧ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := by
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨h₀, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hbN
  have hcut (j) : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j ⊆ ℓ.chainOldΩ P 𝒳 j := cutΩ_subset j
  have hloc (Y) (j) : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y).Ω j ⊆ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j := DomainSeq.localisedSeq_Ω_subset j
  have hst (j) : ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω j ⊆ ((h𝒳 X hX).stageSeq hL P.depth).Ω j := DomainSeq.localisedSeq_Ω_subset j
  have n₁ : (C.cells i hi).centre b.2 ∉ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (i + 1) := fun h ↦ h₁ ((h𝒳.mem_stageSeq_Ω_iff hX hL hx₁).2 (hcut _ h))
  have n₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (i + 1) := fun h ↦ h₂ ((h𝒳.mem_stageSeq_Ω_iff hX hL hx₂).2 (hcut _ h))
  refine ⟨(DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (hloc _ _ ·) (hloc _ _ ·), n₁, n₂⟩, fun Y₂ hY ↦ ?_,
    (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫 i ·) (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫 i ·), fun h ↦ h₁ (hst _ h), fun h ↦ h₂ (hst _ h)⟩⟩
  have hmono := DomainSeq.localisedSeq_Ω_mono (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) (D' := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) (eMc := 𝔫.toBoundaryParams.eMc) (M₁ := 𝔫.toBoundaryParams.M₁) (heMc := 𝔫.toBoundaryParams.heMc) (hle := le_rfl) (hle' := le_rfl)
    (hR := le_rfl) (hR' := le_rfl) (hn := ℓ.ord_le) (fun _ ↦ subset_rfl) hY i
  exact (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (hmono ·) (hmono ·), fun h ↦ n₁ (hloc _ _ h), fun h ↦ n₂ (hloc _ _ h)⟩

/-- **The data of the last stage and of the second link on a bond which keeps its layer** (Core, the proof of `prop:third-configuration`): for a bond `b` as in `mem_layerBonds_outerSeq_of_stageSeq` with both ends outside `𝒲₂`, and `V_n = M^n(𝐔)`, either `b ∈ 𝐁₀`, the datum of the last stage is
`e^{iB'}V₀`, and that of the second link is `1` for `i < n` and the reference field for `i = n`; or `i = n`, `b` has no end in the box, and both data are the average of `𝐔`. -/
theorem lastStageData_of_mem_layerBonds (hX : X ∈ 𝒳) (hX₀ : X₀ ⊆ X) (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi) (hbN : b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi)
    (hbW : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P 𝒳)) {W₀ V₀ F : ComplexData N C.toScales} {U U₂ : Config N C.size} {H₂ : Form1 N C.size} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} :
    b ∈ (h𝒳 X hX).boxBonds hL i hi ∧ (h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) V₀ B' F i b.1 b.2 = expU (Complex.I • B' i b) * V₀ i b.1 b.2 ∧
        (i < n ∧ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₂ i b.1 b.2 = 1 ∨ i = n ∧ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₂ i b.1 b.2 = W₀ i b.1 b.2) ∨
      i = n ∧ b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) ∧ (h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) V₀ B' F i b.1 b.2 = C.complexAverages U i b.1 b.2 ∧
        outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₂ i b.1 b.2 = C.complexAverages U i b.1 b.2 := by
  have hX' := h𝒳 X hX
  have hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := Scales.bondsWithin_mono inter_subset_left hbW
  obtain ⟨hout, -, hst⟩ := mem_layerBonds_outerSeq_of_stageSeq hX hX₀ hb hbN hbX
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hsd : b ∈ hX'.stageDataBonds hL 𝔫 P.depth i hi := mem_inter.2 ⟨hst, hbX⟩
  have hbO : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳) := Scales.bondsWithin_mono inter_subset_right hbW
  -- no end lies in `W_h^{∼1}`
  have hfar {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P 𝒳) : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦
    mem_compl.1 (mem_inter.1 hx).2 (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (by norm_num) h⟩)
  have hF : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hfar hw₁) (hfar hw₂)
  by_cases hΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxShell P X)
  · -- the bonds of `𝐁₀`
    have hbB : b ∈ hX'.boxBonds hL i hi := (hX'.mem_boxBonds hL).2 ⟨hbN, hΛ, hF⟩
    have hreg : ℓ.treatedBoxShell P X ⊆ ℓ.treatedBoxRegion P 𝒳 := fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, (mem_sdiff.1 hx).1⟩
    refine .inl ⟨hbB, ?_, ?_⟩
    · rw [IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hsd, ComplexData.piecewise_apply_of_mem hi hbB]
    · rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔫.toBoundaryParams hL hout hbO (Scales.bondsMeeting_mono hreg hΛ) with h | ⟨h, htriv, -⟩
      · refine .inr ⟨h, ?_⟩
        rw [DomainSeq.linkData_of_mem hi hout, pairCutData, ComplexData.piecewise_apply_of_mem hi (mem_chainBoxBonds.2 ⟨h, Scales.bondsMeeting_mono hreg hΛ⟩)]
      · refine .inl ⟨h, ?_⟩
        rw [DomainSeq.linkData_of_mem hi hout]
        exact pairCutData_of_mem_chainCutTrivialBonds htriv
  · -- the other bonds: they have no end in the box, and `X` lies in the last domain outside the box
    have hbox {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P 𝒳) (hs : x ∉ ℓ.treatedBoxShell P X) : x ∉ ℓ.treatedBox P X := fun h ↦ hs (mem_sdiff.2 ⟨h, hfar hx⟩)
    have hs₁ := hbox hw₁ fun h ↦ hΛ (Scales.mem_bondsMeeting.2 (.inl h))
    have hs₂ := hbox hw₂ fun h ↦ hΛ (Scales.mem_bondsMeeting.2 (.inr h))
    have hΩ : (C.cells i hi).centre b.2 ∈ (hX'.stageSeq hL P.depth).Ω n := (h𝒳.mem_stageSeq_Ω_iff hX hL hx₁).2 ((h𝒳.mem_chainOldΩ_iff hX hx₁).2
      ((mem_reducedΩ_iff_of_mem_unionSites hX'.oldOrder_lt hx₁).2 fun h ↦ hs₁ (hX'.reducedRegion_self_subset_treatedBox h)))
    obtain ⟨h₀, h₁, -⟩ := (DomainSeq.mem_layerBonds _).1 hbN
    have hin : i = n := by
      refine le_antisymm ?_ ?_
      · by_contra h
        obtain ⟨h₀, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hst
        have he (x) (hx : x ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω i) : False := by
          have hm : x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) n i := (mem_inter.1 hx).2
          rw [minimalΩ_of_lt (not_le.1 h)] at hm
          exact notMem_empty x hm
        exact h₀.elim (he _) (he _)
      · by_contra h
        exact h₁ (DomainSeq.Ω_anti _ (Nat.succ_le_of_lt (not_le.1 h)) hΩ)
    have hreg : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳) := fun h ↦ by
      have hr {x : Site C.size} (h : x ∈ ℓ.treatedBoxRegion P 𝒳) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.treatedBox P X := h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hx⟩
      exact (Scales.mem_bondsMeeting.1 h).elim (fun h ↦ hs₁ (hr h hx₁)) fun h ↦ hs₂ (hr h hx₂)
    refine .inr ⟨hin, hreg, ?_, ?_⟩
    · rw [IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi hsd, ComplexData.piecewise_apply_of_notMem hi fun h ↦ hΛ ((hX'.mem_boxBonds hL).1 h).2.1, ComplexData.piecewise_apply_of_notMem hi hF]
      subst hin
      rw [Scales.complexStraightData_self]
    · rw [DomainSeq.linkData_of_mem hi hout, pairCutData, ComplexData.piecewise_apply_of_notMem hi fun h ↦ hreg (mem_chainBoxBonds.1 h).2, ComplexData.piecewise_apply_of_notMem hi fun h ↦ (mem_chainCutTrivialBonds.1 h).1.ne hin]

end CoreLean.WilsonLoop.Label.AreSmallOld

end
