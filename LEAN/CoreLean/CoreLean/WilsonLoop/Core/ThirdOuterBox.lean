module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.ChainLabelData
public import CoreLean.WilsonLoop.Core.ChainOuterBound
public import CoreLean.WilsonLoop.Core.GluedFieldStages
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.LastStageNear
public import CoreLean.WilsonLoop.Core.ThirdOuterOff

/-!
# The data of the second and the third link on the bonds of the boxes

Core, the proof of `prop:third-configuration`, "Bonds of the same layer of the sequence of the label", case (2): on a bond of `𝐁₀` of a layer `i < n` which is a bond of the same layer of the label the datum of the second link is `1`, and that of the
third link is `e^{iB'}V₀[𝐔]`, since the stages change the data on the sets `𝖻(D_j)` only.

* `Label.IsSmallOld.pairLabelData_zero_eq_of_mem_layerBonds`: a bond in the layers of the first and of the last stage keeps its datum;
* `Label.AreSmallOld.linkData_boxBonds`: **the data of both links on `𝐁₀`**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

namespace Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The domains of the stages grow with the stage (Core, `def:successive-sequences`(i)). -/
theorem IsSmallOld.stageΩ_mono {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {m m' : ℕ} (hm : m ≤ m') (i : ℕ) : ℓ.stageΩ P X m i ⊆ ℓ.stageΩ P X m' i := by
  unfold stageΩ
  split_ifs with h h'
  exacts [subset_rfl, absurd (h.trans (Nat.add_le_add_left hm _)) h', hX.Ω_subset_reducedΩ i, subset_rfl]

/-- **A bond in the layers of the first and of the last stage keeps its datum** (Core, `def:label-data`(iii)): it is a bond of the same layer of every stage, and the stages change the data on the sets `𝖻(D_j)` only. -/
theorem IsSmallOld.pairLabelData_zero_eq_of_mem_layerBonds {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) {W : ComplexData N C.toScales} {A : StageForms N C n P}
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (h₀ : b ∈ (hX.stageSeq hL 0).layerBonds i hi) (h₁ : b ∈ (hX.stageSeq hL P.depth).layerBonds i hi) :
    hX.pairLabelData hL 𝔫 Z W A 0 i b.1 b.2 = W i b.1 b.2 := by
  have key : ∀ m ≤ P.depth, hX.pairLabelData hL 𝔫 Z W A 0 i b.1 b.2 = hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 := by
    intro m
    induction m with
    | zero => exact fun _ ↦ rfl
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (hX.pairLabelData_apply_of_mem_layerBonds hL 𝔫 Z (hi := hi) ?_)
      obtain ⟨h, -, -⟩ := (DomainSeq.mem_layerBonds _).1 h₀
      obtain ⟨-, h', h''⟩ := (DomainSeq.mem_layerBonds _).1 h₁
      exact (DomainSeq.mem_layerBonds _).2 ⟨h.imp (hX.stageΩ_mono (Nat.zero_le _) i ·) (hX.stageΩ_mono (Nat.zero_le _) i ·), fun h ↦ h' (hX.stageΩ_mono hm _ h), fun h ↦ h'' (hX.stageΩ_mono hm _ h)⟩
  rw [key _ le_rfl, hX.pairLabelData_of_not_lt hL 𝔫 Z (by have := hX.isActive.depth_lt; have : P.oldOrder n + P.depth = n := Nat.sub_add_cancel this.le; omega)]

/-- **The data of both links on `𝐁₀`** (Core, the proof of `prop:third-configuration`, case (2)): let `X ⊆ Y₁` be a treated component, the data of the label in `X` those of the recursion from the data of the last stage at `V₀` and `B'`, and `b` a bond of
`𝐁₀` of a layer `i < n` in `(Y₁ ∩ W⁺) ∖ 𝒲₂` which is a bond of the layer `i` of the common sequence and of the label.  Then the datum of the second link on `b` is `1`.  If `V₀(b)` is a move of `1` by at most `ϑ`, `B'(b)` is in `𝔤^c` with
`‖B'(b)‖ ≤ δ`, and `δ + ϑ ≤ 1/16`, then the datum of the third link on `b` is `e^{iY}` with `Y` in `𝔤^c` and `‖Y‖ ≤ (3/2)(ϑ + δ)`. -/
theorem AreSmallOld.linkData_boxBonds {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {Y₁ : Finset (Site C.size)} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {X} (hX : X ∈ 𝒳)
    (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁) (hin : i < n) (hb : b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).layerBonds i hi) (hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbW : b ∈ C.bondsWithin i hi (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus))) (hbB : b ∈ (h𝒳 X hX).boxBonds hL i hi) {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N} {ZX : ℓ.RealCentre P X 𝔫.cubeTest.hG} {B : StageForms N C n P}
    {Vn : Config N (C.cellNum n)} {V₀ F : ComplexData N C.toScales} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} (hA : A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 ZX ((h𝒳 X hX).lastStageData hL 𝔫 Vn V₀ B' F) B 0)
    {H₁ H₂ : Form1 N C.size} {U₁ U₂ : Config N C.size} {ϑ δ : ℝ} (hV₀ : G.IsMoveOn {b} 1 ϑ (V₀ i)) (hB : B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ δ) (hs : ϑ + δ ≤ 1 / 16) :
    outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 A.cutReference A.config) H₂ U₂ i b.1 b.2 = 1 ∧
      ∃ Y ∈ G.lieC, ‖Y‖ ≤ 3 / 2 * (ϑ + δ) ∧ ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H₁ U₁ i b.1 b.2 = expU (Complex.I • Y) := by
  have hX' := h𝒳 X hX
  obtain ⟨hbN, hbΛ, -⟩ := (hX'.mem_boxBonds hL).1 hbB
  have hbXs := (mem_inter.1 (hX'.boxBonds_subset_stageDataBonds hL 𝔫 i hi hbB)).2
  obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbXs
  obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hO {x : Site C.size} (hx : x ∈ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) : x ∈ ℓ.chainOuterRegion P 𝒳 := (mem_inter.1 (mem_inter.1 hx).2).1
  -- the bond is a bond of the outer part of the cut sequence
  have hout : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi := by
    obtain ⟨h₀, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
    obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hbN
    have hsub {x} (h : x ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω i) : x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i :=
      DomainSeq.localisedSeq_Ω_subset i (h𝒳.commonSeqOn_Ω_subset_outerSeqOn _ hL subset_rfl i h)
    have hcut (j) : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω j ⊆ ℓ.chainOldΩ P 𝒳 j := cutΩ_subset j
    exact (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp hsub hsub, fun h ↦ h₁ ((h𝒳.mem_stageSeq_Ω_iff hX hL hx₁).2 (hcut _ h)), fun h ↦ h₂ ((h𝒳.mem_stageSeq_Ω_iff hX hL hx₂).2 (hcut _ h))⟩
  have hbO : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P 𝒳) := Scales.mem_bondsWithin.2 ⟨hO hw₁, hO hw₂⟩
  have hreg : ℓ.treatedBoxShell P X ⊆ ℓ.treatedBoxRegion P 𝒳 := fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, (mem_sdiff.1 hx).1⟩
  obtain ⟨-, htriv, hin'⟩ := (h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔫.toBoundaryParams hL hout hbO (Scales.bondsMeeting_mono hreg hbΛ)).resolve_left hin.ne
  refine ⟨?_, ?_⟩
  · rw [DomainSeq.linkData_of_mem hi hout]
    exact pairCutData_of_mem_chainCutTrivialBonds htriv
  -- the datum of the label is the datum of the last stage
  have hint : b ∈ C.bondsWithin i hi (ℓ.componentInterior X) := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hin'
    have hbox {x} (h : x ∈ ℓ.treatedBoxRegion P 𝒳) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.componentInterior X :=
      hX'.treatedBox_subset_componentInterior (by norm_num) (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hx⟩)
    exact Scales.mem_bondsWithin.2 ⟨hbox h₁ hx₁, hbox h₂ hx₂⟩
  have hF : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) := fun h ↦ by
    have hend {x : Site C.size} (hx : x ∈ ℓ.chainOuterRegion P 𝒳) (hx' : x ∈ ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) : False := by
      obtain ⟨X', hX₁, hxX⟩ := mem_chainNbhd.1 hx'
      exact mem_compl.1 hx (mem_chainNbhd.2 ⟨X', (mem_componentsIn.1 hX₁).1, oldNbhd_mono (by norm_num) hxX⟩)
    exact (Scales.mem_bondsMeeting.1 h).elim (hend (hO hw₁)) (hend (hO hw₂))
  have hb₀ : b ∈ (hX'.stageSeq hL 0).layerBonds i hi := by
    rw [DomainSeq.mem_layerBonds] at hbℓ ⊢
    simp only [IsSmallOld.stageSeq_Ω, stageΩ_zero]
    exact hbℓ
  have hdat : ℓ.toDomainSeq.linkData (Z.pairLabelData P 𝒳 A Y₁) H₁ U₁ i b.1 b.2 = expU (Complex.I • B' i b) * V₀ i b.1 b.2 := by
    rw [DomainSeq.linkData_of_mem hi hbℓ, ChainCentre.pairLabelData, h𝒳.gluedLabelData_of_mem_componentInterior (mem_componentsIn.2 ⟨hX, hXY⟩) hF hint, hA, hX'.pairLabelData_zero_eq_of_mem_layerBonds hL 𝔫 ZX hb₀ hbN, IsSmallOld.lastStageData,
      ComplexData.piecewise_apply_of_mem hi (hX'.boxBonds_subset_stageDataBonds hL 𝔫 i hi hbB), ComplexData.piecewise_apply_of_mem hi hbB]
  have hm : G.IsMoveOn {b} (V₀ i) δ fun μ y ↦ expU (Complex.I • B' i (μ, y)) * V₀ i μ y := fun d hd ↦ by
    rw [mem_singleton.1 hd]
    exact ⟨B' i b, hB.1, hB.2, rfl⟩
  obtain ⟨Y, hY, hYn, e⟩ := hV₀.trans 𝔫.cubeTest.hG hm hs b (mem_singleton_self b)
  exact ⟨Y, hY, hYn, hdat.trans (e.trans (mul_one _))⟩

end Label

end CoreLean.WilsonLoop

end
