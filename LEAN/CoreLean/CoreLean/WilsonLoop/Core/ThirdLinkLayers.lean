module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.FineDataAverages
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.LabelStageAverages
public import CoreLean.WilsonLoop.Core.StepTopLayer
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# The averages of the last stage of a component and those of the cut sequence

The chain compares the background `U^{(0)}_n` of a term with the member `U_{1,2}` of the cut
sequence (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:third-link-identity`): the averages
of the two are within `α₁` on the bonds of the layers of the label.  In a treated component `X` the
stages lead from the field of the label to the averages of the configuration `U^{(N)}_{n,X}` of the
last stage (`Core/LabelStageAverages.lean`).  This file bounds the remaining step, from the averages
of `U^{(N)}_{n,X}` to those of `U_{1,2}`.

In `X` the last sequence of the stages is the old sequence `{Ω''_i}` of the chain, localised to `X`,
and the cut sequence differs from it next to the surface `∂𝒲₂` only.  So the cut sequence localised
to `X` is smaller than both.  On the bonds of its layers the averages are near each other:

* next to `∂𝒲₂`, in `𝒲₃ \ 𝒲₁`, those of `U_{1,2}` are `1`, and `U^{(N)}_{n,X}` is there in the axial
  gauge on the layer `h`, with data near `1` (`cor:axial-straight`);
* on the bonds of the old sequence both are data, `V''` and `𝖵^c`;
* on the outer bonds of the localisation, near `∂X`, the average of `U^{(N)}_{n,X}` is that of the
  straight extension `Q^{s*}_n V''`, and `U_{1,2}` is in the axial gauge on the layer `n`.

By `prop:comparison`(i) and `lem:support-moved-minimiser` the bound extends to every bond with an
end in the domain of its scale of the localised cut sequence.  The other bonds of the layers of the
label lie in `𝒲₃ \ 𝒲₁`, where both averages are near `1`.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.cutSeqOn`: the cut sequence localised to a set.
* `CoreLean.WilsonLoop.Label.AreSmallOld.LastStageCutHyp`: the hypotheses on the data of the two
  configurations.

## Main statements

In `CoreLean.WilsonLoop.Label.AreSmallOld`:

* `mem_stageSeq_Ω_iff`, `mem_cutSeqOn_Ω_iff_of_notMem_chainStrip`,
  `chainCollar_inter_subset_stageLocalSeq`, `le_oldOrder_and_mem_bondsWithin_chainCollar`: the
  sequences in a component, and the bonds next to `∂𝒲₂`.
* `bondDeviation_chainCutData_le`: the data `V''` and `𝖵^c` on the layers of the old sequence.
* `exists_deviationOnLayersLe_chainCutField`: the averages on the layers of the localised cut
  sequence.
* `exists_bondDeviation_averages_chainCutField_le`: the averages on the layers of the label.

## References

* Core, `lem:third-link-identity`, `prop:chain-regular`, `eq:cut-trivial`, `def:chain-sequences`,
  `lem:chain-sequences`, `def:chain-members`(i), `def:successive-sequences`, `prop:comparison`(i),
  `lem:support-moved-minimiser`, `cor:axial-straight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-! ### The two sequences in a component -/

/-- **The cut sequence localised to `Y`** (Core, `def:chain-sequences`(ii),
`def:localised-sequence`), with the block size and the first distance of the numbers `𝔟`. -/
def cutSeqOn (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L)
    (Y : Finset (Site C.size)) : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27 :=
  cutSeq[h𝒳, hL, 𝔟].localisedSeq 𝔟.eMc 𝔟.M₁ Y 𝔟.heMc le_rfl le_rfl n ℓ.ord_le

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **In a component `X` the last sequence of the stages is the old sequence of the chain** (Core,
`def:successive-sequences`(i), `def:chain-sequences`): both are `{Ω''_i}`. -/
theorem mem_stageSeq_Ω_iff {i : ℕ} {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ ((h𝒳 X hX).stageSeq hL P.depth).Ω i ↔ x ∈ ℓ.chainOldΩ P 𝒳 i := by
  rw [IsSmallOld.stageSeq_Ω, stageΩ_depth (h𝒳 X hX).isActive.depth_lt.le,
    h𝒳.mem_chainOldΩ_iff hX hx]

/-- The domains of the localised cut sequence lie in those of the localised last sequence of the
stages. -/
theorem cutSeqOn_Ω_subset_stageLocalSeq (i : ℕ) :
    (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i ⊆
      ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω i := fun x hx ↦ by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact DomainSeq.Ω_zero _ ▸ mem_univ x
  obtain ⟨hc, hm⟩ : _ ∧ x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
    ((C.pi n ℓ.ord_le).unionSites X) n i := mem_inter.1 hx
  have hin : i ≤ n := by
    by_contra h
    rw [minimalΩ_of_lt (not_le.1 h)] at hm
    exact notMem_empty x hm
  exact mem_inter.2 ⟨(h𝒳.mem_stageSeq_Ω_iff hX hL
    (minimalDomain_subset hi (minimalΩ_of_le hin ▸ hm))).2 (chainCutΩ_subset_chainOldΩ i hc), hm⟩

/-- **The two sequences differ next to `∂𝒲₂` only** (Core, `lem:chain-sequences`(ii)): at a site of
`X` which is not within `ρ_h` of `∂𝒲₂`. -/
theorem mem_cutSeqOn_Ω_iff_of_notMem_chainStrip {i : ℕ} {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) {d : ℕ}
    (hd : C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n) ≤ d) (hxd : x ∉ ℓ.chainStrip P 𝒳 d) :
    x ∈ (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i ↔
      x ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω i := by
  refine ⟨fun h ↦ h𝒳.cutSeqOn_Ω_subset_stageLocalSeq hX hL 𝔫 i h, fun h ↦ ?_⟩
  obtain ⟨hs, hm⟩ := mem_inter.1 h
  exact mem_inter.2 ⟨mem_chainCutΩ_of_notMem_chainStrip 𝔫.M₁_le 𝔫.eMc_le_eM
    ((h𝒳.mem_stageSeq_Ω_iff hX hL hx).1 hs) hd hxd, hm⟩

/-- **`𝒲₃ \ 𝒲₁` lies in the layer `h` of the localised last sequence** (Core, the proof of
`prop:chain-regular`), in a component `X`: `W_h^{∼3} ⊆ Ω_h(X)`. -/
theorem chainCollar_inter_subset_stageLocalSeq :
    ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X ⊆
      ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n) \
        ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω (P.oldOrder n + 1) := fun x hx ↦ by
  obtain ⟨hxc, hxX⟩ := mem_inter.1 hx
  have hlt := (h𝒳 X hX).oldOrder_lt
  have hx₃ := (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).1
    (mem_chainCollar.1 hxc).1
  have hm := (h𝒳 X hX).oldNbhd_subset_minimalDomain (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le
    le_rfl hlt le_rfl hx₃
  refine mem_sdiff.2 ⟨mem_inter.2 ⟨(h𝒳.mem_stageSeq_Ω_iff hX hL hxX).2
    (h𝒳.chainCollar_subset_chainOldΩ hxc), ?_⟩, fun h ↦ ?_⟩
  · exact (minimalΩ_of_le hlt.le).ge (minimalDomain_succ_subset _ hm)
  · exact disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ hxc
      ((h𝒳.mem_stageSeq_Ω_iff hX hL hxX).1 (mem_inter.1 h).1)

include h𝒳 hL in
/-- **The bonds of the layers next to `∂𝒲₂` lie in `𝒲₃ \ 𝒲₁`** (Core, the proof of
`prop:chain-regular`, `eq:separation`): a bond of `T^{(i)}` with an end in `Ω''_i` and an end within
`ρ_h` of `∂𝒲₂` has `i ≤ h` and both ends in `𝒲₃ \ 𝒲₁`. -/
theorem le_oldOrder_and_mem_bondsWithin_chainCollar {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 i))
    (hs : b ∈ C.bondsMeeting i hi (ℓ.chainStrip P 𝒳 (C.minimalDepthBound eMc (P.oldOrder n)))) :
    i ≤ P.oldOrder n ∧ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳) := by
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL heMc
  have hdist {x y : Site C.size} (hx : x = (C.cells i hi).centre b.2 ∨
      x = (C.cells i hi).centre (b.2 + unit _ b.1)) (hy : y = (C.cells i hi).centre b.2 ∨
      y = (C.cells i hi).centre (b.2 + unit _ b.1)) : Blocks.dinf x y ≤ C.L ^ i := by
    have h := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · exact h
    · rw [Blocks.dinf_comm]; exact h
    · simp
  obtain ⟨y, hy, hys⟩ : ∃ y, (y = (C.cells i hi).centre b.2 ∨
      y = (C.cells i hi).centre (b.2 + unit _ b.1)) ∧
      y ∈ ℓ.chainStrip P 𝒳 (C.minimalDepthBound eMc (P.oldOrder n)) :=
    (Scales.mem_bondsMeeting.1 hs).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
  have hih : i ≤ P.oldOrder n := by
    by_contra! hih
    obtain ⟨z, hz, hzΩ⟩ : ∃ z, (z = (C.cells i hi).centre b.2 ∨
        z = (C.cells i hi).centre (b.2 + unit _ b.1)) ∧ z ∈ ℓ.chainOldΩ P 𝒳 i :=
      (Scales.mem_bondsMeeting.1 hb).elim (⟨_, .inl rfl, ·⟩) (⟨_, .inr rfl, ·⟩)
    obtain ⟨⟨w, hw, hyw⟩, -⟩ := mem_chainStrip.1 hys
    have h₁ := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hih w hw z hzΩ
    have h₂ := Blocks.dinf_triangle w y z
    have h₃ := hdist hy hz
    rw [Blocks.dinf_comm w y] at h₂
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h₁
    have hL₀ := C.L_pos
    have h₀ : 0 < C.L * (C.L ^ eMc * C.L ^ j) := by positivity
    have h₄ : C.minimalDepthBound eMc (P.oldOrder n) ≤ 4 * C.L * (C.L ^ eMc * C.L ^ j) := by
      rw [Scales.minimalDepthBound, ← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
        (Nat.pow_le_pow_right hL₀ (by omega))
    have h₅ : C.L ^ (j + 1) ≤ C.L * (C.L ^ eMc * C.L ^ j) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
    have h₆ : 6 * (C.L * (C.L ^ eMc * C.L ^ j)) ≤ C.M * C.L ^ j := by
      calc 6 * (C.L * (C.L ^ eMc * C.L ^ j)) ≤ C.L * (C.L * (C.L ^ eMc * C.L ^ j)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = C.L ^ (eMc + 2) * C.L ^ j := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL₀ heMc)
    rw [mul_assoc] at h₄
    omega
  have hLi : C.L ^ i ≤ C.L ^ eMc * C.L ^ P.oldOrder n :=
    (Nat.pow_le_pow_right C.L_pos hih).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
  have key {x : Site C.size} (hx : x = (C.cells i hi).centre b.2 ∨
      x = (C.cells i hi).centre (b.2 + unit _ b.1)) : x ∈ ℓ.chainCollar P 𝒳 :=
    h𝒳.chainStrip_subset_chainCollar (by omega) (mem_chainStrip_of_dinf_le hys (hdist hx hy))
  exact ⟨hih, Scales.mem_bondsWithin.2 ⟨key (.inl rfl), key (.inr rfl)⟩⟩

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} {V W₀ : Data G C.toScales} {δ : ℝ}

include h𝒳 hX in
/-- **The data `𝖵^c` near the data of the term on the last layers of a component** (Core,
`def:chain-members`(i), `def:box-fluctuation`(i)): if `V''` is within `δ` of `𝖵^c` on the bonds
`𝐁₀` of the box, it is so on every bond in `X` of a layer of `{Ω''_i}`.  The two differ at most on
the bonds with an end in `Λ_X` and none in `W_h^{∼1}`, and these are the bonds `𝐁₀`. -/
theorem bondDeviation_chainCutData_le
    (hδ : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation (V i) (ℓ.chainCutData P 𝒳 V W₀ i) b ≤ ENNReal.ofReal δ)
    (hb : b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    bondDeviation (V i) (ℓ.chainCutData P 𝒳 V W₀ i) b ≤ ENNReal.ofReal δ := by
  by_cases hB : b ∈ (h𝒳 X hX).boxBonds hL i hi
  · exact hδ i hi b hB
  have hX' := h𝒳 X hX
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
  -- a bond with an end in `Λ_𝒳` and none in `𝒲₁` is one of `𝐁₀`
  have key (hΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P 𝒳)) :
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := by
    by_contra hW
    have hbox {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
        (hxΛ : x ∈ ℓ.treatedBoxRegion P 𝒳) (hxW : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
        x ∈ ℓ.treatedBoxShell P X :=
      mem_sdiff.2 ⟨h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨hxΛ, hx⟩, hxW⟩
    exact hB ((hX'.mem_boxBonds hL).2 ⟨hb, Scales.mem_bondsMeeting.2
      ((Scales.mem_bondsMeeting.1 hΛ).imp
        (hbox hb₁ · fun h ↦ hW (Scales.mem_bondsMeeting.2 (.inl h)))
        (hbox hb₂ · fun h ↦ hW (Scales.mem_bondsMeeting.2 (.inr h)))), hW⟩)
  have h₁ : b ∉ ℓ.chainBoxBonds P 𝒳 i hi := fun h ↦ by
    obtain ⟨rfl, hΛ⟩ := mem_chainBoxBonds.1 h
    exact ((hX'.le_oldOrder_and_mem_layerBonds_of_mem_oldNbhd hL hb (key hΛ)).1.trans_lt
      hX'.oldOrder_lt).false
  have h₂ : b ∉ ℓ.chainCutTrivialBonds P 𝒳 i hi := fun h ↦ by
    obtain ⟨-, hΛ, hW⟩ := mem_chainCutTrivialBonds.1 h
    exact hW (Scales.bondsMeeting_mono (fun x hx ↦ mem_chainNbhd.2 ⟨X, hX, hx⟩)
      (key (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion hΛ)))
  rw [bondDeviation_congr rfl (chainCutData_of_notMem_of_notMem (μ := b.1) (y := b.2) hi h₁ h₂)]
  simp

/-! ### The averages of the two configurations -/

section Averages

variable [CompactSpace G.carrier]

/-- **The data of the last stage of a component and of the cut sequence** (Core,
`prop:chain-regular`, `lem:third-link-identity`), for the data `V = V''` of a term, the data
`W = V^{(N)}` of the last stage, and the data `W₀` of the box: the data of `U^{(N)}_{n,X}` and of
`U_{1,2}` are regular with a constant `a`, the data `W` are `V''` on the bonds with an end in `X`,
and on the bonds `𝐁₀` of the box `V''` is within `δ` of `𝖵^c`. -/
structure LastStageCutHyp (V W W₀ : Data G C.toScales) (a δ : ℝ) : Prop where
  /-- The data of `U^{(N)}_{n,X}` are regular on `X`. -/
  isRegularData_stage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
    ((C.pi n ℓ.ord_le).unionSites X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a
  /-- The data `𝖵^c` of `U_{1,2}` are regular on `W⁺`. -/
  isRegularData_cut : IsRegularData 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams]
    ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a
  /-- The data `V^{(N)}` are `V''` in the component. -/
  data_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X),
    W i b.1 b.2 = V i b.1 b.2
  /-- `V''` is within `δ` of `𝖵^c` on `𝐁₀`. -/
  bondDeviation_le : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
    bondDeviation (V i) (ℓ.chainCutData P 𝒳 V W₀ i) b ≤ ENNReal.ofReal δ

variable [NeZero N]

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the configuration of the last stage next to `∂𝒲₂`** (Core, the proof of
`prop:chain-regular`, `lem:third-link-identity`).  There are `C_s ≥ 1` and `c_s > 0`, depending on
`G`, `r_G` and `L` only, such that for data with `LastStageCutHyp`, `B₃a ≤ c_s`, the averages of
`U^{(N)}_{n,X}` are within `C_s B₃a + δ` of `1` on the bonds of `T^{(i)}`, `i ≤ h`, in
`X ∩ (𝒲₃ \ 𝒲₁)`: this set lies in the layer `h`, where the data are within `δ` of `𝖵^c = 1`. -/
theorem exists_bondDeviation_averages_stageMinimiser_one_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {V W W₀ : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ → ∀ {U : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) 1 b ≤
          ENNReal.ofReal (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL V W W₀ a δ ha haK hac hδ hD U hU i hi hih b hb
  have hX' := h𝒳 X hX
  have hlt := hX'.oldOrder_lt
  have hh : P.oldOrder n ≤ C.k := hlt.le.trans ℓ.ord_le
  have HU := (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp
  have hsub := h𝒳.chainCollar_inter_subset_stageLocalSeq hX hL 𝔫
  have hY : (C.cells (P.oldOrder n) hh).IsUnion
      (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
    ((h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _).inter
      ((CubeGrid.isUnion_unionSites X).of_dvd
        ((Scales.cells_side_dvd_cells hh ℓ.ord_le hlt.le).trans
          (C.cells_side_dvd_pi ℓ.ord_le))))
  have hUe := hU.trans ((hX'.stageMinimiser_eq hL 𝔫 HU W).trans (by rw [h𝔱.transport_eq]))
  obtain rfl := hS.r_eq
  have key := H HU ha (hS.a₁v_eq ▸ haK) K.B₃_nonneg hac hδ hD.isRegularData_stage hUe hh hY
    (fun x hx ↦ mem_inter.2 ⟨(mem_inter.1 hx).2, hsub hx⟩) (A := 1) (fun c hc ↦ ?_) hi hih b hb
  · simpa [Data.averages_apply_of_le _ _ hi, fieldAverage_one] using key
  -- the data on the bonds of `T^{(h)}` there are within `δ` of `𝖵^c = 1`
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc
  have hcX := Scales.bondsWithin_mono inter_subset_right hc
  have hcY := Scales.bondsWithin_mono inter_subset_left hc
  have hcl : c ∈ (hX'.stageSeq hL P.depth).layerBonds (P.oldOrder n) hh := by
    have h₁' := mem_inter.1 h₁
    have h₂' := mem_inter.1 h₂
    rw [DomainSeq.mem_layerBonds, h𝒳.mem_stageSeq_Ω_iff hX hL h₁'.2,
      h𝒳.mem_stageSeq_Ω_iff hX hL h₁'.2, h𝒳.mem_stageSeq_Ω_iff hX hL h₂'.2,
      h𝒳.mem_stageSeq_Ω_iff hX hL h₂'.2]
    exact ⟨.inl (h𝒳.chainCollar_subset_chainOldΩ h₁'.1),
      disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ h₁'.1,
      disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ h₂'.1⟩
  have hone : ℓ.chainCutData P 𝒳 V W₀ (P.oldOrder n) c.1 c.2 = 1 :=
    chainCutData_eq_one_of_mem_bondsWithin hh hlt
      ((sdiff_subset.trans h𝒳.chainNbhd_three_subset_chainReducedRegion)) hcY fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 (mem_inter.1 h₁).1).2
        (mem_chainCollar.1 (mem_inter.1 h₂).1).2
  refine (bondDeviation_congr ((hX'.stageLocalData_of_mem hL 𝔫 hh hcl).trans
    (hD.data_eq _ hh c (Scales.bondsWithin_subset_bondsMeeting _ hcX))) hone.symm).trans_le
      (h𝒳.bondDeviation_chainCutData_le hX hL hD.bondDeviation_le hcl hcX)

omit hX in
/-- **The hypotheses of `thm:minimiser` hold for the cut sequence on `W⁺`** in the setting of
`thm:minimiser` for the tests (Core, `def:chain-members`(i) and the remark after it;
`BoundaryParams.IsOfMinimiser.minimiserHyp_chainCutSeq` for the boundary numbers). -/
theorem minimiserHyp_chainCutSeq_of_minimiserSetting {𝔫 : StageNumbers C G} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) :
    cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].MinimiserHyp 𝔫.cubeTest.hr ℓ.supportPlus 𝔫.cubeTest.hG
      𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  rw [← hW]
  exact hS.minimiserHyp hS.eMc_eq.ge _ (h𝒳.chainCutSupport hL 𝔫.M₁_le 𝔫.eMc_add_two_le W)

omit hX 𝔫 in
/-- **`U_{1,2}` on `W⁺` is the minimiser in the axial gauge for the mean transports** (Core,
`def:chain-members`(i)), in the setting of `thm:minimiser` for the tests. -/
theorem restrict_chainCutField_eq {𝔫 : StageNumbers C G} {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) {V W₀ : Data G C.toScales} :
    restrict ℓ.supportPlus (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) =
      axialMinimiser 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] ℓ.supportPlus 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
          (ℓ.chainCutData P 𝒳 V W₀) := by
  rw [restrict_chainCutField, ← h𝔱.transport_eq]
  exact congrFun ((h𝒳.minimiserHyp_chainCutSeq_of_minimiserSetting hL
    hS).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq 𝔫.𝔱) _

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the configurations of the last stage and of the cut sequence on the layers**
(Core, `prop:chain-regular`, `lem:third-link-identity`, `prop:comparison`(i)).  There are `C_s ≥ 1`
and `c_s > 0`, depending on `G`, `r_G` and `L` only, such that for data with `LastStageCutHyp`,
`B₃a ≤ c_s`, the averages of `U^{(N)}_{n,X}` and of `U_{1,2}` are within `C_s B₃a + δ` of each other
on the bonds of the layers of the cut sequence localised to `X` with both ends in `X ∩ W⁺`.

Next to `∂𝒲₂` the bond lies in `𝒲₃ \ 𝒲₁`, where the data of `U_{1,2}` are `1`
(`exists_bondDeviation_averages_stageMinimiser_one_le`).  Elsewhere the two sequences have the same
domains.  On a bond of a layer of `{Ω''_i}` both averages are data, `V''` and `𝖵^c`.  The other
bonds are the outer ones of the localisation; they lie in `X \ Λ_X ⊆ Ω''_n`, where the average of
`U^{(N)}_{n,X}` is that of `Q^{s*}_n V''`, and the one of `U_{1,2}` is near it. -/
theorem exists_deviationOnLayersLe_chainCutField {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {V W W₀ : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ → ∀ {U : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      (Data.averages 𝔫.cubeTest.hr U).DeviationOnLayersLe
        (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.supportPlus)
        (Data.averages 𝔫.cubeTest.hr (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀))
        (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, H₁⟩ := exists_bondDeviation_averages_stageMinimiser_one_le hr hG L
  obtain ⟨C₂, hC₂, c₂, hc₂, H₂⟩ :=
    exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le hr hG
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL V W W₀ a δ ha haK hac hδ hD U hU j hj b hb h₁ h₂
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hX' := h𝒳 X hX
  have hlt := hX'.oldOrder_lt
  obtain ⟨hb₁X, hb₁W⟩ := mem_inter.1 h₁
  obtain ⟨hb₂X, hb₂W⟩ := mem_inter.1 h₂
  have hbX : b ∈ C.bondsWithin j hj ((C.pi n ℓ.ord_le).unionSites X) :=
    Scales.mem_bondsWithin.2 ⟨hb₁X, hb₂X⟩
  have hbX' := Scales.bondsWithin_subset_bondsMeeting _ hbX
  have hjn := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  -- the two configurations are minimal, with their data
  have HU := (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp
  have HC := (h𝒳.minimiserHyp_chainCutSeq_of_minimiserSetting hL hS).toMinimiserUniquenessHyp
  have haK' := hS.a₁v_eq ▸ haK
  have hdU (hbs : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj) :
      Data.averages 𝔫.cubeTest.hr U j b.1 b.2 = hX'.stageLocalData hL 𝔫 P.depth W j b.1 b.2 := by
    rw [Data.averages_apply_congr_of_restrict_eq (hU.trans ((hX'.stageMinimiser_eq hL 𝔫 HU W).trans
      (restrict_extend (hX'.stageLocalData hL 𝔫 P.depth W).background _).symm)) hj
      (HU.containsLayerBlocks j hj b hbs hb₁X hb₂X), Data.averages_apply_of_le _ _ hj]
    exact (HU.axialMinimiser_mem_constraintSet 𝔫.𝔱 ha haK' hD.isRegularData_stage).2 j hj b hbs
      hb₁X hb₂X
  have hdC (hbs : b ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj) :
      Data.averages 𝔫.cubeTest.hr (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) j b.1 b.2 =
        ℓ.chainCutData P 𝒳 V W₀ j b.1 b.2 :=
    averages_chainCutField_of_isRegularData HC (hD.isRegularData_cut.mono haK') hj hbs
      (Scales.mem_bondsWithin.2 ⟨hb₁W, hb₂W⟩)
  have hbΩ : b ∈ C.bondsMeeting j hj (ℓ.chainOldΩ P 𝒳 j) := Scales.mem_bondsMeeting.2 <|
    ((DomainSeq.mem_layerBonds _).1 hb).1.imp
      (fun h ↦ chainCutΩ_subset_chainOldΩ j (mem_inter.1 h).1)
      (fun h ↦ chainCutΩ_subset_chainOldΩ j (mem_inter.1 h).1)
  by_cases hs : b ∈ C.bondsMeeting j hj
      (ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)))
  · -- a bond next to the surface
    obtain ⟨hjh, hbY⟩ := h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL 𝔫.eMc_add_two_le hbΩ hs
    obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hmin {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳)
        (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxΩ : x ∉ (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL
          ((C.pi n ℓ.ord_le).unionSites X)).Ω (j + 1)) :
        x ∉ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (j + 1) := fun h ↦ by
      refine hxΩ (mem_inter.2 ⟨h, (minimalΩ_of_le (by omega)).ge ?_⟩)
      exact hX'.oldNbhd_subset_minimalDomain (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl hlt
        hjh ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).1
          (mem_chainCollar.1 hx).1)
    obtain ⟨hb₀, hb₃, hb₄⟩ := (DomainSeq.mem_layerBonds _).1 hb
    have hb₀' := hb₀.imp (fun h ↦ (mem_inter.1 h).1) (fun h ↦ (mem_inter.1 h).1)
    have hone := (hdC ((DomainSeq.mem_layerBonds _).2
      ⟨hb₀', hmin hY₁ hb₁X hb₃, hmin hY₂ hb₂X hb₄⟩)).trans
        (h𝒳.chainCutData_eq_one hL hj hb₀' hbY)
    rw [bondDeviation_congr rfl (W' := 1) hone]
    refine (H₁ hS h𝔱 ha haK hac₁ hδ hD hU hjh b (Scales.mem_bondsWithin.2
      ⟨mem_inter.2 ⟨hY₁, hb₁X⟩, mem_inter.2 ⟨hY₂, hb₂X⟩⟩)).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  -- elsewhere the two sequences have the same domains
  have hs₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hs)
  have hbs : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj := by
    refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hb
    rcases hx with rfl | rfl
    · exact h𝒳.mem_cutSeqOn_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hb₁X le_rfl hs₁.1
    · exact h𝒳.mem_cutSeqOn_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hb₂X le_rfl hs₁.2
  by_cases hl : b ∈ (hX'.stageSeq hL P.depth).layerBonds j hj
  · -- both averages are data
    have hbc : b ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds j hj := by
      have hiff {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X)
          (hxs : x ∉ ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n))) (i : ℕ) :
          x ∈ (hX'.stageSeq hL P.depth).Ω i ↔ x ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i :=
        (h𝒳.mem_stageSeq_Ω_iff hX hL hxX).trans
          ⟨fun h ↦ mem_chainCutΩ_of_notMem_chainStrip 𝔫.M₁_le 𝔫.eMc_le_eM h le_rfl hxs,
            fun h ↦ chainCutΩ_subset_chainOldΩ i h⟩
      refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hl
      rcases hx with rfl | rfl
      exacts [hiff hb₁X hs₁.1 i, hiff hb₂X hs₁.2 i]
    rw [bondDeviation_congr ((hdU hbs).trans ((hX'.stageLocalData_of_mem hL 𝔫 hj hl).trans
      (hD.data_eq j hj b hbX'))) (hdC hbc)]
    refine (h𝒳.bondDeviation_chainCutData_le hX hL hD.bondDeviation_le hl hbX).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mul_nonneg ?_ hα)))
    exact zero_le_one.trans (hC₁.trans (le_max_left _ _))
  -- an outer bond of the localisation
  have hbΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBox P X) := fun h ↦
    hl (hX'.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 hbs h)
  have hΛ₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  have hn₁ : 1 ≤ n := by omega
  have hsub : (C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X ⊆ ℓ.supportPlus ∩
      (cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω n \
        cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (n + 1)) := fun x hx ↦ by
    obtain ⟨hxX, hxΛ⟩ := mem_sdiff.1 hx
    have hxn : x ∈ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω n := by
      rw [chainCutSeq_Ω, chainCutΩ_of_gt hlt]
      exact h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2
        ⟨unionSites_subset_treatedRegion hX hxX, fun h ↦ hxΛ
          (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hxX⟩)⟩)
    refine mem_inter.2 ⟨HC.containsΩOneBonds.Ω_one_subset (DomainSeq.Ω_anti _ hn₁ hxn),
      mem_sdiff.2 ⟨hxn, ?_⟩⟩
    rw [chainCutSeq_Ω, chainCutΩ_of_gt (by omega), chainOldΩ_of_gt n.lt_succ_self]
    exact notMem_empty x
  have hY : (C.cells n ℓ.ord_le).IsUnion
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) :=
    ((CubeGrid.isUnion_unionSites X).sdiff hX'.isUnion_treatedBox).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)
  have hCe := h𝒳.restrict_chainCutField_eq hL hS h𝔱 (V := V) (W₀ := W₀)
  obtain rfl := hS.r_eq
  have key := H₂ HC ha haK' K.B₃_nonneg hac₂ le_rfl hD.isRegularData_cut hCe ℓ.ord_le hY hsub
    (A := W n) (fun c hc ↦ ?_) hj hjn b
    (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hb₁X, hΛ₁.1⟩, mem_sdiff.2 ⟨hb₂X, hΛ₁.2⟩⟩)
  · rw [bondDeviation_congr ((hdU hbs).trans (hX'.stageLocalData_of_notMem hL 𝔫 hj hl)) rfl,
      bondDeviation_comm, cubeData_eq_averages]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_right _ _
  -- the data of `U_{1,2}` there are `V''`
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hc
  have hcΛ {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) :
      x ∉ ℓ.treatedBoxRegion P 𝒳 := fun h ↦ (mem_sdiff.1 hx).2
    (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, (mem_sdiff.1 hx).1⟩)
  rw [bondDeviation_congr (chainCutData_of_notMem_of_notMem (μ := c.1) (y := c.2) ℓ.ord_le
    (fun h ↦ (Scales.mem_bondsMeeting.1 (mem_chainBoxBonds.1 h).2).elim (hcΛ hc₁) (hcΛ hc₂))
    fun h ↦ (mem_chainCutTrivialBonds.1 h).1.false)
    (hD.data_eq n ℓ.ord_le c (Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.1 hc₁).1)))]
  simp

omit hX 𝔫 in
/-- **The averages of `U_{1,2}` next to `∂𝒲₂`** (Core, `eq:cut-trivial`, `lem:third-link-identity`).
There are `A ≥ 1` and `c > 0`, depending on `G` and `r_G` only, such that, if `U_{1,2}` lies in the
set `𝔘(α₀)` of the old sequence, `0 ≤ α₀ ≤ c`, and its data `𝖵^c` are regular, its averages are
within `A α₀` of `1` on the bonds of `T^{(i)}`, `i ≤ h`, in `𝒲₃ \ 𝒲₁` with no end in `Ω''_{i+1}`:
there the cut sequence can be finer than the old one, and its data are `1`
(`exists_norm_averages_sub_one_le_of_layerBonds`). -/
theorem exists_bondDeviation_averages_chainCutField_one_le {r : ℝ} (hr : G.IsLogRadius r) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
      {V W₀ : Data G C.toScales} {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ c → 𝒳.Nonempty →
      IsRegularData 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] ℓ.supportPlus
        (ℓ.chainCutData P 𝒳 V W₀) K.a₁v →
      h𝒳.chainCutMember 𝔫.toBoundaryParams hL V W₀ ∈
        regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔫.cubeTest.hG α₀ →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n → ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳),
        b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) i) 1 b ≤ ENNReal.ofReal (A * α₀) := by
  obtain ⟨A, c, hA, hc, H⟩ := exists_norm_averages_sub_one_le_of_layerBonds hr
  refine ⟨A, c, hA, hc, ?_⟩
  intro hG L K eMc C 𝔫 hS n ℓ P 𝒳 h𝒳 hL V W₀ α₀ hα₀ hαc h𝒳₀ hV hmem i hi hih b hb hbΩ
  obtain ⟨X, hX⟩ := h𝒳₀
  have hh₁ := (h𝒳 X hX).isActive.one_le_oldOrder
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  have HC := (h𝒳.minimiserHyp_chainCutSeq_of_minimiserSetting hL hS).toMinimiserUniquenessHyp
  have hsub : ℓ.chainCollar P 𝒳 ⊆ ℓ.supportPlus ∩ (h𝒳.chainOldSeq hL).Ω (P.oldOrder n) :=
    fun x hx ↦ by
      have hxΩ := h𝒳.chainCollar_subset_chainOldΩ hx
      refine mem_inter.2 ⟨?_, hxΩ⟩
      have h1 := (h𝒳.chainOldSeq hL).Ω_anti hh₁ hxΩ
      rw [chainOldSeq_Ω, h𝒳.chainOldΩ_one] at h1
      exact ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support (hh₁.trans (P.oldOrder_le n)) h1)
  have hB : 0 ≤ A * α₀ := mul_nonneg (by linarith) hα₀
  obtain rfl := hS.r_eq
  refine (bondDeviation_le_ofReal_iff hB).2 ?_
  have key := H cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] hh
    (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _)
    (U := h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) hα₀ hαc
    (fun x ν ρ hx ↦ plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG hα₀ hmem _ hh
      (hx.trans hsub))
    (fun j hj _ c hc hcY ↦ (averages_chainCutField_of_isRegularData HC
      (hV.mono hS.a₁v_eq.ge) hj hc
        (Scales.bondsWithin_mono (hsub.trans inter_subset_left) hcY)).trans
        (h𝒳.chainCutData_eq_one hL hj ((DomainSeq.mem_layerBonds _).1 hc).1 hcY))
    i hi hih b hb fun h ↦ hbΩ (Scales.bondsMeeting_mono (chainCutΩ_subset_chainOldΩ _) h)
  have hL₁ : (((C.L : ℝ) ^ 2)⁻¹) ^ (P.oldOrder n - i) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  simpa using key.trans (mul_le_of_le_one_right hB hL₁)

omit h𝒳 hX hL 𝔫 in
/-- **The averages of `U^{(N)}_{n,X}` and of `U_{1,2}` on the layers of the label** (Core,
`lem:third-link-identity`, `prop:chain-regular`, `prop:comparison`(i),
`lem:support-moved-minimiser`).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property.  Let `K` and `Kd` be numbers of `thm:minimiser` and
`lem:support-moved-minimiser` with `B₃a^v_1 ≤ c`, let the data have `LastStageCutHyp` with the
constants `a` and `δ`, let `U_{1,2}` lie in the set `𝔘(α₀)` of the old sequence on `W⁺`, `α₀ ≤ c`,
and let `C'_d A (1 + B₆)(B₃a + δ) ≤ a^v_1`.  Then the averages of every continuation of
`U^{(N)}_{n,X}` and those of `U_{1,2}` are within `A (1 + B₆)(B₃a + α₀ + δ)` of each other on the
bonds of the layers of the label with both ends in `X^{∼-1} ∩ W⁺`.

A bond with an end in the domain of its scale of the cut sequence localised to `X` has the bound of
`DomainSeq.exists_bondDeviation_averages_minimisers_le`, from the one on the layers of this
sequence.  The others lie next to `∂𝒲₂`, where both averages are near `1`. -/
theorem exists_bondDeviation_averages_chainCutField_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {V W W₀ : Data G C.toScales} {a α₀ δ : ℝ}, 0 ≤ a → 0 ≤ α₀ → α₀ ≤ c → 0 ≤ δ →
      Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ →
      h𝒳.chainCutMember 𝔫.toBoundaryParams hL V W₀ ∈
        regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔫.cubeTest.hG α₀ →
      ∀ {U : GField G C.size},
      restrict ((C.pi n ℓ.ord_le).unionSites X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) i) b ≤
            ENNReal.ofReal (A * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ))) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, H₁⟩ := exists_bondDeviation_averages_stageMinimiser_one_le hr hG L
  obtain ⟨C₂, hC₂, c₂, hc₂, H₂⟩ := exists_deviationOnLayersLe_chainCutField hr hG L
  obtain ⟨A₃, c₃, hA₃, hc₃, H₃⟩ := exists_bondDeviation_averages_chainCutField_one_le hr
  obtain ⟨c₄, A₄, hc₄, hA₄, H₄⟩ := DomainSeq.exists_bondDeviation_averages_minimisers_le hr hG L
  refine ⟨min (min c₁ c₂) (min c₃ c₄), C₁ + A₃ + A₄ * (1 + C₂), by positivity, by nlinarith, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 X hX hL V W W₀ a α₀ δ ha hα₀ hαc hδ hε hD hmem U
    hU i hi b hb hbI hbW
  simp only [le_min_iff] at hBa hαc
  obtain ⟨⟨hBc₁, hBc₂⟩, -, hBc₄⟩ := hBa
  have hX' := h𝒳 X hX
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + Kd.B₆) * (K.B₃ * a + δ) := ⟨_, rfl⟩
  have hBαδ : K.B₃ * a + δ ≤ T := hT ▸ le_mul_of_one_le_left (by positivity) (by linarith)
  rw [← hT] at hε
  have hT₀ : 0 ≤ T := by linarith
  have hTa := Kd.le_of_Cd'_mul_le (by positivity) hε
  have hTa' : T ≤ K.a₁v := (le_mul_of_one_le_left hT₀ (by nlinarith)).trans hTa
  have haK : a ≤ K.a₁v := by
    have := le_mul_of_one_le_left ha K.one_le_B₃
    linarith
  have hBaK : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left haK K.B₃_nonneg
  have hT' : T ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) :=
    hT ▸ mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hα₀' : α₀ ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) :=
    (by linarith : α₀ ≤ K.B₃ * a + α₀ + δ).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have hδ' : 0 ≤ C₂ * (K.B₃ * a) + δ := by positivity
  have hBδ' : (1 + Kd.B₆) * (C₂ * (K.B₃ * a) + δ) ≤ C₂ * T := by
    have : C₂ * (K.B₃ * a) + δ ≤ C₂ * (K.B₃ * a + δ) := by nlinarith
    calc _ ≤ (1 + Kd.B₆) * (C₂ * (K.B₃ * a + δ)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by rw [hT]; ring
  -- the ends of the bond, and its blocks
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
  obtain ⟨hbΩ, hn₁, hn₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  by_cases hbc : b ∈ C.bondsMeeting i hi ((h𝒳.cutSeqOn 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites X)).Ω i)
  · have hcells : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.supportPlus :=
      subset_inter (C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
        ((Scales.cells_side_dvd_cells hi ℓ.ord_le hin).trans (C.cells_side_dvd_pi ℓ.ord_le)))
          hb₁ hb₂) (ℓ.containsLayerBlocks_supportPlus i hi b hb hw₁ hw₂)
    -- the two minimal configurations on the localised cut sequence
    obtain ⟨W', hW'⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
    have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
    have hg : 𝔫.cubeTest.eMc + 1 ≤ C.mT + C.k := by
      have := 𝔫.eMc_add_two_le; have := C.eM_le_mT; omega
    have hUe := hU.trans (hX'.stageMinimiser_eq hL 𝔫
      (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp W)
    have hCe := h𝒳.restrict_chainCutField_eq hL hS h𝔱 (V := V) (W₀ := W₀)
    rw [h𝔱.transport_eq, hS.a₀v_eq, hS.a₁v_eq] at hUe
    rw [hS.a₀v_eq, hS.a₁v_eq] at hCe
    have hdev := H₂ hS h𝔱 ha haK (hBaK.trans hBc₂) hδ hD hU
    have he : C.L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [hS.eMc_eq, hS.L_eq]
    have hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
      simpa only [MinimiserConstants.M₁_def, hS.L_eq, hS.eMc_eq] using hS.R₂_mul_M₁_le
    have hY : (C.grid (𝔫.cubeTest.eMc + 1) hg).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
      𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X)
    let W₂ := h𝒳.chainCutSupport hL 𝔫.M₁_le 𝔫.eMc_add_two_le W'
    let W₃ := W₂.localisedInter (heMc := 𝔫.cubeTest.heMc) (heMc_le := le_rfl) (hR := le_rfl)
      (hp := ℓ.ord_le) hY
      ((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans
        (hS.eMc_eq.ge.trans (Nat.le_succ _))) hS.cubeTest_M₁_pos hR₂
    have hW₂ : W₂.sites = ℓ.supportPlus := hW'
    have hW₃ : W₃.sites = (C.pi n ℓ.ord_le).unionSites X ∩ ℓ.supportPlus := by rw [← hW']; rfl
    obtain rfl := hS.L_eq
    obtain rfl := hS.r_eq
    refine (H₄ hS.isMinimalOrbit hKd hBc₄ hmT (hS.fits hS.eMc_eq.ge (by norm_num) _)
      (hS.fits hS.eMc_eq.ge (by norm_num) _) (hS.fits hS.eMc_eq.ge (by norm_num) _) he le_rfl
      (h𝒳.cutSeqOn_Ω_subset_stageLocalSeq hX hL 𝔫) (fun j ↦ DomainSeq.localisedSeq_Ω_subset j)
      (hS.stageSupport hX' hL P.depth) W₂ W₃ (hW₃ ▸ inter_subset_left)
      (hW₃ ▸ hW₂ ▸ inter_subset_right) ha hδ' ?_ hD.isRegularData_stage (hW₂ ▸ hD.isRegularData_cut)
      hUe (hW₂ ▸ hCe) (hW₃ ▸ hdev) (hW₃ ▸ hcells) hbc).trans (ENNReal.ofReal_le_ofReal ?_)
    · refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (add_le_add
        (by linarith : K.B₃ * a ≤ T) hBδ') (by linarith)).trans ?_) hCd').trans hε
      calc A₄ * (T + C₂ * T) = A₄ * (1 + C₂) * T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT₀
    · calc A₄ * ((1 + Kd.B₆) * (C₂ * (K.B₃ * a) + δ)) ≤ A₄ * ((1 + C₂) * T) :=
            mul_le_mul_of_nonneg_left (hBδ'.trans (by linarith)) (by linarith)
        _ = A₄ * (1 + C₂) * T := by ring
        _ ≤ _ := mul_le_mul (by linarith) hT' hT₀ (by positivity)
  · -- the bond lies next to the surface
    have hstrip {x : Site C.size} (hxI : x ∈ ℓ.componentInterior X) (hxΩ : x ∈ ℓ.Ω i)
        (hxc : x ∉ (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i) :
        x ∈ ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)) := by
      by_contra hxs
      exact hxc (mem_inter.2 ⟨mem_chainCutΩ_of_notMem_chainStrip 𝔫.M₁_le 𝔫.eMc_le_eM
        (h𝒳.Ω_subset_chainOldΩ i hxΩ) le_rfl hxs, (minimalΩ_of_le hin).ge
          (IsSmallOld.componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hin hxI)⟩)
    have hbc' := not_or.1 (mt Scales.mem_bondsMeeting.2 hbc)
    obtain ⟨hih, hbY⟩ := h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL 𝔫.eMc_add_two_le
      (Scales.mem_bondsMeeting.2 (hbΩ.imp (h𝒳.Ω_subset_chainOldΩ i ·) (h𝒳.Ω_subset_chainOldΩ i ·)))
      (Scales.mem_bondsMeeting.2 (hbΩ.imp (hstrip hI₁ · hbc'.1) (hstrip hI₂ · hbc'.2)))
    obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hnot {x : Site C.size} (hxY : x ∈ ℓ.chainCollar P 𝒳) (hxΩ : x ∉ ℓ.Ω (i + 1)) :
        x ∉ ℓ.chainOldΩ P 𝒳 (i + 1) := fun h ↦
      hxΩ (chainOldΩ_of_le_oldOrder (h𝒳.le_oldOrder_of_mem_chainCollar hL hxY h) ▸ h)
    have h₁ := H₁ hS h𝔱 ha haK (hBaK.trans hBc₁) hδ hD hU (hi := hi) hih b
      (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hY₁, hb₁⟩, mem_inter.2 ⟨hY₂, hb₂⟩⟩)
    have h₃ := H₃ hS hα₀ hαc.2.1 ⟨X, hX⟩ (hD.isRegularData_cut.mono haK) hmem (hi := hi) hih b hbY
      fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hnot hY₁ hn₁) (hnot hY₂ hn₂)
    rw [bondDeviation_comm] at h₃
    refine (bondDeviation_le_add _ 1 _ b).trans ((add_le_add h₁ h₃).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT₁ : C₁ * (K.B₃ * a) + δ ≤ C₁ * T := by nlinarith
    have hS₀ : 0 ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) := by positivity
    have h₄ := mul_le_mul_of_nonneg_left hT' (by linarith : 0 ≤ C₁)
    have h₅ := mul_le_mul_of_nonneg_left hα₀' (by linarith : 0 ≤ A₃)
    have h₆ : 0 ≤ A₄ * (1 + C₂) * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ)) := by positivity
    linarith

end Averages

end CoreLean.WilsonLoop.Label.AreSmallOld
