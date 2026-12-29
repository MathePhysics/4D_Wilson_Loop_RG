module

public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.ChainCutSource
public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.FineDataAverages
public import CoreLean.WilsonLoop.Core.LabelDataLastStage
public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.LabelStageAverages
public import CoreLean.WilsonLoop.Core.StepTopLayer
public import CoreLean.WilsonLoop.Core.ThirdConfigDomains

/-!
# Minimal configurations near the last stage of a component

In a treated component `X` the stages of a term end with the configuration `U^{(N)}_{n,X}` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:successive-sequences`).  The chain compares it with
minimal configurations of other sequences: with the member `U_{1,2}` of the cut sequence
(`lem:third-link-identity`), and, inside and outside the surface `∂𝒲₂`, with the two configurations
of which the gauge field of the third pair is made (`eq:third-constraint`).  This file bounds the
averages for all of them at once.

In `X` the last sequence of the stages is the old sequence `{Ω''_i}` of the chain, localised to `X`,
and the cut sequence differs from it next to `∂𝒲₂` only.  Let `D` be a sequence with the domains of
the cut sequence in `X ∩ Y`.  Localised to `X` it is smaller than both.  On the bonds of its layers
the averages are near each other:

* next to `∂𝒲₂`, in `𝒲₃ \ 𝒲₁`, those of the minimiser of `D` are `1`, and `U^{(N)}_{n,X}` is there
  in the axial gauge on the layer `h`, with data near `1` (`cor:axial-straight`);
* on the bonds of the old sequence both are data;
* on the outer bonds of the localisation, near `∂X`, the average of `U^{(N)}_{n,X}` is that of the
  straight extension of the data of the layer `n`, and the minimiser of `D` is in the axial gauge
  there.

By `prop:comparison`(i) and `lem:support-moved-minimiser` the bound extends to every bond with an
end in the domain of its scale.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.cutSeqOn`: the cut sequence localised to a set.
* `CoreLean.WilsonLoop.Label.AreSmallOld.IsLastStageNear`: data near those of the last stage.

## Main statements

In `CoreLean.WilsonLoop.Label.AreSmallOld`:

* `mem_stageSeq_Ω_iff`, `mem_cutSeqOn_Ω_iff_of_notMem_chainStrip`,
  `chainCollar_inter_subset_stageLocalSeq`, `le_oldOrder_and_mem_bondsWithin_chainCollar`,
  `le_oldOrder_and_mem_chainCollar_of_mem_chainStrip`,
  `mem_bondsMeeting_cutSeqOn_or_mem_chainCollar`: the sequences in a component, and the bonds next
  to `∂𝒲₂`.
* `bondDeviation_chainCutData_le`: the data `V''` and `𝖵^c` on the layers of the old sequence.
* `isLastStageNear_of_eq_chainCutData`: data which are `𝖵^c` in the component are near those of the
  last stage.
* `exists_deviationOnLayersLe_of_isLastStageNear`: the averages on the layers of `D` localised to
  the component.
* `exists_bondDeviation_averages_le_of_isLastStageNear`: the averages on every bond with an end in
  the domain of its scale.

## References

* Core, `lem:third-link-identity`, `prop:chain-regular`, `def:chain-sequences`,
  `lem:chain-sequences`, `def:successive-sequences`, `prop:comparison`(i),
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

/-- **In `X ∩ Y`, off the strip next to `∂𝒲₂`, a part of the cut sequence localised to `X` has the
domains of the localised last sequence of the stages** (Core, `lem:chain-sequences`(ii)). -/
theorem mem_localisedSeq_Ω_iff_of_notMem_chainStrip
    {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27} {Y : Finset (Site C.size)}
    (hsub : ∀ i, D.Ω i ⊆ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i)
    (hmem : ∀ i, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ Y →
      x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i → x ∈ D.Ω i)
    {i : ℕ} {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxY : x ∈ Y)
    (hxd : x ∉ ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n))) :
    x ∈ (D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i ↔
        x ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).Ω i := by
  rw [← h𝒳.mem_cutSeqOn_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hx le_rfl hxd]
  exact ⟨fun h ↦ mem_inter.2 ⟨hsub i (mem_inter.1 h).1, (mem_inter.1 h).2⟩,
    fun h ↦ mem_inter.2 ⟨hmem i x hx hxY (mem_inter.1 h).1, (mem_inter.1 h).2⟩⟩

/-- The bonds of `T^{(h)}` in `𝒲₃ \ 𝒲₁` are bonds of the layer `h` of `{Ω''_i}`. -/
theorem mem_layerBonds_stageSeq_oldOrder (hh : P.oldOrder n ≤ C.k)
    {c : Fin 4 × Site (C.cellNum (P.oldOrder n))} (hc : c ∈ C.bondsWithin (P.oldOrder n) hh
      (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X)) :
    c ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds (P.oldOrder n) hh := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc
  have h₁' := mem_inter.1 h₁
  have h₂' := mem_inter.1 h₂
  rw [DomainSeq.mem_layerBonds, h𝒳.mem_stageSeq_Ω_iff hX hL h₁'.2,
    h𝒳.mem_stageSeq_Ω_iff hX hL h₁'.2, h𝒳.mem_stageSeq_Ω_iff hX hL h₂'.2,
    h𝒳.mem_stageSeq_Ω_iff hX hL h₂'.2]
  exact ⟨.inl (h𝒳.chainCollar_subset_chainOldΩ h₁'.1),
    disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ h₁'.1,
    disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ h₂'.1⟩

omit h𝒳 hX hL 𝔫 in
/-- The blocks of a bond of the layers of the label with both ends in a component lie in it. -/
theorem bondCells_subset_unionSites_of_mem_layerBonds {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  exact C.bondCells_subset hi ((CubeGrid.isUnion_unionSites X).of_dvd
    ((Scales.cells_side_dvd_cells hi ℓ.ord_le hin).trans (C.cells_side_dvd_pi ℓ.ord_le))) h₁ h₂

include h𝒳 hL in
/-- **The bonds of the layers of the label next to `∂𝒲₂`** (Core, `lem:third-link-identity`,
`eq:separation`): a bond of the layer `i` of the label with both ends in a component `X` and an end
within `ρ_h` of `∂𝒲₂` has `i ≤ h`, its ends lie in `𝒲₃ \ 𝒲₁`, and none lies in `Ω''_{i+1}`. -/
theorem le_oldOrder_and_mem_chainCollar_of_mem_chainStrip {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hs : b ∈ C.bondsMeeting i hi (ℓ.chainStrip P 𝒳 (C.minimalDepthBound eMc (P.oldOrder n)))) :
    i ≤ P.oldOrder n ∧
      b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) ∧
        b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) := by
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hbΩ, hn₁, hn₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  obtain ⟨hih, hbY⟩ := h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL heMc
    (Scales.mem_bondsMeeting.2 (hbΩ.imp (h𝒳.Ω_subset_chainOldΩ i ·) (h𝒳.Ω_subset_chainOldΩ i ·)))
    hs
  obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
  have hnot {x : Site C.size} (hxY : x ∈ ℓ.chainCollar P 𝒳) (hxΩ : x ∉ ℓ.Ω (i + 1)) :
      x ∉ ℓ.chainOldΩ P 𝒳 (i + 1) := fun h ↦
    hxΩ (chainOldΩ_of_le_oldOrder (h𝒳.le_oldOrder_of_mem_chainCollar hL hxY h) ▸ h)
  exact ⟨hih, Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hY₁, hX₁⟩, mem_inter.2 ⟨hY₂, hX₂⟩⟩, fun h ↦
    (Scales.mem_bondsMeeting.1 h).elim (hnot hY₁ hn₁) (hnot hY₂ hn₂)⟩

/-- **The bonds of the layers of the label in a component, and the surface `∂𝒲₂`** (Core,
`lem:third-link-identity`): a bond of the layer `i` of the label with both ends in `X^{∼-1}` has an
end in the domain `i` of the cut sequence localised to `X`, or it lies next to `∂𝒲₂`: then `i ≤ h`,
its ends lie in `𝒲₃ \ 𝒲₁`, and none lies in `Ω''_{i+1}`. -/
theorem mem_bondsMeeting_cutSeqOn_or_mem_chainCollar {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) :
    b ∈ C.bondsMeeting i hi ((h𝒳.cutSeqOn 𝔫.toBoundaryParams hL
        ((C.pi n ℓ.ord_le).unionSites X)).Ω i) ∨
      i ≤ P.oldOrder n ∧
        b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) ∧
          b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) := by
  refine or_iff_not_imp_left.2 fun hbc ↦ ?_
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  obtain ⟨hbΩ, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hstrip {x : Site C.size} (hxI : x ∈ ℓ.componentInterior X) (hxΩ : x ∈ ℓ.Ω i)
      (hxc : x ∉ (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i) :
      x ∈ ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)) := by
    by_contra hxs
    exact hxc (mem_inter.2 ⟨mem_chainCutΩ_of_notMem_chainStrip 𝔫.M₁_le 𝔫.eMc_le_eM
      (h𝒳.Ω_subset_chainOldΩ i hxΩ) le_rfl hxs, (minimalΩ_of_le hin).ge
        (componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hin hxI)⟩)
  have hbc' := not_or.1 (mt Scales.mem_bondsMeeting.2 hbc)
  exact h𝒳.le_oldOrder_and_mem_chainCollar_of_mem_chainStrip hL 𝔫.eMc_add_two_le hb
    (Scales.bondsWithin_mono (componentInterior_subset X) hbI)
      (Scales.mem_bondsMeeting.2 (hbΩ.imp (hstrip hI₁ · hbc'.1) (hstrip hI₂ · hbc'.2)))

include h𝒳 hX in
/-- **The data `𝖵^c` near the data of the term on the last layers of a component** (Core,
`def:chain-members`(i), `def:box-fluctuation`(i)): if `V''` is within `δ` of `𝖵^c` on the bonds
`𝐁₀` of the box, it is so on every bond in `X` of a layer of `{Ω''_i}`.  The two differ at most on
the bonds with an end in `Λ_X` and none in `W_h^{∼1}`, and these are the bonds `𝐁₀`. -/
theorem bondDeviation_chainCutData_le {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    {V W₀ : Data G C.toScales} {δ : ℝ}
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

/-! ### The averages of the last stage and of a minimal configuration -/

section Averages

variable [CompactSpace G.carrier]

/-- **A configuration which is near the last stage of a component** (Core,
`def:chain-sequences`(ii), `def:chain-members`, `prop:chain-regular`).  `W` are the data `V^{(N)}`
of the last stage of `X`, and `V` are data for a sequence `D` on a set `Y`.  In `X ∩ Y` the domains
of `D` are those of the cut sequence, both data are regular with the constant `a`, next to the
surface `∂𝒲₂`, in `𝒲₃ \ 𝒲₁`, the data `W` of the layer `h` are within `δ` of `1` and `V` is `1`,
and the two are within `δ` of each other on the common bonds of the layers.  The field `isUnion`
requires `Y ∩ (X ∖ Λ_X)` to be a union of cells of the scale `n`.

The cut sequence itself on `W⁺` is the case `LastStageCutHyp.isLastStageNear`; the other cases are
the parts of the cut sequence on the two sides of `∂𝒲₂` (`isLastStageNear_of_cutSide`). -/
structure IsLastStageNear (D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27)
    (Y : Finset (Site C.size)) (W V : Data G C.toScales) (a δ : ℝ) : Prop where
  /-- The domains of `D` lie in those of the cut sequence. -/
  subset_Ω : ∀ i, D.Ω i ⊆ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i
  /-- In `X ∩ Y` they are those of the cut sequence. -/
  mem_Ω : ∀ i, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ Y →
    x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i → x ∈ D.Ω i
  /-- The part of `Y` in `X \ Λ_X` is a union of cells of the scale `n`. -/
  isUnion : (C.cells n ℓ.ord_le).IsUnion
    (Y ∩ ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X))
  /-- The data of the last stage are regular. -/
  isRegularData_stage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
    (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a
  /-- The data `V` are regular for `D` on `Y`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr D Y V a
  /-- The data `W` of the layer `h` are near `1` in `𝒲₃ \ 𝒲₁`. -/
  bondDeviation_one_le : ∀ hh, ∀ b ∈ C.bondsWithin (P.oldOrder n) hh
    (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
      bondDeviation (W (P.oldOrder n)) 1 b ≤ ENNReal.ofReal δ
  /-- The data `V` are `1` in `𝒲₃ \ 𝒲₁`. -/
  eq_one : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi, b ∈ C.bondsWithin i hi Y →
    b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) →
      V i b.1 b.2 = 1
  /-- The two data are near each other on the common bonds of the layers. -/
  bondDeviation_le : ∀ i (hi : i ≤ C.k), ∀ b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi,
    b ∈ D.layerBonds i hi → b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ Y) →
      bondDeviation (W i) (V i) b ≤ ENNReal.ofReal δ

/-- **Data near the last stage from the data `𝖵^c`** (Core, `def:chain-members`(i),
`prop:chain-regular`): let the data `W` of the last stage be within `δ` of `𝖵^c`, formed with `W`
itself, on the bonds `𝐁₀` of the box, and let the data `V` of `D` be `𝖵^c` in `X ∩ Y`.  Then
`IsLastStageNear` holds, if `D` has in `X ∩ Y` the domains of the cut sequence and the data are
regular. -/
theorem isLastStageNear_of_eq_chainCutData {D : DomainSeq C.toScales 𝔫.cubeTest.eMc
    𝔫.cubeTest.heMc 27} {Y : Finset (Site C.size)} {W W₀ V : Data G C.toScales} {a δ : ℝ}
    (hsub : ∀ i, D.Ω i ⊆ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i)
    (hmem : ∀ i, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ Y →
      x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i → x ∈ D.Ω i)
    (hunion : (C.cells n ℓ.ord_le).IsUnion
      (Y ∩ ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X)))
    (hstage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a)
    (hreg : IsRegularData 𝔫.cubeTest.hr D Y V a)
    (hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation (W i) (ℓ.chainCutData P 𝒳 W W₀ i) b ≤ ENNReal.ofReal δ)
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ Y) →
        V i b.1 b.2 = ℓ.chainCutData P 𝒳 W W₀ i b.1 b.2) :
    h𝒳.IsLastStageNear hX hL 𝔫 D Y W V a δ where
  subset_Ω := hsub
  mem_Ω := hmem
  isUnion := hunion
  isRegularData_stage := hstage
  isRegularData := hreg
  bondDeviation_one_le hh c hc := by
    have hlt := (h𝒳 X hX).oldOrder_lt
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc
    have hone : ℓ.chainCutData P 𝒳 W W₀ (P.oldOrder n) c.1 c.2 = 1 :=
      chainCutData_eq_one_of_mem_bondsWithin hh hlt
        (sdiff_subset.trans h𝒳.chainNbhd_three_subset_chainReducedRegion)
          (Scales.bondsWithin_mono inter_subset_left hc) fun h ↦
        (Scales.mem_bondsMeeting.1 h).elim (mem_chainCollar.1 (mem_inter.1 h₁).1).2
          (mem_chainCollar.1 (mem_inter.1 h₂).1).2
    exact (bondDeviation_congr rfl hone.symm).trans_le (h𝒳.bondDeviation_chainCutData_le hX hL hbox
      (h𝒳.mem_layerBonds_stageSeq_oldOrder hX hL hh hc) (Scales.bondsWithin_mono
        inter_subset_right hc))
  eq_one j hj b hb hbY hbc := (hV j hj b hb (Scales.mem_bondsWithin.2
      ⟨mem_inter.2 ⟨(mem_inter.1 (Scales.mem_bondsWithin.1 hbc).1).2,
          (Scales.mem_bondsWithin.1 hbY).1⟩,
        mem_inter.2 ⟨(mem_inter.1 (Scales.mem_bondsWithin.1 hbc).2).2,
          (Scales.mem_bondsWithin.1 hbY).2⟩⟩)).trans
    (h𝒳.chainCutData_eq_one hL hj (((DomainSeq.mem_layerBonds _).1 hb).1.imp (hsub j ·) (hsub j ·))
      (Scales.bondsWithin_mono inter_subset_left hbc))
  bondDeviation_le i hi b hb hbD hbX := by
    rw [bondDeviation_congr rfl (hV i hi b hbD hbX)]
    exact h𝒳.bondDeviation_chainCutData_le hX hL hbox hb (Scales.bondsWithin_mono
      inter_subset_left hbX)

/-- **Data near the last stage on either side of `∂𝒲₂`** (Core, `def:chain-sequences`(iii),
`lem:chain-sequences`(iii), `def:chain-members`(i)).  The inner and outer domains are the cut
domains intersected with the corresponding support at positive scales.  The whole of `X ∖ Λ_X`
is on the outer side, so both supports satisfy `IsLastStageNear.isUnion`. -/
theorem isLastStageNear_of_cutSide {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
    {Y : Finset (Site C.size)} {W W₀ V : Data G C.toScales} {a δ : ℝ}
    (hside : (D = h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM ∧
        Y = ℓ.chainNbhd P 𝒳 2) ∨
      (D = outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] ∧ Y = ℓ.chainOuterRegion P 𝒳))
    (hstage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a)
    (hreg : IsRegularData 𝔫.cubeTest.hr D Y V a)
    (hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation (W i) (ℓ.chainCutData P 𝒳 W W₀ i) b ≤ ENNReal.ofReal δ)
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ D.layerBonds i hi,
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ Y) →
        V i b.1 b.2 = ℓ.chainCutData P 𝒳 W W₀ i b.1 b.2) :
    h𝒳.IsLastStageNear hX hL 𝔫 D Y W V a δ := by
  have hΩ (i : ℕ) (hi : 1 ≤ i) :
      D.Ω i = ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i ∩ Y := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h𝒳.chainInnerSeq_Ω hL 𝔫.toBoundaryParams.eMc_le_eM hi
    · exact h𝒳.chainOuterSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le hi
  refine h𝒳.isLastStageNear_of_eq_chainCutData hX hL 𝔫 ?_ ?_ ?_ hstage hreg hbox hV
  · rintro (_ | i)
    · change D.Ω 0 ⊆ cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω 0
      simp [DomainSeq.Ω_zero]
    · rw [hΩ _ (Nat.succ_pos i)]
      exact inter_subset_left
  · rintro (_ | i) x _ hx h
    · simp [DomainSeq.Ω_zero]
    · rw [hΩ _ (Nat.succ_pos i)]
      exact mem_inter.2 ⟨h, hx⟩
  · have hd : Disjoint (ℓ.chainNbhd P 𝒳 2)
        ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) := by
      refine disjoint_left.2 fun x hx h ↦ (mem_sdiff.1 h).2 ?_
      rw [← h𝒳.treatedBoxRegion_inter_unionSites hX]
      exact mem_inter.2 ⟨h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (h𝒳.chainNbhd_three_subset_chainReducedRegion (chainNbhd_mono (by norm_num) hx)),
        (mem_sdiff.1 h).1⟩
    rcases hside with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [disjoint_iff_inter_eq_empty.1 hd]
      exact CubeGrid.isUnion_empty
    · rw [chainOuterRegion, inter_eq_right.2 (fun _ hx ↦ mem_compl.2 fun h ↦
        disjoint_left.1 hd h hx)]
      exact ((CubeGrid.isUnion_unionSites X).sdiff (h𝒳 X hX).isUnion_treatedBox).of_dvd
        (C.cells_side_dvd_pi ℓ.ord_le)

variable [NeZero N]

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the configuration of the last stage next to `∂𝒲₂` are near `1`**, from the
data (Core, `prop:chain-regular`, `cor:axial-straight`): if the data `V^{(N)}` are regular with the
constant `a`, and those of the layer `h` within `δ` of `1` in `𝒲₃ \ 𝒲₁`, then the averages of
`U^{(N)}_{n,X}` at the scales `i ≤ h` are there within `C_s B₃ a + δ` of `1`. -/
theorem exists_bondDeviation_averages_stageMinimiser_one_le_of_data {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {W : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a →
      (∀ hh, ∀ b ∈ C.bondsWithin (P.oldOrder n) hh
        (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
          bondDeviation (W (P.oldOrder n)) 1 b ≤ ENNReal.ofReal δ) →
      ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) 1 b ≤
          ENNReal.ofReal (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL W a δ ha haK hac hδ hreg hone U hU i hi hih b hb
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
  have key := H HU ha (hS.a₁v_eq ▸ haK) K.B₃_nonneg hac hδ hreg hUe hh hY
    (fun x hx ↦ mem_inter.2 ⟨hX'.mem_componentSupport_of_notMem_oldNbhd (mem_inter.1 hx).2 fun h ↦
      (mem_chainCollar.1 (mem_inter.1 hx).1).2 (mem_chainNbhd.2 ⟨X, hX, h⟩), hsub hx⟩) (A := 1)
        (fun c hc ↦ ?_) hi hih b hb
  · have h1 : Data.averages 𝔫.cubeTest.hr (straightExt C.toScales (P.oldOrder n) hh 1) i = 1 := by
      rw [straightExt_one, Data.averages_apply_of_le _ _ hi, fieldAverage_one]
    rwa [h1] at key
  -- the data on the bonds of `T^{(h)}` there are data of the layer
  have hcl := h𝒳.mem_layerBonds_stageSeq_oldOrder hX hL hh hc
  exact (bondDeviation_congr (hX'.stageLocalData_of_mem hL 𝔫 hh hcl) rfl).trans_le (hone hh c hc)

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the last stage and of a minimiser near it on the layers of the localised
sequence** (Core, `lem:third-link-identity`, `prop:chain-regular`).  Let `F` be the axial minimiser
for data with `IsLastStageNear`.  On the layers of `D` localised to `X` the averages of
`U^{(N)}_{n,X}` and of `F` are within `C_s B₃ a + δ` of each other, on the bonds with both ends in
`X ∩ W⁺ ∩ Y`.  Next to `∂𝒲₂` both are near `1`; on the layers of the old sequence both are data; on
the outer bonds of the localisation the average of `U^{(N)}_{n,X}` is that of the straight extension
of the data of the layer `n`, on which `F` is in the axial gauge. -/
theorem exists_deviationOnLayersLe_of_isLastStageNear {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27} {Y : Finset (Site C.size)}
      {W V : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      D.MinimiserUniquenessHyp 𝔫.cubeTest.hr Y 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ →
      IsLastStageNear h𝒳 hX hL 𝔫 D Y W V a δ → ∀ {U F : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      restrict Y F = axialMinimiser 𝔫.cubeTest.hr D Y 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v V →
      (Data.averages 𝔫.cubeTest.hr U).DeviationOnLayersLe
        (D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
          𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le)
        (ℓ.componentSupport X ∩ Y) (Data.averages 𝔫.cubeTest.hr F)
        (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, H₁⟩ :=
    exists_bondDeviation_averages_stageMinimiser_one_le_of_data hr hG L
  obtain ⟨C₂, hC₂, c₂, hc₂, H₂⟩ :=
    exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le hr hG
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL D Y W V a δ ha haK hac hδ HC hD U F hU hF j hj b hb h₁ h₂
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hX' := h𝒳 X hX
  have hlt := hX'.oldOrder_lt
  obtain ⟨hb₁S, hb₁W⟩ := mem_inter.1 h₁
  obtain ⟨hb₂S, hb₂W⟩ := mem_inter.1 h₂
  have hb₁X := ℓ.componentSupport_subset X hb₁S
  have hb₂X := ℓ.componentSupport_subset X hb₂S
  have hjn := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  -- the two configurations are minimal, with their data
  have HU := (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp
  have haK' := hS.a₁v_eq ▸ haK
  have hdU (hbs : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj) :
      Data.averages 𝔫.cubeTest.hr U j b.1 b.2 = hX'.stageLocalData hL 𝔫 P.depth W j b.1 b.2 := by
    rw [Data.averages_apply_congr_of_restrict_eq (hU.trans ((hX'.stageMinimiser_eq hL 𝔫 HU W).trans
      (restrict_extend (hX'.stageLocalData hL 𝔫 P.depth W).background _).symm)) hj
      (HU.containsLayerBlocks j hj b hbs hb₁S hb₂S), Data.averages_apply_of_le _ _ hj]
    exact (HU.axialMinimiser_mem_constraintSet 𝔫.𝔱 ha haK' hD.isRegularData_stage).2 j hj b hbs
      hb₁S hb₂S
  have hdC (hbs : b ∈ D.layerBonds j hj) :
      Data.averages 𝔫.cubeTest.hr F j b.1 b.2 = V j b.1 b.2 := by
    rw [Data.averages_apply_congr_of_restrict_eq (hF.trans (restrict_extend V.background _).symm) hj
      (HC.containsLayerBlocks j hj b hbs hb₁W hb₂W), Data.averages_apply_of_le _ _ hj]
    exact (HC.axialMinimiser_mem_constraintSet _ ha haK' hD.isRegularData).2 j hj b hbs hb₁W hb₂W
  have hbΩ : b ∈ C.bondsMeeting j hj (ℓ.chainOldΩ P 𝒳 j) := Scales.mem_bondsMeeting.2 <|
    ((DomainSeq.mem_layerBonds _).1 hb).1.imp
      (fun h ↦ chainCutΩ_subset_chainOldΩ j (hD.subset_Ω j (mem_inter.1 h).1))
      (fun h ↦ chainCutΩ_subset_chainOldΩ j (hD.subset_Ω j (mem_inter.1 h).1))
  by_cases hs : b ∈ C.bondsMeeting j hj
      (ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)))
  · -- a bond next to the surface
    obtain ⟨hjh, hbY⟩ := h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL 𝔫.eMc_add_two_le hbΩ hs
    obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
      Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hY₁, hb₁X⟩, mem_inter.2 ⟨hY₂, hb₂X⟩⟩
    have hmin {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳)
        (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxΩ : x ∉ (D.localisedSeq 𝔫.cubeTest.eMc
          𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n
            ℓ.ord_le).Ω (j + 1)) : x ∉ D.Ω (j + 1) := fun h ↦ by
      refine hxΩ (mem_inter.2 ⟨h, (minimalΩ_of_le (by omega)).ge ?_⟩)
      exact hX'.oldNbhd_subset_minimalDomain (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl hlt
        hjh ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).1
          (mem_chainCollar.1 hx).1)
    obtain ⟨hb₀, hb₃, hb₄⟩ := (DomainSeq.mem_layerBonds _).1 hb
    have hbD : b ∈ D.layerBonds j hj := (DomainSeq.mem_layerBonds _).2
      ⟨hb₀.imp (fun h ↦ (mem_inter.1 h).1) (fun h ↦ (mem_inter.1 h).1),
        hmin hY₁ hb₁X hb₃, hmin hY₂ hb₂X hb₄⟩
    rw [bondDeviation_congr rfl (W' := 1) ((hdC hbD).trans
      (hD.eq_one j hj b hbD (Scales.mem_bondsWithin.2 ⟨hb₁W, hb₂W⟩) hbc))]
    refine (H₁ hS h𝔱 ha haK hac₁ hδ hD.isRegularData_stage hD.bondDeviation_one_le hU hjh b
      hbc).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_left _ _
  -- elsewhere the two sequences have the same domains
  have hs₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hs)
  have hbs : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj := by
    refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hb
    rcases hx with rfl | rfl
    · exact h𝒳.mem_localisedSeq_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hD.subset_Ω hD.mem_Ω
        hb₁X hb₁W hs₁.1
    · exact h𝒳.mem_localisedSeq_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hD.subset_Ω hD.mem_Ω
        hb₂X hb₂W hs₁.2
  by_cases hl : b ∈ (hX'.stageSeq hL P.depth).layerBonds j hj
  · -- both averages are data
    have hbc : b ∈ D.layerBonds j hj := by
      have hiff {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxY : x ∈ Y)
          (hxs : x ∉ ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n))) (i : ℕ) :
          x ∈ (hX'.stageSeq hL P.depth).Ω i ↔ x ∈ D.Ω i :=
        (h𝒳.mem_stageSeq_Ω_iff hX hL hxX).trans
          ⟨fun h ↦ hD.mem_Ω i x hxX hxY
            (mem_chainCutΩ_of_notMem_chainStrip 𝔫.M₁_le 𝔫.eMc_le_eM h le_rfl hxs),
            fun h ↦ chainCutΩ_subset_chainOldΩ i (hD.subset_Ω i h)⟩
      refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hl
      rcases hx with rfl | rfl
      exacts [hiff hb₁X hb₁W hs₁.1 i, hiff hb₂X hb₂W hs₁.2 i]
    rw [bondDeviation_congr ((hdU hbs).trans (hX'.stageLocalData_of_mem hL 𝔫 hj hl)) (hdC hbc)]
    refine (hD.bondDeviation_le j hj b hl hbc (Scales.mem_bondsWithin.2
      ⟨mem_inter.2 ⟨hb₁X, hb₁W⟩, mem_inter.2 ⟨hb₂X, hb₂W⟩⟩)).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (mul_nonneg ?_ hα)))
    exact zero_le_one.trans (hC₁.trans (le_max_left _ _))
  -- an outer bond of the localisation
  have hbΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBox P X) := fun h ↦
    hl (hX'.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 hbs h)
  have hΛ₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  -- `X \ Λ_X` lies in the layer `n` of the two sequences
  have hold {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) :
      x ∈ ℓ.chainOldΩ P 𝒳 n := by
    obtain ⟨hxX, hxΛ⟩ := mem_sdiff.1 hx
    exact h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2
      ⟨unionSites_subset_treatedRegion hX hxX, fun h ↦ hxΛ
        (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hxX⟩)⟩)
  have hnot (x : Site C.size) : x ∉ ℓ.chainOldΩ P 𝒳 (n + 1) := by
    rw [chainOldΩ_of_gt n.lt_succ_self]
    exact notMem_empty x
  have hDn {x : Site C.size}
      (hx : x ∈ Y ∩ ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X)) :
      x ∈ D.Ω n \ D.Ω (n + 1) := by
    obtain ⟨hxY, hx⟩ := mem_inter.1 hx
    refine mem_sdiff.2 ⟨hD.mem_Ω n x (mem_sdiff.1 hx).1 hxY ?_, fun h ↦
      hnot x (chainCutΩ_subset_chainOldΩ _ (hD.subset_Ω _ h))⟩
    rw [chainCutΩ_of_gt hlt]
    exact hold hx
  obtain rfl := hS.r_eq
  have key := H₂ HC ha haK' K.B₃_nonneg hac₂ hδ hD.isRegularData hF ℓ.ord_le hD.isUnion
    (fun x hx ↦ mem_inter.2 ⟨(mem_inter.1 hx).1, hDn hx⟩)
    (A := W n) (fun c hc ↦ ?_) hj hjn b (Scales.mem_bondsWithin.2
      ⟨mem_inter.2 ⟨hb₁W, mem_sdiff.2 ⟨hb₁X, hΛ₁.1⟩⟩,
        mem_inter.2 ⟨hb₂W, mem_sdiff.2 ⟨hb₂X, hΛ₁.2⟩⟩⟩)
  · rw [bondDeviation_congr ((hdU hbs).trans (hX'.stageLocalData_of_notMem hL 𝔫 hj hl)) rfl,
      bondDeviation_comm, cubeData_eq_averages]
    refine key.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_max_right _ _
  -- the two data are near each other there
  obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hc
  have hX₁ := (mem_sdiff.1 (mem_inter.1 hc₁).2).1
  have hX₂ := (mem_sdiff.1 (mem_inter.1 hc₂).2).1
  rw [bondDeviation_comm]
  refine hD.bondDeviation_le n ℓ.ord_le c ?_ ?_ (Scales.mem_bondsWithin.2
    ⟨mem_inter.2 ⟨hX₁, (mem_inter.1 hc₁).1⟩, mem_inter.2 ⟨hX₂, (mem_inter.1 hc₂).1⟩⟩)
  · rw [DomainSeq.mem_layerBonds, h𝒳.mem_stageSeq_Ω_iff hX hL hX₁,
      h𝒳.mem_stageSeq_Ω_iff hX hL hX₁, h𝒳.mem_stageSeq_Ω_iff hX hL hX₂,
      h𝒳.mem_stageSeq_Ω_iff hX hL hX₂]
    exact ⟨.inl (hold (mem_inter.1 hc₁).2), hnot _, hnot _⟩
  · exact (DomainSeq.mem_layerBonds _).2 ⟨.inl (mem_sdiff.1 (hDn hc₁)).1,
      (mem_sdiff.1 (hDn hc₁)).2, (mem_sdiff.1 (hDn hc₂)).2⟩

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the last stage and of a minimiser near it** (Core,
`lem:third-link-identity`, `prop:comparison`(i), `lem:support-moved-minimiser`).  There are `c > 0`
and `A ≥ 1`, depending on `G`, `r_G` and `L` only, such that for numbers with `B₃a^v_1 ≤ c`, data
with `IsLastStageNear` on a support `Y`, and `C'_d A (1 + B₆)(B₃a + δ) ≤ a^v_1`, the averages of
`U^{(N)}_{n,X}` and of the axial minimiser `F` are within `A (1 + B₆)(B₃a + δ)` of each other on
every bond with its blocks in `X ∩ W⁺ ∩ Y` and an end in the domain of its scale of `D` localised to
`X`. -/
theorem exists_bondDeviation_averages_le_of_isLastStageNear {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27}
      {heM₁ : K.eM₁ ≤ C.mT + C.k} (Y : D.Support K.eM₁ heM₁ K.R₂)
      {W V : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → 0 ≤ δ →
      Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      IsLastStageNear h𝒳 hX hL 𝔫 D Y.sites W V a δ → ∀ {U F : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      restrict Y.sites F = axialMinimiser 𝔫.cubeTest.hr D Y.sites 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
          𝔫.cubeTest.a₁v V →
      ∀ {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)},
        C.bondCells hi b ⊆ ℓ.componentSupport X ∩ Y.sites →
        b ∈ C.bondsMeeting i hi ((D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr F i) b ≤
          ENNReal.ofReal (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) := by
  obtain ⟨C₂, hC₂, c₂, hc₂, H₂⟩ := exists_deviationOnLayersLe_of_isLastStageNear hr hG L
  obtain ⟨c₄, A₄, hc₄, hA₄, H₄⟩ := DomainSeq.exists_bondDeviation_averages_minimisers_le hr hG L
  refine ⟨min c₂ c₄, A₄ * (1 + C₂), by positivity, by nlinarith, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 X hX hL D heM₁ Y W V a δ ha hδ hε hD U F hU hF i
    hi b hcells hbc
  obtain ⟨hBc₂, hBc₄⟩ := le_min_iff.1 hBa
  have hX' := h𝒳 X hX
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + Kd.B₆) * (K.B₃ * a + δ) := ⟨_, rfl⟩
  have hBαδ : K.B₃ * a + δ ≤ T := hT ▸ le_mul_of_one_le_left (by positivity) (by linarith)
  rw [← hT] at hε ⊢
  have hT₀ : 0 ≤ T := by linarith
  have hTa := Kd.le_of_Cd'_mul_le (by positivity) hε
  have hTa' : T ≤ K.a₁v := (le_mul_of_one_le_left hT₀ (by nlinarith)).trans hTa
  have haK : a ≤ K.a₁v := by
    have := le_mul_of_one_le_left ha K.one_le_B₃
    linarith
  have hBaK : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left haK K.B₃_nonneg
  have hδ' : 0 ≤ C₂ * (K.B₃ * a) + δ := by positivity
  have hBδ' : (1 + Kd.B₆) * (C₂ * (K.B₃ * a) + δ) ≤ C₂ * T := by
    have : C₂ * (K.B₃ * a) + δ ≤ C₂ * (K.B₃ * a + δ) := by nlinarith
    calc _ ≤ (1 + Kd.B₆) * (C₂ * (K.B₃ * a + δ)) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by rw [hT]; ring
  -- the two minimal configurations on the localised sequence
  have HY := (hS.minimiserHyp hS.eMc_eq.ge D Y).toMinimiserUniquenessHyp
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have hg : 𝔫.cubeTest.eMc + 1 ≤ C.mT + C.k := by
    have := 𝔫.eMc_add_two_le; have := C.eM_le_mT; omega
  have hUe := hU.trans (hX'.stageMinimiser_eq hL 𝔫
    (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp W)
  have hdev := H₂ hS h𝔱 ha haK (hBaK.trans hBc₂) hδ HY hD hU hF
  rw [h𝔱.transport_eq, hS.a₀v_eq, hS.a₁v_eq] at hUe
  rw [hS.a₀v_eq, hS.a₁v_eq] at hF
  have he : C.L * K.R₂ * K.M₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by rwa [hS.eMc_eq, hS.L_eq]
  have hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.cubeTest.eMc := by
    simpa only [MinimiserConstants.M₁_def, hS.L_eq, hS.eMc_eq] using hS.R₂_mul_M₁_le
  have hX₀ : (C.grid (𝔫.cubeTest.eMc + 1) hg).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
    𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (CubeGrid.isUnion_unionSites X)
  let W₃ := Y.localisedInter (heMc := 𝔫.cubeTest.heMc) (heMc_le := le_rfl) (hR := le_rfl)
    (hp := ℓ.ord_le) hX₀
    ((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans
      (hS.eMc_eq.ge.trans (Nat.le_succ _))) hS.cubeTest_M₁_pos hR₂
  have hΩ₁ : (D.localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X)
      𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω 1 ⊆ ℓ.Ω 1 := fun x hx ↦ by
    have h := chainCutΩ_subset_chainOldΩ 1 (hD.subset_Ω 1 (mem_inter.1 hx).1)
    rwa [chainOldΩ_of_le_oldOrder hX'.isActive.one_le_oldOrder] at h
  obtain ⟨W₄, hW₄⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  have hW₅ : (W₃.inter (W₄.ofΩOneSubset hΩ₁)).sites = ℓ.componentSupport X ∩ Y.sites :=
    (congrArg (W₃.sites ∩ ·) hW₄).trans (inter_right_comm ..)
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  refine (H₄ hS.isMinimalOrbit hKd hBc₄ hmT (hS.fits hS.eMc_eq.ge (by norm_num) _)
    (hS.fits hS.eMc_eq.ge (by norm_num) _) (hS.fits hS.eMc_eq.ge (by norm_num) _) he le_rfl
    (fun j x hx ↦ ?_) (fun j ↦ DomainSeq.localisedSeq_Ω_subset j)
    (hS.stageSupport hX' hL P.depth) Y (W₃.inter (W₄.ofΩOneSubset hΩ₁))
    (hW₅.trans_subset inter_subset_left) (hW₅.trans_subset inter_subset_right) ha hδ' ?_
    hD.isRegularData_stage hD.isRegularData hUe hF (hW₅ ▸ hdev) (hW₅ ▸ hcells) hbc).trans
      (ENNReal.ofReal_le_ofReal ?_)
  · exact h𝒳.cutSeqOn_Ω_subset_stageLocalSeq hX hL 𝔫 j
      (mem_inter.2 ⟨hD.subset_Ω j (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩)
  · refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (add_le_add
      (by linarith : K.B₃ * a ≤ T) hBδ') (by linarith)).trans_eq ?_) hCd').trans hε
    ring
  · calc A₄ * ((1 + Kd.B₆) * (C₂ * (K.B₃ * a) + δ)) ≤ A₄ * ((1 + C₂) * T) :=
          mul_le_mul_of_nonneg_left (hBδ'.trans (by linarith)) (by linarith)
      _ = _ := by ring

end Averages

end CoreLean.WilsonLoop.Label.AreSmallOld
