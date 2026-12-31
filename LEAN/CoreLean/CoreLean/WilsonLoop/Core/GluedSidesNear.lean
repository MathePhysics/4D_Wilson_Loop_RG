module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.BodySecondConfig
public import CoreLean.WilsonLoop.Core.InnerRegular
public import CoreLean.WilsonLoop.Core.LastStageNear
public import CoreLean.WilsonLoop.Core.WilsonBodyOuter

/-!
# The inner and the outer problem near the last stage of a component

Core, `lem:chain-sequences`, `eq:chain-inner-data`, `eq:outer-problem`, `prop:chain-regular`. The
gauge field of the third pair is made of two minimal configurations, one on each side of the
surface `∂𝒲₂` between the changed part of the chain and its complement. In a component `X` of small
old region both have the domains and nearly the data of the last stage of `X`, in the sense of
`Label.AreSmallOld.IsLastStageNear`.

## Main results

* `Label.AreSmallOld.bondCells_subset_or_mem_chainCollar`: a bond of the label in `X` has its blocks
  on one side of `∂𝒲₂`, or lies in the collar of the surface.
* `Label.AreSmallOld.mem_chainNbhd_two_iff_of_dinf_le`: the domains `Ω^c_j`, `j ≥ 1`, lie farther
  than `a_j` from `∂𝒲₂`.
* `Label.AreSmallOld.isLastStageNear_chainInnerSeq`, `Label.AreSmallOld.isLastStageNear_outerSeqOn`:
  the two problems are near the last stage.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hL : 28 ≤ C.L)

include h𝒳 hL in
/-- A point within `2 a_j` of the domain `Ω''_j`, `j > h`, does not lie in `𝒲₂`. -/
theorem notMem_chainNbhd_two_of_dinf_le {j : ℕ} (hj : P.oldOrder n < j) {x y : Site C.size}
    (hx : x ∈ ℓ.chainOldΩ P 𝒳 j) (hxy : Blocks.dinf y x ≤ 2 * C.L ^ j) : y ∉ ℓ.chainNbhd P 𝒳 2 :=
  fun hy ↦ by
    have h₁ := h𝒳.distGE_chainNbhd_chainOldΩ_of_lt hL hj y hy x hx
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h₁
    have hM : C.L * C.L ≤ C.M := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    have h₂ : 0 < C.L * C.L ^ i := by positivity
    have h₃ : 28 * (C.L * C.L ^ i) ≤ C.M * C.L ^ i := by
      calc 28 * (C.L * C.L ^ i) ≤ C.L * (C.L * C.L ^ i) := Nat.mul_le_mul_right _ hL
        _ = C.L * C.L * C.L ^ i := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hM
    rw [pow_succ'] at hxy
    omega

include h𝒳 hL in
/-- **A point of the cut domain `Ω^c_j` lies farther than `a_j` from the surface `∂𝒲₂`** (Core,
`lem:chain-sequences`(iii)), for `j ≥ 1`. -/
theorem mem_chainNbhd_two_iff_of_dinf_le {eMc M₁ : ℕ} (hM₁ : 0 < M₁) (heMc₁ : 1 ≤ eMc)
    (heMc : eMc + 2 ≤ C.eM) {j : ℕ} (hj : 1 ≤ j) {x y : Site C.size}
    (hx : x ∈ ℓ.chainCutΩ P 𝒳 eMc M₁ j) (hxy : Blocks.dinf y x ≤ C.L ^ j) :
    x ∈ ℓ.chainNbhd P 𝒳 2 ↔ y ∈ ℓ.chainNbhd P 𝒳 2 := by
  have hyx : Blocks.dinf x y ≤ C.L ^ j := by rwa [Blocks.dinf_comm]
  rcases lt_or_ge (P.oldOrder n) j with hjh | hjh
  · have hxΩ := chainCutΩ_subset_chainOldΩ j hx
    exact iff_of_false (h𝒳.notMem_chainNbhd_two_of_dinf_le hL hjh hxΩ (by simp))
      (h𝒳.notMem_chainNbhd_two_of_dinf_le hL hjh hxΩ (by omega))
  obtain rfl | ⟨i, rfl⟩ : j = 1 ∨ ∃ i, j = i + 2 := by
    rcases hj.eq_or_lt with h | h
    exacts [.inl h.symm, .inr ⟨j - 2, by omega⟩]
  · by_contra hne
    exact h𝒳.notMem_chainCutΩ_one_of_dinf_le hM₁ (by omega) (by tauto)
      (hyx.trans (Nat.pow_le_pow_right C.L_pos (by omega))) hx
  -- the points of a minimal domain are deep in the set
  have key {A : Finset (Site C.size)} (hxA : x ∈ minimalDomain C.toScales eMc M₁ A (i + 2)) :
      x ∈ A ∧ y ∈ A := by
    refine ⟨minimalDomain_subset (by omega) hxA, by_contra fun hy ↦ ?_⟩
    have h := distGE_minimalDomain_succ (S := C.toScales) (eMc := eMc) (M₁ := M₁) (X := A) (i + 1) y
      (mem_compl.2 fun h ↦ hy (minimalDomain_subset (by omega) h)) x hxA
    have h₁ : C.L ^ (i + 2) ≤ C.L ^ eMc * C.L ^ (i + 1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right C.L_pos (by omega)
    rw [mul_assoc] at h
    omega
  rw [chainCutΩ_of_le hjh, mem_inter, mem_union] at hx
  rcases hx.2 with h | h
  · obtain ⟨h₁, h₂⟩ := key h
    exact iff_of_false (mem_compl.1 h₁) (mem_compl.1 h₂)
  · exact iff_of_true (key h).1 (key h).2

include h𝒳 hL in
/-- **The position of a bond of the label in a component with respect to `∂𝒲₂`** (Core,
`lem:chain-sequences`): its blocks lie in `𝒲₂`, or outside `𝒲₂`, or it is a bond of the collar in
`X`, of a scale at most `h`, with no end in the next domain `Ω''_{i+1}`. A bond of a scale above
`h` is far from `𝒲₂`, and a bond which crosses the surface meets the strip around it. -/
theorem bondCells_subset_or_mem_chainCollar (hX : X ∈ 𝒳) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    C.bondCells hi b ⊆ ℓ.chainNbhd P 𝒳 2 ∨ C.bondCells hi b ⊆ ℓ.chainOuterRegion P 𝒳 ∨
      (i ≤ P.oldOrder n ∧
        b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) ∧
          b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1))) := by
  obtain ⟨hbΩ, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hbd := (C.cells i hi).dinf_centre_add_unit_le b.2 b.1
  rcases lt_or_ge (P.oldOrder n) i with hih | hih
  · -- the domains above `h` lie far from `𝒲₂`
    refine .inr (.inl fun z hz ↦ mem_compl.2 ?_)
    obtain ⟨x, hx, hxΩ⟩ : ∃ x, (x = (C.cells i hi).centre b.2 ∨
        x = (C.cells i hi).centre (b.2 + unit _ b.1)) ∧ x ∈ ℓ.chainOldΩ P 𝒳 i :=
      hbΩ.elim (fun h ↦ ⟨_, .inl rfl, h𝒳.Ω_subset_chainOldΩ i h⟩)
        fun h ↦ ⟨_, .inr rfl, h𝒳.Ω_subset_chainOldΩ i h⟩
    obtain ⟨y, hy, hzy⟩ : ∃ y, (y = (C.cells i hi).centre b.2 ∨
        y = (C.cells i hi).centre (b.2 + unit _ b.1)) ∧ Blocks.dinf z y ≤ C.L ^ i := by
      have h₀ (c) (hc : (C.cells i hi).cubeOf z = c) :
          Blocks.dinf z ((C.cells i hi).centre c) ≤ C.L ^ i := by
        have := mem_siteBox.1 (CubeGrid.sites_subset_siteBox c (CubeGrid.mem_sites.2 hc))
        have hs : (C.cells i hi).side = C.L ^ i := rfl
        omega
      exact (Scales.mem_bondCells.1 hz).elim (fun h ↦ ⟨_, .inl rfl, h₀ _ h⟩)
        fun h ↦ ⟨_, .inr rfl, h₀ _ h⟩
    refine h𝒳.notMem_chainNbhd_two_of_dinf_le hL hih hxΩ ?_
    have h₁ : Blocks.dinf y x ≤ C.L ^ i := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · simp
      · rw [Blocks.dinf_comm]; exact hbd
      · exact hbd
      · simp
    have := Blocks.dinf_triangle z y x
    omega
  · have hU : (C.cells i hi).IsUnion (ℓ.chainNbhd P 𝒳 2) :=
      h𝒳.isUnion_chainNbhd_of_le (e := i) (by omega) _ 2
    -- a bond which crosses the surface meets the strip
    have hs (h : ¬((C.cells i hi).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2 ↔
        (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.chainNbhd P 𝒳 2)) :
        b ∈ C.bondsMeeting i hi
          (ℓ.chainStrip P 𝒳 (C.minimalDepthBound eMc (P.oldOrder n))) := by
      have hd : C.L ^ i ≤ C.minimalDepthBound eMc (P.oldOrder n) := by
        have hh := (h𝒳 X hX).isActive.one_le_oldOrder
        rw [Scales.minimalDepthBound]
        calc C.L ^ i ≤ C.L ^ (P.oldOrder n - 1 + 1) := Nat.pow_le_pow_right C.L_pos (by omega)
          _ = C.L * 1 * C.L ^ (P.oldOrder n - 1) := by rw [pow_succ]; ring
          _ ≤ _ := Nat.mul_le_mul_right _
            (Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ C.L_pos))
      refine Scales.mem_bondsMeeting.2 (.inl (mem_chainStrip.2 ?_))
      have hbd' := hbd.trans hd
      by_cases h₁ : (C.cells i hi).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2
      · exact ⟨⟨_, h₁, by simp⟩, _, fun h₂ ↦ h (iff_of_true h₁ h₂), hbd'⟩
      · exact ⟨⟨_, by_contra fun h₂ ↦ h (iff_of_false h₁ h₂), hbd'⟩, _, h₁, by simp⟩
    by_cases h₁ : (C.cells i hi).centre b.2 ∈ ℓ.chainNbhd P 𝒳 2 <;>
      by_cases h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.chainNbhd P 𝒳 2
    · exact .inl (C.bondCells_subset hi hU h₁ h₂)
    · exact .inr (.inr (h𝒳.le_oldOrder_and_mem_chainCollar_of_mem_chainStrip hL heMc hb hbX
        (hs (by tauto))))
    · exact .inr (.inr (h𝒳.le_oldOrder_and_mem_chainCollar_of_mem_chainStrip hL heMc hb hbX
        (hs (by tauto))))
    · exact .inr (.inl (C.bondCells_subset hi hU.compl (mem_compl.2 h₁) (mem_compl.2 h₂)))

/-- **The component lies in the minimal domains of the domain of its body** (Core,
`eq:body-domain`): `X` lies in the minimal domain of every order `m ≤ n` of `𝖻_X^{∼k}`. -/
theorem _root_.CoreLean.WilsonLoop.Label.unionSites_subset_minimalDomain_bodyDomain
    (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {k m : ℕ} (hm : m ≤ n) :
    (C.pi n ℓ.ord_le).unionSites X ⊆ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X k) m :=
  fun x hx ↦ CubeSystem.mem_minimalDomain_of_enlargeSites_subset (by omega) 𝔟.M₁_le
    𝔟.eMc_add_two_le enlargeSites_componentNbhd_one_subset_bodyDomain
      (ℓ.unionSites_subset_componentNbhd X hx) (by simp) hm

include h𝒳 hX in
/-- The part of `X` outside `𝒲₂` lies in the support `𝖻_X^{∼k} ∩ 𝒴 ∩ W⁺` of the outer problem,
`k ≤ 3`. -/
theorem unionSites_sdiff_chainNbhd_subset {k : ℕ} (hk : k ≤ 3) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.chainNbhd P 𝒳 2 ⊆
      ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := fun x hx ↦ by
  obtain ⟨hxX, hx₂⟩ := mem_sdiff.1 hx
  have hxB : x ∈ ℓ.bodyDomain X k := unionSites_subset_bodyDomain hxX
  exact mem_inter.2 ⟨hxB, mem_inter.2 ⟨mem_compl.2 hx₂,
    ℓ.linkSupport_subset_supportPlus (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hxB, hx₂⟩))⟩⟩

include h𝒳 hX in
/-- The part of `𝒲₂` in `X` lies in the box `Λ_X`. -/
theorem chainNbhd_two_inter_unionSites_subset_treatedBox :
    ℓ.chainNbhd P 𝒳 2 ∩ (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.treatedBox P X := fun x hx ↦ by
  obtain ⟨hx₂, hxX⟩ := mem_inter.1 hx
  exact h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2
    ⟨h𝒳.chainReducedRegion_subset_treatedBoxRegion
      (h𝒳.chainNbhd_three_subset_chainReducedRegion (chainNbhd_mono (by norm_num) hx₂)), hxX⟩

section Data

variable [CompactSpace G.carrier] (𝔫 : StageNumbers C G) {D : DomainSeq C.toScales 𝔫.cubeTest.eMc
  𝔫.cubeTest.heMc 27} {Y : Finset (Site C.size)} {W W₀ V F : Data G C.toScales} {a δ : ℝ}

include h𝒳 in
/-- **The inner problem near the last stage** (Core, `eq:chain-inner-data`,
`prop:chain-regular`): the data `F` near `𝒲₁` and `1` elsewhere, on the inner sequence and on
`𝒲₂ ∩ W⁺`,
are near the data `W` of the last stage of the component, if `F` is `W` on the bonds with an end in
`W_h^{∼1}` and `W` is within `δ` of the data of `U_{1,2}` on the bonds of the box. -/
theorem isLastStageNear_chainInnerSeq
    (hstage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a)
    (hreg : IsRegularData 𝔫.cubeTest.hr (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁
      𝔫.toBoundaryParams.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) (ℓ.chainInnerData P 𝒳 F) a)
    (hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation (W i) (ℓ.chainCutData P 𝒳 W W₀ i) b ≤ ENNReal.ofReal δ)
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1), W i b.1 b.2 = F i b.1 b.2) :
    h𝒳.IsLastStageNear hX hL 𝔫 (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM)
      (ℓ.chainInnerSites P 𝒳) W (ℓ.chainInnerData P 𝒳 F) a δ := by
  have hlt := (h𝒳 X hX).oldOrder_lt
  have h0 : ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ 0 = univ :=
    (h𝒳.chainCutSeq hL _ 𝔫.M₁_le 𝔫.eMc_add_two_le).Ω_zero
  have hΩ (i : ℕ) (x : Site C.size) (hx : x ∈ ℓ.chainNbhd P 𝒳 2) :
      x ∈ (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁ 𝔫.toBoundaryParams.eMc_le_eM).Ω i ↔
        x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [DomainSeq.Ω_zero, h0]
    · rw [h𝒳.chainInnerSeq_Ω hL _ hi, mem_inter, and_iff_left hx]
      rfl
  refine h𝒳.isLastStageNear_of_eq_chainCutData hX hL 𝔫 (W₀ := W₀) (fun i x hx ↦ ?_)
    (fun i x _ hxY hx ↦ (hΩ i x (mem_inter.1 hxY).1).2 hx) ?_ hstage hreg hbox
      fun i hi b hb hbX ↦ ?_
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [h0]; exact mem_univ x
    · rw [h𝒳.chainInnerSeq_Ω hL _ hi] at hx
      exact (mem_inter.1 hx).1
  · -- `𝒲₂ ∩ X` lies in `Λ_X`
    suffices h : ℓ.chainInnerSites P 𝒳 ∩ ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) = ∅ by
      rw [h]
      exact fun x hx ↦ absurd hx (notMem_empty x)
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨hx₂, hx⟩ := mem_inter.1 hx
    replace hx₂ := (mem_inter.1 hx₂).1
    obtain ⟨hxX, hxΛ⟩ := mem_sdiff.1 hx
    exact hxΛ (h𝒳.chainNbhd_two_inter_unionSites_subset_treatedBox hX (mem_inter.2 ⟨hx₂, hxX⟩))
  · have hih : i ≤ P.oldOrder n :=
      DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)) hb
    have hbX₀ := Scales.bondsWithin_mono inter_subset_left hbX
    have hbW₀ := Scales.bondsWithin_mono (inter_subset_right.trans inter_subset_left) hbX
    by_cases hW : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1)
    · rw [chainInnerData_of_mem hi hW, chainCutData_of_notMem_of_notMem hi
        (fun h ↦ by have := (mem_chainBoxBonds.1 h).1; omega)
          (fun h ↦ (mem_chainCutTrivialBonds.1 h).2.2 hW)]
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX₀
      refine (hF i hi hih b (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hW).imp ?_ ?_)
        )).symm
      · exact (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) h₁).1
      · exact (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) h₂).1
    · rw [chainInnerData_of_notMem hi hW]
      exact (chainCutData_eq_one_of_mem_bondsWithin hi (hih.trans_lt hlt)
        ((chainNbhd_mono (by norm_num)).trans h𝒳.chainNbhd_three_subset_chainReducedRegion)
          hbW₀ hW).symm

include h𝒳 in
/-- **The outer problem near the last stage** (Core, `eq:outer-problem`, `lem:outer-problem`):
data `V` on the outer sequence localised to `𝖻_X^{∼k}`, `k ≤ 3`, are near the data `W` of the last
stage of the component, if `V` are the data of `U_{1,2}` on the bonds of the layers in `X ∩ 𝒴` and
`W` is within `δ` of these on the bonds of the box. -/
theorem isLastStageNear_outerSeqOn {k : ℕ} (hk : k ≤ 3)
    (hstage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a)
    (hreg : IsRegularData 𝔫.cubeTest.hr
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
        (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) V a)
    (hbox : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      bondDeviation (W i) (ℓ.chainCutData P 𝒳 W W₀ i) b ≤ ENNReal.ofReal δ)
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi,
      b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P 𝒳) →
        V i b.1 b.2 = ℓ.chainCutData P 𝒳 W W₀ i b.1 b.2) :
    h𝒳.IsLastStageNear hX hL 𝔫 (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)) W V a δ := by
  have hYX : (C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X ⊆
      ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) := fun x hx ↦ by
    obtain ⟨hxX, hxΛ⟩ := mem_sdiff.1 hx
    exact h𝒳.unionSites_sdiff_chainNbhd_subset hX hk (mem_sdiff.2 ⟨hxX, fun h ↦ hxΛ
      (h𝒳.chainNbhd_two_inter_unionSites_subset_treatedBox hX (mem_inter.2 ⟨h, hxX⟩))⟩)
  refine h𝒳.isLastStageNear_of_eq_chainCutData hX hL 𝔫 (W₀ := W₀) (fun i x hx ↦ ?_)
    (fun i x hxX hxY hx ↦ ?_) ?_ hstage hreg hbox fun i hi b hb hbX ↦ ?_
  · have := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le i
      (DomainSeq.localisedSeq_Ω_subset i hx)
    rwa [chainCutSeq_Ω] at this
  · refine mem_inter.2 ⟨(h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le
      (mem_inter.1 (mem_inter.1 hxY).2).1 i).2 (by rwa [chainCutSeq_Ω]), ?_⟩
    rcases le_or_gt i n with hin | hin
    · exact (minimalΩ_of_le hin).ge
        (unionSites_subset_minimalDomain_bodyDomain hL 𝔫.toBoundaryParams hin hxX)
    · have := chainCutΩ_subset_chainOldΩ i hx
      rw [chainOldΩ_of_gt hin] at this
      exact absurd this (notMem_empty x)
  · rw [inter_eq_right.2 hYX]
    exact ((CubeGrid.isUnion_unionSites X).sdiff (h𝒳 X hX).isUnion_treatedBox).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)
  · refine hV i hi b (DomainSeq.mem_layerBonds_of_localisedSeq
      (chainOuterSeq_Ω_succ 𝔫.M₁_le 𝔫.eMc_add_two_le) hb (Scales.bondsWithin_mono
        (inter_subset_left.trans (unionSites_subset_minimalDomain_bodyDomain hL 𝔫.toBoundaryParams
          le_rfl)) hbX)) (Scales.bondsWithin_mono (inter_subset_inter subset_rfl
            (inter_subset_right.trans inter_subset_left)) hbX)

end Data

end CoreLean.WilsonLoop.Label.AreSmallOld
