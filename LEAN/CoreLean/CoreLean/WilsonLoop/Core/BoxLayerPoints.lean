module

public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.BoxOutwardLayer
public import CoreLean.WilsonLoop.Core.LastStageReference

/-!
# The bonds of the box and the layers of the last sequence

The box `Λ_X` of a small and old component is divided into the shells `Q_{i+1} \ Q_i`, `h ≤ i ≤ n`, with `Q_i = P_{n+1-i}`. In the box and next to it the layers of the last sequence
are given by the shells. A bond of `𝐁₀` lies in a shell, or it enters the next box, or it belongs to the layer `n` and leaves `Λ_X` (Core, `def:box-fluctuation`, and the remark
after it, with the bonds which cross the boundary of `Λ_X`).

* `Label.IsSmallOld.mem_stageLocalSeq_Ω_iff_boxShell`: the domains in the box.
* `Label.IsSmallOld.mem_boxBonds_cases`: the three kinds of bonds of `𝐁₀`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

namespace Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- The sites `Q_i = P_{n+1-i}`. -/
noncomputable abbrev _root_.CoreLean.WilsonLoop.Label.boxQ {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (i : ℕ) : Finset (Site C.size) :=
  ℓ.boxShell P X (n + 1 - i)

include hX in
/-- The sites near the box lie in `X^{∼-1}`. -/
theorem mem_componentInterior_of_dinf_le {x y : Site C.size} (hx : x ∈ ℓ.treatedBox P.toOperationParams X) (hxy : dinf x y ≤ 7 * (C.M * C.R n * C.L ^ n)) :
    y ∈ ℓ.componentInterior X := by
  rw [componentInterior, hX.isUnion_r.shrinkSites_one_eq_deep]
  refine CubeGrid.subset_deep_of_distGE (D := (C.r n ℓ.ord_le).side) (by omega) (C.r n ℓ.ord_le).side_pos (A := {y}) (fun z hz y' hy ↦ ?_) (mem_singleton_self y)
  rw [mem_singleton.1 hy, dinf_comm]
  have h1 := hX.distGE_treatedBox_compl x hx z hz
  have h2 := dinf_triangle x y z
  have h3 : (C.r n ℓ.ord_le).side = C.M * C.R n * C.L ^ n := C.r_side _
  rw [h3]
  have h4 : 0 < C.M * C.R n * C.L ^ n := h3 ▸ (C.r n ℓ.ord_le).side_pos
  omega

/-! ### The domains near the box -/

include hX in
theorem oldOrder_add_depth : P.oldOrder n + P.depth = n := by
  have := hX.isActive.depth_lt
  unfold OperationParams.oldOrder; omega

include hX in
theorem boxQ_oldOrder : ℓ.boxQ P.toOperationParams X (P.oldOrder n) = ℓ.oldNbhd X (P.oldOrder n) 1 :=
  boxShell_of_depth_lt ℓ X (by have := hX.oldOrder_add_depth; omega)

theorem boxQ_top : ℓ.boxQ P.toOperationParams X (n + 1) = ℓ.treatedBox P.toOperationParams X := by
  rw [boxQ, Nat.sub_self, boxShell_zero]

include hX in
theorem boxQ_mono {i j : ℕ} (hij : i ≤ j) : ℓ.boxQ P.toOperationParams X i ⊆ ℓ.boxQ P.toOperationParams X j := hX.boxShell_subset_of_le (by omega)

include hX in
theorem boxQ_subset_treatedBox (i : ℕ) : ℓ.boxQ P.toOperationParams X i ⊆ ℓ.treatedBox P.toOperationParams X := by
  have := hX.boxShell_subset_of_le (Nat.zero_le (n + 1 - i))
  rwa [boxShell_zero] at this

include hX in
/-- The sites of `X` outside the box lie in all the reduced domains. -/
theorem mem_reducedΩ_of_notMem_treatedBox {y : Site C.size} (hy : y ∈ (C.pi n ℓ.ord_le).unionSites X) (hyΛ : y ∉ ℓ.treatedBox P.toOperationParams X) {i : ℕ} (hi : i ≤ n) :
    y ∈ ℓ.reducedΩ P.toOperationParams X i := by
  by_contra h
  exact hyΛ (hX.mem_treatedBox_of_notMem_reducedΩ hi hy h)

include hX in
/-- The sites of the box outside `Q_i` lie in the reduced domain `i`. -/
theorem mem_reducedΩ_of_notMem_boxQ {y : Site C.size} (hy : y ∈ ℓ.treatedBox P.toOperationParams X) {i : ℕ} (hh : P.oldOrder n ≤ i) (hi : i ≤ n) (hyQ : y ∉ ℓ.boxQ P.toOperationParams X i) :
    y ∈ ℓ.reducedΩ P.toOperationParams X i := by
  have hx' := hX.treatedBox_subset_unionSites hy
  rcases hh.eq_or_lt with he | hlt
  · subst he
    rw [reducedΩ_of_le_oldOrder le_rfl]
    rw [hX.boxQ_oldOrder] at hyQ
    by_contra hnot
    exact hyQ (oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.mpr ⟨hx', hnot⟩)))
  · rw [boxQ, boxShell_succ_sub_eq_reducedRegion hlt hi] at hyQ
    exact (mem_reducedΩ_iff_of_mem_unionSites hlt hx').mpr hyQ

include hX in
/-- The sites of `Q_i`, `h < i`, lie outside the reduced domain `i`, and conversely in the box. -/
theorem mem_boxQ_iff_notMem_reducedΩ {y : Site C.size} (hy : y ∈ ℓ.treatedBox P.toOperationParams X) {i : ℕ} (hh : P.oldOrder n < i) (hi : i ≤ n + 1) :
    y ∈ ℓ.boxQ P.toOperationParams X i ↔ y ∉ ℓ.reducedΩ P.toOperationParams X i := by
  rcases hi.eq_or_lt with rfl | hlt
  · rw [boxQ_top, reducedΩ_of_gt (Nat.lt_succ_self n)]
    simp [hy]
  · rw [boxQ, boxShell_succ_sub_eq_reducedRegion hh (Nat.lt_succ_iff.1 hlt), mem_reducedΩ_iff_of_mem_unionSites hh (hX.treatedBox_subset_unionSites hy), not_not]

/-! ### The bonds of the shells are bonds of the layers -/

variable {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- The two ends of a bond of `T^{(i)}`, `i ≤ n`, are at the distance of at most a cube of `𝗋_n`. -/
theorem dinf_centre_add_unit_le_r (hn : n ≤ C.k) (hin : i ≤ n) (y : Site (C.cellNum i)) (μ : Fin 4) :
    dinf ((C.cells i hi).centre y) ((C.cells i hi).centre (y + unit _ μ)) ≤ C.M * C.R n * C.L ^ n := by
  refine ((C.cells i hi).dinf_centre_add_unit_le y μ).trans ?_
  have h1 : 0 < (C.r n hn).side := (C.r n hn).side_pos
  rw [C.r_side] at h1
  exact (Nat.pow_le_pow_right C.L_pos hin).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h1))

/-- A bond of `T^{(i)}` near the box with an end in the domain `i` and none in the domain `i + 1`. -/
theorem mem_layerBonds_of_ends (hin : i ≤ n) (h₁ : (C.cells i hi).centre b.2 ∈ ℓ.componentInterior X) (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentInterior X)
    (hΩ : (C.cells i hi).centre b.2 ∈ ℓ.reducedΩ P.toOperationParams X i ∨ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.reducedΩ P.toOperationParams X i)
    (hΩ₁ : (C.cells i hi).centre b.2 ∉ ℓ.reducedΩ P.toOperationParams X (i + 1)) (hΩ₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.reducedΩ P.toOperationParams X (i + 1)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds, hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL 𝔫 hin h₁, hX.mem_stageLocalSeq_depth_Ω_iff_mem_reducedΩ hL 𝔫 hin h₂]
  exact ⟨hΩ, fun h => hΩ₁ (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ h), fun h => hΩ₂ (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ h)⟩

/-- A bond of the layer `i` of the last sequence with an end in the box and none in `W_h^{∼1}` belongs to `𝐁₀`. -/
theorem mem_boxBonds_of_layerBonds (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
    (h : (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X ∨ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X)
    (h₁ : (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) (h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) :
    b ∈ hX.boxBonds hL i hi := by
  rw [hX.boxQ_oldOrder] at h₁ h₂
  exact (hX.mem_boxBonds hL).2 ⟨hX.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 hb (Scales.mem_bondsMeeting.2 h),
    Scales.mem_bondsMeeting.2 (h.imp (fun h => mem_sdiff.2 ⟨h, h₁⟩) fun h => mem_sdiff.2 ⟨h, h₂⟩), fun h => (Scales.mem_bondsMeeting.1 h).elim h₁ h₂⟩

include hX in
/-- **The three kinds of bonds of `𝐁₀`** (Core, `def:box-fluctuation`(i)): a bond of the scale `i` lies in the shell `Q_{i+1} \ Q_i`, or it joins this shell to `Q_i` and `h < i`, or
`i = n` and it leaves the box. -/
theorem mem_boxBonds_cases (hb : b ∈ hX.boxBonds hL i hi) : P.oldOrder n ≤ i ∧ i ≤ n ∧
    (b ∈ bondsIn (C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1)) \ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i)) ∨
    (P.oldOrder n < i ∧ ((b.2 ∈ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1)) \ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i) ∧
        b.2 + unit _ b.1 ∈ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i)) ∨
      (b.2 ∈ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i) ∧
        b.2 + unit _ b.1 ∈ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1)) \ C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X i)))) ∨
    (i = n ∧ (((C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.treatedBox P.toOperationParams X) ∨
      ((C.cells i hi).centre b.2 ∉ ℓ.treatedBox P.toOperationParams X ∧ (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X)))) := by
  obtain ⟨hl, hm, hW⟩ := (hX.mem_boxBonds hL).1 hb
  have hN := hX.isActive.depth_lt.le
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN, stageΩ_depth hN] at hl
  obtain ⟨hΩ, hΩ₁, hΩ₂⟩ := hl
  rw [Scales.mem_bondsMeeting] at hm hW
  rw [← hX.boxQ_oldOrder, not_or] at hW
  have hhn := hX.oldOrder_add_depth
  have hin : i ≤ n := by
    by_contra h
    rw [reducedΩ_of_gt (by omega : n < i)] at hΩ
    simp at hΩ
  -- an end in the box and outside `W_h^{∼1}`
  have hsub : ∀ y ∈ ℓ.treatedBox P.toOperationParams X, y ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) → y ∉ ℓ.reducedΩ P.toOperationParams X (i + 1) → P.oldOrder n ≤ i := fun y h1 h2 h3 => by
    by_contra h
    refine h3 ?_
    have h4 := hX.mem_reducedΩ_of_notMem_boxQ h1 le_rfl (by omega) h2
    rw [reducedΩ_of_le_oldOrder le_rfl] at h4
    rw [reducedΩ_of_le_oldOrder (by omega : i + 1 ≤ P.oldOrder n)]
    exact ℓ.toDomainSeq.Ω_anti (by omega) h4
  have hhi : P.oldOrder n ≤ i := by
    rcases hm with h | h
    · exact hsub _ (mem_sdiff.1 h).1 hW.1 hΩ₁
    · exact hsub _ (mem_sdiff.1 h).1 hW.2 hΩ₂
  refine ⟨hhi, hin, ?_⟩
  -- an end outside the box
  have hX₁ : ∀ x ∈ ℓ.treatedBox P.toOperationParams X, ∀ y, dinf x y ≤ C.M * C.R n * C.L ^ n → y ∉ ℓ.treatedBox P.toOperationParams X → y ∉ ℓ.reducedΩ P.toOperationParams X (i + 1) → i = n :=
    fun x hx y hxy h1 h2 => by
      by_contra h
      exact h2 (hX.mem_reducedΩ_of_notMem_treatedBox (componentInterior_subset _ (hX.mem_componentInterior_of_dinf_le hx (by omega))) h1 (by omega))
  have hd := dinf_centre_add_unit_le_r (hi := hi) ℓ.ord_le hin b.2 b.1
  by_cases h₁ : (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X
  swap
  · have h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X := hm.elim (fun h => absurd (mem_sdiff.1 h).1 h₁) fun h => (mem_sdiff.1 h).1
    exact Or.inr (Or.inr ⟨hX₁ _ h₂ _ (by rwa [dinf_comm]) h₁ hΩ₁, Or.inr ⟨h₁, h₂⟩⟩)
  by_cases h₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X
  swap
  · exact Or.inr (Or.inr ⟨hX₁ _ h₁ _ hd h₂ hΩ₂, Or.inl ⟨h₁, h₂⟩⟩)
  have q₁ := (hX.mem_boxQ_iff_notMem_reducedΩ h₁ (Nat.lt_succ_of_le hhi) (Nat.succ_le_succ hin)).2 hΩ₁
  have q₂ := (hX.mem_boxQ_iff_notMem_reducedΩ h₂ (Nat.lt_succ_of_le hhi) (Nat.succ_le_succ hin)).2 hΩ₂
  simp only [mem_sdiff, mem_bondsIn, Scales.mem_pointsAt]
  by_cases p₁ : (C.cells i hi).centre b.2 ∈ ℓ.boxQ P.toOperationParams X i
  · have hlt : P.oldOrder n < i := lt_of_le_of_ne hhi fun h => hW.1 (by rw [h]; exact p₁)
    have o₁ := (hX.mem_boxQ_iff_notMem_reducedΩ h₁ hlt (by omega)).1 p₁
    have p₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X i := fun h => (hX.mem_boxQ_iff_notMem_reducedΩ h₂ hlt (by omega)).1 h (hΩ.resolve_left o₁)
    exact Or.inr (Or.inl ⟨hlt, Or.inr ⟨p₁, q₂, p₂⟩⟩)
  by_cases p₂ : (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxQ P.toOperationParams X i
  · have hlt : P.oldOrder n < i := lt_of_le_of_ne hhi fun h => hW.2 (by rw [h]; exact p₂)
    exact Or.inr (Or.inl ⟨hlt, Or.inl ⟨⟨q₁, p₁⟩, p₂⟩⟩)
  · exact Or.inl ⟨⟨q₁, p₁⟩, q₂, p₂⟩

end Label.IsSmallOld

end CoreLean.WilsonLoop
