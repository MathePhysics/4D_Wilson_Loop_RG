module

public import CoreLean.WilsonLoop.Core.OuterNearSource
public import CoreLean.WilsonLoop.Core.OuterOperationMargins

/-!
# The reading set near the old region

Core, `def:term-pieces`, `prop:third-pair`, `prop:membership-chain`.

* `Label.AreSmallOld.sc_of_mem_siteNbhd`: within `10M_c a_h` of `𝒲₂` the layers of the label are at most `h`, and outside `𝒲₂` they are equal to `h`.
* `IsPieceGeometry.readingMargin`, `.mem_readingNbhd_of_near`, `.mem_linkSupport_of_near_reading`: the margins of the neighbourhood of the reading set.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

/-- **Neighbouring layers of a label**: if `x` lies within `L^i + 5` of `y`, where `i` is the layer of `x`, then the layer of `y` is at least `i - 1` (Core, `def:label`(ii)). -/
theorem Label.sc_le_succ_of_dinf_le {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (hL : 28 ≤ C.L) (he : 1 ≤ C.eM) {x y : Site C.size} (h : dinf x y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 5) :
    ℓ.toDomainSeq.toDomSeq.sc x ≤ ℓ.toDomainSeq.toDomSeq.sc y + 1 := by
  rcases Nat.eq_zero_or_pos (ℓ.toDomainSeq.toDomSeq.sc x) with h₀ | h₀
  · rw [h₀]
    exact Nat.zero_le _
  · obtain ⟨j, hj⟩ : ∃ j, ℓ.toDomainSeq.toDomSeq.sc x = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h₀).symm⟩
    refine ℓ.toDomainSeq.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred (x := y) (y := x) ?_
    rw [DomainSeq.toDomSeq_RM, hj, Nat.add_sub_cancel]
    have h₁ : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he) _
    have h₂ : 1 ≤ C.L ^ j := Nat.one_le_pow _ _ C.L_pos
    have h₃ : dinf y x ≤ 27 * C.L ^ C.eM * C.L ^ j := by
      rw [dinf_comm]
      rw [hj, pow_succ'] at h
      have h₄ : C.L * C.L ^ j ≤ C.L ^ C.eM * C.L ^ j := Nat.mul_le_mul_right _ h₁
      have h₅ : 28 * 1 ≤ C.L ^ C.eM * C.L ^ j := Nat.mul_le_mul (hL.trans h₁) h₂
      rw [mul_assoc]
      omega
    exact_mod_cast h₃

/-- **The layers of the label near `𝒲₂`** (Core, `def:treated-components`(iii), `lem:chain-sequences`): the sites within `10M_c a_h` of `𝒲₂` lie in the components and in layers `i ≤ h`, and those outside `𝒲₂` lie in the layer `h`. -/
theorem Label.AreSmallOld.sc_of_mem_siteNbhd {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM)
    {x : Site C.size} (hx : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (10 * C.L ^ eMc * C.L ^ P.oldOrder n)) :
    x ∈ ℓ.treatedRegion 𝒳 ∧ ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n ∧ (x ∉ ℓ.chainNbhd P 𝒳 2 → ℓ.toDomainSeq.toDomSeq.sc x = P.oldOrder n) := by
  obtain ⟨h₁, h₂⟩ := h𝒳.sc_chainOldSeq_le_of_mem_siteNbhd hL heMc hx
  have h₃ : x ∈ ℓ.Ω (ℓ.toDomainSeq.toDomSeq.sc x) := (DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).1 (ℓ.toDomainSeq.toDomSeq.mem_sc x)
  have h₄ : ℓ.toDomainSeq.toDomSeq.sc x ≤ (h𝒳.chainOldSeq hL).toDomSeq.sc x :=
    ((h𝒳.chainOldSeq hL).toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainOldSeq hL)).2 (Ω_subset_chainOldΩ h𝒳 (ℓ.toDomainSeq.toDomSeq.sc x) h₃))
  refine ⟨h₁, h₄.trans h₂, fun hW ↦ le_antisymm (h₄.trans h₂) ((ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).2 ?_))⟩
  exact treatedRegion_inter_chainOuterRegion_subset_Ω_oldOrder h𝒳 (mem_inter.2 ⟨h₁, mem_compl.2 hW⟩)

/-- **The sites whose ball meets the band**: if `y` lies within `6M_c a_h` of `𝒲₂` and within `L^i + 5` of `x`, where `i` is the layer of `x`, then `x` lies within `10M_c a_h` of `𝒲₂` (Core, `prop:third-pair`(iii)). -/
theorem Label.AreSmallOld.mem_siteNbhd_of_dinf_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {eMc : ℕ} (he : 1 ≤ eMc) (heMc : eMc + 2 ≤ C.eM)
    {x y : Site C.size} (hy : y ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (6 * C.L ^ eMc * C.L ^ P.oldOrder n)) (hd : dinf x y ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 5) :
    x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (10 * C.L ^ eMc * C.L ^ P.oldOrder n) := by
  have hy' : y ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (10 * C.L ^ eMc * C.L ^ P.oldOrder n) := siteNbhd_mono Subset.rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hy
  have h₁ : ℓ.toDomainSeq.toDomSeq.sc x ≤ P.oldOrder n + 1 := (ℓ.sc_le_succ_of_dinf_le hL (by omega) hd).trans (Nat.add_le_add_right (h𝒳.sc_of_mem_siteNbhd hL heMc hy').2.1 1)
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy
  refine mem_siteNbhd.2 ⟨w, hw, (dinf_triangle x y w).trans ?_⟩
  have h₂ : C.L ^ ℓ.toDomainSeq.toDomSeq.sc x ≤ C.L ^ eMc * C.L ^ P.oldOrder n := by
    refine (Nat.pow_le_pow_right C.L_pos h₁).trans ?_
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  have h₃ : 28 * 1 ≤ C.L ^ eMc * C.L ^ P.oldOrder n := Nat.mul_le_mul (hL.trans (Nat.le_self_pow (by omega) _)) (Nat.one_le_pow _ _ C.L_pos)
  rw [mul_assoc] at hyw ⊢
  omega

namespace Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳}

/-- A site next to the neighbourhood of the reading set lies in the support of the links (Core, `def:chain-sequences`). -/
theorem mem_linkSupport_of_mem_readingNbhd {x y : Site C.size} (hx : x ∈ A.readingNbhd) (hd : dinf y x ≤ 1) (hn : 1 ≤ n) : y ∈ ℓ.linkSupport := by
  have hL : 28 ≤ C.L := A.hL
  have he : 2 ≤ C.eM := (Nat.le_add_left 2 _).trans A.𝔫.toBoundaryParams.eMc_add_two_le
  obtain ⟨⟨i, hi, z, -, hz, hzi, hxz⟩, -⟩ := mem_readingNbhd.1 hx
  have hyz : dinf z y ≤ C.L ^ i + 5 := by
    rw [dinf_comm]
    exact (dinf_triangle y x z).trans (by omega)
  have hs : i ≤ ℓ.toDomainSeq.toDomSeq.sc z := (ℓ.toDomainSeq.toDomSeq.mem_iff z i).1 ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).2 hzi)
  have hs₁ : ℓ.toDomainSeq.toDomSeq.sc z ≤ ℓ.toDomainSeq.toDomSeq.sc y + 1 := ℓ.sc_le_succ_of_dinf_le hL (by omega) (hyz.trans (Nat.add_le_add_right (Nat.pow_le_pow_right C.L_pos hs) 5))
  by_cases hy : 1 ≤ ℓ.toDomainSeq.toDomSeq.sc y
  · exact ℓ.support_subset_linkSupport (ℓ.Ω_one_subset_support hn ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).1 ((ℓ.toDomainSeq.toDomSeq.mem_iff y 1).2 hy)))
  · have hi₁ : i ≤ 1 := by omega
    refine (C.grid C.eM (C.eM_le_mT.trans (Nat.le_add_right _ _))).siteNbhd_subset_enlargeSites 1 ℓ.support (mem_siteNbhd.2 ⟨z, hz, ?_⟩)
    rw [mul_one, Scales.grid_side, dinf_comm]
    have h₁ : C.L ^ i ≤ C.L := (Nat.pow_le_pow_right C.L_pos hi₁).trans_eq (pow_one _)
    have h₂ : C.L ^ 2 ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos he
    have h₃ : 28 * C.L ≤ C.L ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hL
    omega

/-- **A neighbourhood of a site of the reading set in a component** (Core, `def:term-pieces`(i)): the base of the reading set contains each component which it meets, so that a site `x` of the support next to `𝒲₂` lies in the base, and the sites within `L^i + 4` of it, `i` its layer, lie in the neighbourhood of the reading set. -/
theorem IsPieceGeometry.mem_readingNbhd_of_near (hg : A.IsPieceGeometry) {x y : Site C.size} (hx : x ∈ A.readingNbhd) (hxZ : x ∈ ℓ.treatedRegion 𝒳) (hxs : x ∈ ℓ.support) (hy : y ∈ ℓ.treatedRegion 𝒳)
    (hd : dinf y x ≤ C.L ^ ℓ.toDomainSeq.toDomSeq.sc x + 4) : y ∈ A.readingNbhd := by
  obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
  have hxY : x ∈ A.Y₁ := by
    by_contra h
    exact absurd (hg.readingMargin hx x h) (by rw [dinf_self]; exact Nat.not_lt_zero _)
  refine mem_readingNbhd.2 ⟨⟨ℓ.toDomainSeq.toDomSeq.sc x, ℓ.sc_le x, x, hg.pieceBase_saturated X hX ⟨x, mem_inter.2 ⟨hxX, hxY⟩⟩ hxX, hxs, (DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).1 (ℓ.toDomainSeq.toDomSeq.mem_sc x), hd⟩, mem_union_right _ hy⟩

/-- **The layers of the localised sequence on the neighbourhood of the reading set** (Core, `def:minimal-sequence`, `def:term-pieces`): they are those of the label. -/
theorem IsPieceGeometry.sc_labelSeqOn (hg : A.IsPieceGeometry) {x : Site C.size} (hx : x ∈ A.readingNbhd) :
    (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁).toDomSeq.sc x = ℓ.toDomainSeq.toDomSeq.sc x := by
  have hL : 11 ≤ C.L := (by norm_num : 11 ≤ 28).trans A.hL
  refine le_antisymm ?_ ?_
  · refine (ℓ.toDomainSeq.toDomSeq.mem_iff x _).1 ((DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).2 ?_)
    exact (mem_inter.1 ((DomainSeq.mem_toDomSeq_Ω (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁)).1 ((ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁).toDomSeq.mem_sc x))).1
  · obtain ⟨m, hm⟩ : ∃ m, m = ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
    have hmn : m ≤ n := hm ▸ ℓ.sc_le x
    have hxm : x ∈ ℓ.Ω m := hm ▸ (DomainSeq.mem_toDomSeq_Ω ℓ.toDomainSeq).1 (ℓ.toDomainSeq.toDomSeq.mem_sc x)
    rw [← hm]
    refine ((ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁).toDomSeq.mem_iff x m).1 ((DomainSeq.mem_toDomSeq_Ω (ℓ.labelSeqOn A.𝔫.toBoundaryParams A.Y₁)).2 (mem_inter.2 ⟨hxm, ?_⟩))
    change x ∈ minimalΩ C.toScales A.𝔫.toBoundaryParams.eMc A.𝔫.toBoundaryParams.M₁ A.Y₁ n m
    rw [minimalΩ_of_le hmn]
    exact CubeSystem.mem_minimalDomain_of_le_dinf hL A.𝔫.toBoundaryParams.M₁_le A.𝔫.toBoundaryParams.eMc_add_two_le ℓ.ord_le (y := x) (hg.readingMargin hx) ((dinf_self x).trans_le (Nat.zero_le _)) hmn

end Label.TermPieceChain

end CoreLean.WilsonLoop

end
