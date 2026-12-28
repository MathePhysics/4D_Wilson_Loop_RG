module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Core.JoinPlaquettes
public import CoreLean.WilsonLoop.Core.JoinSequenceData
public import CoreLean.WilsonLoop.Core.JoinSequenceSupport
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.OperationPlaquetteLayers
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers
public import CoreLean.WilsonLoop.Core.StepComparison
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# Joining backgrounds across a block of operations — `lem:join-plaquettes`

## Main definitions

`Label.Formation.blockRegion` is the union of the regions of the final block of operations.
`Label.Formation.blockShrunkRegion` takes the union after shrinking each region by two cubes.
`Label.Formation.blockJoinRegion` takes the complement after shrinking `blockRegion` by one cube.

## Main statements

* `Label.Formation.exists_blockStart_data` follows the history through the final block.
* `Label.Formation.exists_join_region` gives data at the start of the block that agree with
  the new data on the common region, and locates its collar in the old top layer.
* `DomainSeq.le_siteDist_joinSeq` bounds the weighted distance from the block centre of a
  corner to the ends of the exceptional bonds.
* `HistoryTests.MinimiserSetting.isCritical_restrict_backgroundField` gives criticality of the
  restricted background for its averages on the smaller sequence.
* `MinimiserConstants.TwoMinimisersComparison.exists_joinPlaquettes_of_isMinimal` proves
  `eq:join-plaquettes` for arbitrary collar layer and width.
* `MinimiserConstants.TwoMinimisersComparison.exists_joinPlaquettes` compares the two
  backgrounds on this region when both data are regular.

## Implementation notes

The distance estimate uses the level surface one spacing inside the collar and the
separation of the joined sequence of block size `M_c`. The earlier top-layer estimate
`le_siteDist_joinSeq` also applies when only an upper bound on the corner layers is known.
Part (i) of `prop:history-regular` supplies regular data at both ends of the block.

## References

Core, `def:history`, `lem:join-plaquettes`, `lem:two-minimisers`, `prop:history-regular`(ii).
-/

@[expose] public section

noncomputable section

open Finset CoreLean.Blocks
open scoped Topology

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {N : ℕ} {G : GaugeGroup N}

namespace Label.Formation

/-- The union of the regions of the operations since the last step (`def:history`). -/
@[simp] def blockRegion : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Finset (Site C.size)
  | _, _, .zero => ∅
  | _, _, .step .. => ∅
  | _, _, .operation f ρ _ => f.blockRegion ∪ ρ.region

/-- The union of the regions where the individual operations may change data
(`def:history`(iii)). -/
@[simp] def blockShrunkRegion : {n : ℕ} → {ℓ : Label C n} → ℓ.Formation → Finset (Site C.size)
  | _, _, .zero => ∅
  | _, _, .step .. => ∅
  | _, _, .operation f ρ _ => f.blockShrunkRegion ∪ ρ.shrunkRegion

/-- The common region `𝖸` of `lem:join-plaquettes` for the final block of operations.
Shrink the union `𝒵` by one cube of `𝗋_n` and take the complement. -/
def blockJoinRegion (f : ℓ.Formation) : Finset (Site C.size) :=
  ((C.r n ℓ.ord_le).shrinkSites f.blockRegion 1)ᶜ

/-- Shrinking each region before taking the union gives a subset of the twice shrunk
union (`lem:join-plaquettes`, particular case). -/
theorem blockShrunkRegion_subset (f : ℓ.Formation) :
    f.blockShrunkRegion ⊆ (C.r n ℓ.ord_le).shrinkSites f.blockRegion 2 := by
  induction f with
  | zero | step => exact empty_subset _
  | operation f ρ _ ih =>
    rw [blockShrunkRegion, blockRegion]
    exact union_subset (ih.trans (CubeGrid.shrinkSites_mono subset_union_left _))
      (CubeGrid.shrinkSites_mono subset_union_right _)

variable [CompactSpace G.carrier] {H : HistoryNumbers C G} {V : Data G C.toScales}

/-- The support and the domains through order `n` grow by the union of the regions of the block.
Off the union of the individually shrunk regions the domains and data agree with the start
(`def:history`(iii), `prop:history-regular`(ii)). -/
theorem exists_blockStart_data (f : ℓ.Formation) (hV : f.HasHistory H V)
    (hχ : H.labelTest ℓ (V n) ≠ 0) :
    ℓ.supportPlus = f.blockStart.1.supportPlus ∪ f.blockRegion ∧
    (∀ i ≤ n, ℓ.Ω i = f.blockStart.1.Ω i ∪ f.blockRegion) ∧
    (∀ i x, x ∉ f.blockShrunkRegion →
      (x ∈ ℓ.Ω i ↔ x ∈ f.blockStart.1.Ω i)) ∧
    ∃ W : Data G C.toScales, f.blockStart.2.HasHistory H W ∧
      H.labelTest f.blockStart.1 (W n) ≠ 0 ∧
      W.EqOnLayers f.blockStart.1.toDomainSeq f.blockShrunkRegionᶜ V := by
  induction f generalizing V with
  | zero | step =>
    exact ⟨(union_empty _).symm, fun _ _ ↦ (union_empty _).symm, fun _ _ _ ↦ Iff.rfl, V, hV, hχ,
      Data.EqOnLayers.refl ..⟩
  | @operation n ℓ f ρ hLR ih =>
    obtain ⟨⟨U, hU, hχU, hVU⟩, hρ, -⟩ := (f.hasHistory_operation ρ hLR V).1 hV
    obtain ⟨hs, hz, hΩ, W, hW, hχW, hWU⟩ := ih hU hχU
    let Y := (f.blockShrunkRegion ∪ ρ.shrunkRegion)ᶜ
    have left {x} (hx : x ∈ Y) : x ∉ f.blockShrunkRegion :=
      fun h ↦ mem_compl.1 hx (mem_union_left _ h)
    have right {x} (hx : x ∈ Y) : x ∉ ρ.shrunkRegion :=
      fun h ↦ mem_compl.1 hx (mem_union_right _ h)
    have heq (i x) (hx : x ∈ Y) : x ∈ (ℓ.rLabel ρ hLR).Ω i ↔ x ∈ f.blockStart.1.Ω i := by
      rcases le_or_gt i n with hi | hi
      · exact (hρ.mem_rLabel_Ω_iff hLR hi (right hx)).trans (hΩ i x (left hx))
      · rw [Label.Ω_of_lt _ _ hi, Label.Ω_of_lt _ _ hi]
    rw [blockStart_operation, blockRegion, blockShrunkRegion]
    refine ⟨?_, ?_, fun i x hx ↦ heq i x (mem_compl.2 hx), W, hW, hχW, ⟨?_⟩⟩
    · rw [hρ.supportPlus_rLabel hLR, Label.chainNewSupport, hs, union_assoc]
      rfl
    · intro i hi
      rw [Label.rLabel_Ω_of_le ρ hLR hi, hz i hi, union_assoc]
    · intro j hj b hb hx hy
      have hb' : b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds j hj := by
        refine (DomainSeq.mem_layerBonds_congr ?_).2 hb
        rintro i x _ (rfl | rfl)
        exacts [heq i _ hx, heq i _ hy]
      exact (hWU.layer j hj b hb (mem_compl.2 (left hx)) (mem_compl.2 (left hy))).trans
        (hVU j hj b (mem_sdiff.2 ⟨hb', fun h ↦
          (Scales.mem_bondsMeeting.1 h).elim (right hx) (right hy)⟩)).symm

/-- The exterior of the once shrunk union satisfies the particular case of
`lem:join-plaquettes` for the whole block. Every site below layer `n` in the new support
belongs to the common part of the supports. -/
theorem exists_join_region (f : ℓ.Formation) (hV : f.HasHistory H V)
    (hχ : H.labelTest ℓ (V n) ≠ 0) :
    ∃ W : Data G C.toScales,
      f.blockStart.2.HasHistory H W ∧ H.labelTest f.blockStart.1 (W n) ≠ 0 ∧
      (C.r n ℓ.ord_le).IsUnion f.blockJoinRegion ∧
      f.blockStart.1.toDomainSeq.CollarIn f.blockJoinRegion n (C.M * C.R n * C.L ^ n) ∧
      (∀ i, ℓ.Ω i ∩ f.blockJoinRegion = f.blockStart.1.Ω i ∩ f.blockJoinRegion) ∧
      f.blockStart.1.supportPlus ⊆ ℓ.supportPlus ∧
      W.EqOnLayers f.blockStart.1.toDomainSeq (f.blockJoinRegion ∩ f.blockStart.1.supportPlus) V ∧
      ∀ z ∈ ℓ.supportPlus, ℓ.toDomainSeq.toDomSeq.sc z < n →
        z ∈ f.blockJoinRegion ∩ f.blockStart.1.supportPlus := by
  obtain ⟨hs, hz, hΩ, W, hW, hχW, hWV⟩ := f.exists_blockStart_data hV hχ
  let g := C.r n ℓ.ord_le
  have htop : f.blockRegion ⊆ ℓ.Ω n := subset_union_right.trans (hz n le_rfl).ge
  have hY {x} (hx : x ∈ f.blockJoinRegion) : x ∉ f.blockShrunkRegion :=
    fun h ↦ mem_compl.1 hx (CubeGrid.unionSites_mono (Cubes.shrink_anti_left (by decide) _)
      (f.blockShrunkRegion_subset h))
  refine ⟨W, hW, hχW, (g.isUnion_shrinkSites _ _).compl, ?_, ?_, ?_, ⟨?_⟩, ?_⟩
  · intro x hx hx'
    rw [← C.r_side ℓ.ord_le] at hx'
    rw [blockJoinRegion, compl_compl] at hx'
    have hxZ : x ∈ f.blockRegion := by
      refine g.unionSites_inner_subset _ (CubeGrid.unionSites_mono
        (Cubes.enlargeIter_shrink_subset 1 _) (g.siteNbhd_unionSites_subset_enlarge ?_ hx'))
      exact le_rfl
    refine mem_sdiff.2 ⟨(hΩ n x (hY hx)).1 (htop hxZ), ?_⟩
    change x ∉ f.blockStart.1.Ω _
    rw [Label.Ω_of_lt _ _ n.lt_succ_self]
    exact notMem_empty _
  · intro i
    ext x
    exact mem_inter.trans ((and_congr_left fun hx ↦ hΩ i x (hY hx)).trans mem_inter.symm)
  · rw [hs]
    exact subset_union_left
  · exact fun j hj b hb hx hy ↦ hWV.layer j hj b hb
      (mem_compl.2 (hY (mem_inter.1 hx).1)) (mem_compl.2 (hY (mem_inter.1 hy).1))
  · intro z hzs hzn
    have h : z ∉ f.blockRegion := fun h ↦ hzn.not_ge (ℓ.le_sc_iff.2 (htop h))
    rw [hs] at hzs
    exact mem_inter.2 ⟨mem_compl.2 fun hz' ↦ h (g.shrinkSites_subset _ _ hz'),
      (mem_union.1 hzs).resolve_right h⟩

end Label.Formation

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}

/-- **The distance across the collar at any layer** (Core, `lem:join-plaquettes`).
Take the level surface one spacing inside the collar. Centres above `i₀` lie on the
far side by separation from the collar, and the other centres move by at most one spacing.
The width `d` is in fine lattice units. -/
theorem le_siteDist_joinSeq_of_collarIn {Y : Finset (Site S.size)} {eMc M₁ d j i₀ : ℕ}
    {hc : eMc ≤ S.mT} {hle : eMc ≤ e} {hR : 27 * S.L ^ eMc ≤ R * S.L ^ e}
    {hi : 1 ≤ i₀} {hK : D.JoinCollar eMc M₁ Y i₀} (hik : i₀ ≤ S.k)
    (hcol : D.CollarIn Y i₀ d) (hd : 2 * (minimalDepth S eMc M₁ i₀ + 2 * S.L ^ i₀) ≤ d)
    {x y : Site S.size} (hx : DistGE d Yᶜ {x})
    (hj : j ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ j + 1)
    (hy : y ∈ siteNbhd Yᶜ (minimalDepth S eMc M₁ i₀ + S.L ^ i₀)) :
    27 * (S.L : ℝ) ^ eMc * ↑(Nat.dist i₀ j - 2) +
      (↑(d - S.L ^ i₀) - ↑(minimalDepth S eMc M₁ i₀ + S.L ^ i₀)) / (S.L : ℝ) ^ i₀ ≤
        (D.joinSeq eMc M₁ Y i₀ hc hle hR hi hK).siteDist
          (SmallFieldBlocks.bc (D.joinSeq eMc M₁ Y i₀ hc hle hR hi hK).toDomSeq x) y := by
  let J := D.joinSeq eMc M₁ Y i₀ hc hle hR hi hK
  let b := SmallFieldBlocks.bc J.toDomSeq x
  have hp := pow_pos S.L_pos i₀
  have hsc : J.toDomSeq.sc x = D.toDomSeq.sc x := by
    have hm (i) : i ≤ J.toDomSeq.sc x ↔ i ≤ D.toDomSeq.sc x := by
      rw [← J.toDomSeq.mem_iff, ← D.toDomSeq.mem_iff, J.mem_toDomSeq_Ω, D.mem_toDomSeq_Ω]
      exact mem_joinSeq_Ω_iff_of_distGE hik (hx.mono (by omega) Subset.rfl Subset.rfl) i
    exact le_antisymm ((hm _).1 le_rfl) ((hm _).2 le_rfl)
  have hlow : DistGE d Yᶜ (J.Ω (i₀ + 1)) := by
    intro u hu v hv
    rw [show J.Ω (i₀ + 1) = D.Ω (i₀ + 1) ∩ Y from joinSeq_Ω_of_lt (by omega)] at hv
    by_contra! h
    exact (mem_sdiff.1 (hcol v (mem_inter.1 hv).2
      (mem_siteNbhd.2 ⟨u, hu, by rw [dinf_comm]; omega⟩))).2 (mem_inter.1 hv).1
  have hb : DistGE (d - S.L ^ i₀) Yᶜ {b} := by
    rcases le_or_gt (J.toDomSeq.sc x) i₀ with hm | hm
    · have hxb : dinf x b < S.L ^ i₀ :=
        (SmallFieldBlocks.dinf_bc_lt (S := J.toDomSeq) x).trans_le
          (Nat.pow_le_pow_right S.L_pos hm)
      refine distGE_singleton_right_iff.2 fun u hu ↦ ?_
      have := distGE_singleton_right_iff.1 hx u hu
      have := dinf_triangle u b x
      rw [dinf_comm x b] at hxb
      omega
    · have hmem : b ∈ J.Ω (i₀ + 1) := by
        rw [← J.mem_toDomSeq_Ω, J.toDomSeq.mem_iff, SmallFieldBlocks.sc_bc]
        exact hm
      exact hlow.mono (Nat.sub_le ..) Subset.rfl (singleton_subset_iff.2 hmem)
  obtain ⟨u, hu, hyu⟩ := mem_siteNbhd.1 hy
  have key := J.layers_add_collar_le_siteDist_of_band (i₀ := i₀) ⟨u, hu⟩
    (ρ₀ := minimalDepth S eMc M₁ i₀ + S.L ^ i₀) (ρ := d - S.L ^ i₀) (by omega)
    (hlow.mono (by omega) Subset.rfl Subset.rfl) ?_ hb ⟨u, mem_compl.1 hu, hyu⟩
  · refine le_trans (add_le_add_left ?_ _) key
    rw [SmallFieldBlocks.sc_bc, hsc]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases h : Nat.dist i₀ j ≤ 2
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      exact le_max_right _ _
    refine le_trans ?_ (le_max_left _ _)
    rw [Nat.cast_sub (by omega : 2 ≤ Nat.dist i₀ j), Nat.cast_ofNat]
    have h₁ : (j : ℝ) ≤ D.toDomSeq.sc x := by exact_mod_cast hj.1
    have h₂ : (D.toDomSeq.sc x : ℝ) ≤ j + 1 := by exact_mod_cast hj.2
    rcases le_total i₀ j with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle, Nat.cast_sub hle]
      linarith [le_abs_self ((D.toDomSeq.sc x : ℝ) - i₀)]
    · rw [Nat.dist_eq_sub_of_le_right hle, Nat.cast_sub hle]
      linarith [neg_le_abs ((D.toDomSeq.sc x : ℝ) - i₀)]
  · intro w hw hw'
    obtain ⟨z, hz, hzw⟩ := exists_dinf_le_of_not_distGE hw'
    have hwY : w ∈ Y := by
      by_contra hn
      have := distGE_singleton_right_iff.1 hw w (mem_compl.2 hn)
      rw [dinf_self] at this
      omega
    exact (mem_joinSeq_Ω_iff_of_distGE hik (hw.mono (by omega) Subset.rfl Subset.rfl) i₀).2
      (mem_sdiff.1 (hcol w hwY (mem_siteNbhd.2 ⟨z, hz, by rw [dinf_comm]; omega⟩))).1

/-- In the sequence joined at the top layer `n`, the weighted distance from the block centre
of a corner `x` below or in layer `j + 1` and outside the collar to a bond end `y` near the
boundary is at least `27 L^{eMc} max{n - j - 2, 0} + d/2` (Core, "The comparison" in the
proof of `lem:join-plaquettes`). -/
theorem le_siteDist_joinSeq {Y : Finset (Site S.size)} {eMc M₁ d j : ℕ}
    {hc : eMc + 1 ≤ S.mT} {hle : eMc + 1 ≤ e}
    {hR : 27 * S.L ^ (eMc + 1) ≤ R * S.L ^ e} {hn : 1 ≤ n}
    {hK : D.JoinCollar (eMc + 1) M₁ Y n} (hnk : n ≤ S.k) (htop : D.Ω (n + 1) = ∅)
    (hcol : D.CollarIn Y n (d * S.L ^ n))
    (hd : 2 * (minimalDepth S (eMc + 1) M₁ n + 2 * S.L ^ n) ≤ d * S.L ^ n)
    {x y : Site S.size} (hx : DistGE (d * S.L ^ n) Yᶜ {x}) (hj : D.toDomSeq.sc x ≤ j + 1)
    (hy : y ∈ siteNbhd Yᶜ (minimalDepth S (eMc + 1) M₁ n + S.L ^ n)) :
    27 * (S.L : ℝ) ^ eMc * ((n - j - 2 : ℕ) : ℝ) + d / 2 ≤
      (D.joinSeq (eMc + 1) M₁ Y n hc hle hR hn hK).siteDist
        (SmallFieldBlocks.bc (D.joinSeq (eMc + 1) M₁ Y n hc hle hR hn hK).toDomSeq x) y := by
  let J := D.joinSeq (eMc + 1) M₁ Y n hc hle hR hn hK
  let t := minimalDepth S (eMc + 1) M₁ n
  let A := (siteNbhd Yᶜ (t + S.L ^ n))ᶜ
  have hp := pow_pos S.L_pos n
  change 2 * (t + 2 * S.L ^ n) ≤ d * S.L ^ n at hd
  -- A path from the block centre to y exits A through the top layer of J.
  have htopJ : J.Ω (n + 1) = ∅ := subset_empty.1 ((joinSeq_Ω_subset _).trans htop.le)
  have hsc : J.toDomSeq.sc x ≤ D.toDomSeq.sc x :=
    (D.toDomSeq.mem_iff x _).1 ((D.mem_toDomSeq_Ω).2
      (joinSeq_Ω_subset _ (J.mem_toDomSeq_Ω.1 (J.toDomSeq.mem_sc x))))
  let b := SmallFieldBlocks.bc J.toDomSeq x
  have hb : dinf x b < S.L ^ n :=
    (SmallFieldBlocks.dinf_bc_lt (S := J.toDomSeq) x).trans_le
      (Nat.pow_le_pow_right S.L_pos (J.le_of_mem_Ω htopJ (J.toDomSeq.mem_sc x)))
  have hfar (z) (hz : z ∈ siteNbhd Yᶜ (t + S.L ^ n)) :
      d * S.L ^ n ≤ 2 * dinf b z := by
    obtain ⟨w, hw, hzw⟩ := mem_siteNbhd.1 hz
    have := hx.symm x (mem_singleton_self x) w hw
    have := dinf_triangle x b w
    have := dinf_triangle b z w
    omega
  have hbA : b ∈ A := mem_compl.2 fun h ↦ by
    have := hfar b h
    rw [dinf_self] at this
    omega
  -- The first site outside A is still at least t cells from the complement of Y.
  have hA (u) (hu : u ∈ A) (v) (hv : v ∉ A) (huv : dinf u v ≤ 1) : v ∈ J.Ω n := by
    have hv' := notMem_compl.1 hv
    have hsep : DistGE t Yᶜ {v} := by
      intro w hw v' hv'
      rw [mem_singleton] at hv'
      subst v'
      by_contra! h
      have := dinf_triangle u v w
      rw [dinf_comm w v] at h
      exact mem_compl.1 hu (mem_siteNbhd.2 ⟨w, hw, by omega⟩)
    have hvY : v ∈ Y := by
      by_contra h
      exact mem_compl.1 hu (mem_siteNbhd.2 ⟨v, mem_compl.2 h, by omega⟩)
    exact (mem_joinSeq_Ω_iff_of_distGE hnk hsep n).2
      (mem_sdiff.1 (hcol v hvY (siteNbhd_mono Subset.rfl (by omega) hv'))).1
  rw [add_comm]
  refine le_trans ?_ (J.dinf_div_pow_add_le_siteDist (j := J.toDomSeq.sc x)
    hnk htopJ hA hbA (fun h ↦ mem_compl.1 h hy) (J.bc_notMem_Ω_sc_succ x))
  refine add_le_add ?_ ?_
  · rw [le_div_iff₀ (pow_pos (by exact_mod_cast S.L_pos) _), div_mul_eq_mul_div,
      div_le_iff₀ (by norm_num), mul_comm _ (2 : ℝ)]
    exact_mod_cast hfar y hy
  · have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
    push_cast
    rw [← mul_assoc, pow_succ, ← mul_assoc 27, mul_left_comm (1 - _), sub_mul, one_mul,
      inv_mul_cancel₀ (by linarith : (S.L : ℝ) ≠ 0)]
    have hL' : (1 : ℝ) ≤ S.L - 1 := by
      have : (2 : ℝ) ≤ S.L := by exact_mod_cast S.one_lt_L
      linarith
    have hle' : n - j - 2 ≤ n - J.toDomSeq.sc x - 1 := by omega
    exact mul_le_mul (le_mul_of_one_le_right (by positivity) hL')
      (Nat.cast_le.2 hle') (by positivity) (by positivity)

end DomainSeq

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L eMc : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants}

/-- The collar of one cube of `𝗋_n` accommodates the minimal sequence of block size
`L M_c` and two spacings, twice over (`lem:join-plaquettes`). -/
theorem CubeSystem.join_depth_le (hL : 28 ≤ C.L) (he : eMc + 2 ≤ C.eM)
    {M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ (eMc + 1)) (n : ℕ) :
    2 * (minimalDepth C.toScales (eMc + 1) M₁ n + 2 * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
  have h : 12 * C.L ^ (eMc + 1) ≤ C.M * C.R n :=
    calc
      _ ≤ C.L * C.L ^ (eMc + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = C.L ^ (eMc + 2) := (pow_succ' _ _).symm
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos he
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)
  have hd := minimalDepth_le_four_mul (S := C.toScales) (by omega) hM₁ n
  have h₁ := Nat.mul_le_mul_right (C.L ^ n) h
  have h₂ := Nat.le_mul_of_pos_left (C.L ^ n) (pow_pos C.L_pos (eMc + 1))
  rw [mul_assoc] at hd h₁
  omega

/-- The restriction of the background to `W` is critical for its averages on the layers
of the smaller sequence `J` (Core, `lem:join-plaquettes`, "The two configurations",
`thm:minimiser`(i), `prop:comparison`(i)). -/
theorem HistoryTests.MinimiserSetting.isCritical_restrict_backgroundField {H : HistoryTests C G}
    (hS : H.MinimiserSetting K hr hG eMc) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (ha : ε ≤ K.a₁v)
    {V : Data G C.toScales} (hV : IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε)
    {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] {J : DomainSeq C.toScales e he R}
    (hJ : K.Fits J) (hΩ : ∀ i, J.Ω i ⊆ ℓ.Ω i) {W : Finset (Site C.size)}
    (hW : J.HasCollar W) (hs : W ⊆ ℓ.supportPlus) :
    IsCritical hr J W hG K.a₀v (Data.averages hr (ℓ.backgroundField H.cubeTest H.𝔱 V))
      (SupportField.restrict W (ℓ.backgroundField H.cubeTest H.𝔱 V)) := by
  refine IsCritical.restrict_averages_of_Ω_subset (D := ℓ.toDomainSeq) (V := V)
    hΩ C.two_mul_L_le_mul_pow_eM hJ.two_mul_L_le ℓ.hasCollar_supportPlus hW hs ?_
  rw [Label.backgroundField, SupportField.restrict_extend]
  have hcrit := ℓ.isCritical_background (by omega) _ H.𝔱
    (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp hε (ha.trans_eq hS.a₁v_eq.symm) hV
  rw [hS.cubeTest_eq] at hcrit ⊢
  exact hcrit

/-- The discrete collar has room for the minimal sequence and a half-width of
weighted length, even after rounding down to sites (Core, `lem:join-plaquettes`). -/
theorem join_collar_bounds {S : Scales} (hL : 11 ≤ S.L) {M₁ : ℕ}
    (hM : M₁ ≤ S.L ^ eMc) {Dc : ℝ} (hd : 31 * (S.L : ℝ) ^ eMc + 2 ≤ Dc) (i : ℕ) :
    let d := ⌊Dc * (S.L : ℝ) ^ i⌋₊
    let t := minimalDepth S eMc M₁ i
    t + 27 * S.L ^ eMc * S.L ^ i + 1 ≤ d ∧ 2 * (t + 2 * S.L ^ i) ≤ d ∧
      Dc / 2 ≤ (↑(d - S.L ^ i) - ↑(t + S.L ^ i)) / (S.L : ℝ) ^ i := by
  intro d t
  have hp := pow_pos S.L_pos i
  have hm := Nat.le_mul_of_pos_left (S.L ^ i) (pow_pos S.L_pos eMc)
  have ht : t ≤ 4 * S.L ^ eMc * S.L ^ i := minimalDepth_le_four_mul hL hM i
  have hw : (31 * S.L ^ eMc + 2) * S.L ^ i ≤ d := by
    apply Nat.le_floor
    push_cast
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  rw [add_mul, mul_assoc] at hw
  rw [mul_assoc] at ht
  refine ⟨by rw [mul_assoc]; omega, by omega, ?_⟩
  have hv : 2 * (t + 2 * S.L ^ i) + 1 ≤ d := by omega
  have hv' : 2 * ((t : ℝ) + 2 * (S.L : ℝ) ^ i) + 1 ≤ d := by exact_mod_cast hv
  have hu : Dc * (S.L : ℝ) ^ i < d + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast S.L_pos) _), Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- **Joining two axial minimisers** (Core, `lem:join-plaquettes`, `eq:join-plaquettes`).
The first field has the plaquette bound `α` on the domains, the second has regular data.
The collar may be at any order `i₀`, with real width `Dc` in units of `a_{i₀}`.
We take the integer part only when testing site distances. The threshold `cs` also accounts
for the independently chosen straight-extension constant in the comparison theorem. -/
theorem MinimiserConstants.TwoMinimisersComparison.exists_joinPlaquettes_of_isMinimal
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hL : 11 ≤ L)
    (hrQ : 8 * Q.Cs * K.B₃ * Q.aCirc ≤ r)
    (hδ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs > (0 : ℝ), K.IsMinimalOrbit hr hG →
      ∀ {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
        {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'},
        K.Fits D → K.Fits D' → eMc ≤ e → 27 ≤ R → K.R₂ * K.M₁ ≤ S.L ^ eMc →
      ∀ {hm : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ hm K.R₂)
        (W' : D'.Support K.eM₁ hm K.R₂) {X X' : Finset (Site S.size)},
        W.sites = X → W'.sites = X' → X ⊆ X' →
      ∀ {i₀ : ℕ}, 1 ≤ i₀ → i₀ ≤ S.k → ∀ {hg : eMc + i₀ ≤ S.mT + S.k}
        {Y : Finset (Site S.size)}, (S.grid _ hg).IsUnion Y →
      ∀ {Dc : ℝ}, 31 * (S.L : ℝ) ^ eMc + 2 ≤ Dc →
        D.CollarIn Y i₀ ⌊Dc * (S.L : ℝ) ^ i₀⌋₊ → (∀ i, D'.Ω i ∩ Y = D.Ω i ∩ Y) →
      ∀ {V V' : Data G S} {U : SupportField G X} {U' : SupportField G X'}
        (t t' : RetainedGauge.TransportRule),
        IsMinimal hr D X hG K.a₀v V U → IsMinimal hr D' X' hG K.a₀v V' U' →
        D.IsAxialGaugeOn X (TransportRule.ofRetained S hr hG t) hr V U →
        D'.IsAxialGaugeOn X' (TransportRule.ofRetained S hr hG t') hr V' U' →
        V.EqOnLayers D (Y ∩ X) V' →
      ∀ {α ε : ℝ}, 0 ≤ α → 0 ≤ ε → D.HasSmallPlaquettesOn X (U.extend V.background) α →
        IsRegularData hr D' X' V' ε →
        2 * ((S.L : ℝ) ^ 2 * (α + K.B₃ * ε)) ≤
          min (K.εStar Kd eMc) (2 * regAvgSmallConst G r S.L) →
        α + K.B₃ * ε ≤ cs →
      ∀ {j : ℕ} {x : Site S.size} {μ ν : Fin 4}, plaqCorners x μ ν ⊆ X →
        (∀ z ∈ plaqCorners x μ ν, DistGE ⌊Dc * (S.L : ℝ) ^ i₀⌋₊ Yᶜ {z}) →
        (∀ z ∈ plaqCorners x μ ν, j ≤ D.toDomSeq.sc z ∧ D.toDomSeq.sc z ≤ j + 1) →
        ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U.extend V.background) (x, μ, ν) ≤
          twoMinimisersThreshold N →
        ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U'.extend V'.background) (x, μ, ν) ≤
          ((S.L : ℝ) ^ j) ^ 2 * plaqDev (U.extend V.background) (x, μ, ν) +
            20 * Q.Cc * Cs * Real.exp (-(Q.δ₂ / 4 * Dc)) *
              ((S.L : ℝ) ^ (16 * (Nat.dist i₀ j - 2)))⁻¹ * (α + K.B₃ * ε) := by
  obtain ⟨Cs, hCs, cs, hcs, hdev⟩ :=
    DomainSeq.exists_bondDeviation_averages_joinSeq_le_of_plaquettes hr hG
  have hCs₀ := zero_lt_one.trans_le hCs
  have hB := K.B₃_pos
  have hQ := Q.Cs_pos
  have ha := Q.aCirc_pos
  refine ⟨Cs, hCs, min cs (4 * K.B₃ * Q.aCirc / (Cs / Q.Cs)), by positivity, ?_⟩
  intro hK S e e' R R' he he' D D' hD hD' hec hR hMc hm W W' X X' hW hW' hWW i₀ hi hik hg Y
    hY Dc hDc hcol hΩ V V' U U' t t' hu hu' hax hax' hVV α ε hα hε hpl hV' hsmall hcs' j x μ ν
    hx hfar hj hp
  subst X X'
  have : NeZero R := ⟨by omega⟩
  have : NeZero R' := by
    have h := hD'.two_mul_L_le
    have := S.L_pos
    exact ⟨fun h0 ↦ by rw [h0, zero_mul] at h; omega⟩
  have hSL := hD.L_eq
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc := hSL ▸ hMc
  have hm₁ := K.eM₁_le_of_mul_le hMc'
  have hM := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc
  have hc := hec.trans he
  have hsep := Nat.mul_le_mul hR (Nat.pow_le_pow_right S.L_pos hec)
  obtain ⟨hdepth, hd, hhalf⟩ := join_collar_bounds (hSL ▸ hL) hM hDc i₀
  have hcollar := DomainSeq.joinCollar_of_forall_notMem hdepth
    (fun z hz hz' ↦ (mem_sdiff.1 (hcol z hz hz')).2)
  let J := D.joinSeq eMc K.M₁ Y i₀ hc hec hsep hi hcollar
  have hJ : K.Fits J :=
    ⟨hSL, hm₁, hMc.trans (Nat.le_mul_of_pos_left _ (by decide)), hD.ten_mul_lt⟩
  let A : J.Support K.eM₁ hm K.R₂ := W.joinInter (hg := by omega) hik
    (hY.of_dvd (Scales.grid_side_dvd _ _ (show eMc + 1 ≤ eMc + i₀ by omega)))
    (hm₁.trans (Nat.le_succ _)) K.M₁_pos (by rw [hSL]; exact hMc')
  have hA := A.hasCollar hJ.two_le_R₂_mul
  have hsub (i) : J.Ω i ⊆ D.Ω i := DomainSeq.joinSeq_Ω_subset i
  have hsub' (i) : J.Ω i ⊆ D'.Ω i := DomainSeq.joinSeq_Ω_subset_of_inter_eq (hΩ i)
  have hs : A.sites ⊆ W.sites := inter_subset_right
  have hs' : Y ∩ W.sites ⊆ W'.sites := hs.trans hWW
  -- Regularity of the first data follows from the plaquettes alone.
  have hα' := mul_nonneg K.B₃_nonneg hε
  have h₁ := hsmall.trans (min_le_left _ _)
  have h₂ := hsmall.trans (min_le_right _ _)
  have hle := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hα' (a := α))
    (sq_nonneg (S.L : ℝ))
  have hc₂ : (S.L : ℝ) ^ 2 * α ≤ regAvgSmallConst G r S.L := by linarith
  have hstar : 2 * ((S.L : ℝ) ^ 2 * α) ≤ K.εStar Kd eMc := by linarith
  have hv := Kd.le_of_Cd'_mul_le (K.εStar_pos Kd eMc).le
    (MinimiserConstants.Cd'_mul_le_a₁v_of_le_εStar (hMc'.trans
      (Nat.le_mul_of_pos_left _ (by decide))) le_rfl)
  have hεa : ε ≤ K.a₁v := by
    have hl : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
    have := le_mul_of_one_le_left hε K.one_le_B₃
    have := le_mul_of_one_le_left (add_nonneg hα hα') hl
    linarith
  have hw := W.hasCollar hD.two_le_R₂_mul
  have heq : V.EqOnLayers D W.sites (Data.averages hr (U.extend V.background)) :=
    ⟨fun i hi b hb hz hw ↦ by
      rw [Data.averages_apply_of_le hr _ hi]
      exact (hu.1.2 i hi b hb hz hw).symm⟩
  have hV := (heq.isRegularData_iff hD.two_mul_L_le hw).2
    (hpl.isRegularData_averages hr hD.two_mul_L_le (fun _ ↦ subset_rfl) subset_rfl hw hα hc₂)
  have hcrit := (hK.minimalOrbit hD W).isCritical_of_isMinimal (by positivity)
    (hstar.trans hv) hV hu
  have hcrit' := (hK.minimalOrbit hD' W').isCritical_of_isMinimal hε hεa hV' hu'
  have hpl' := DomainSeq.HasSmallPlaquettesOn.of_mem_regularFields hα'
    ((hK.minimalOrbit hD' W').mem_regularFields_of_isMinimal hε hεa hV' hu') V'.background
  have hreg := (hpl.isRegularData_averages hr hJ.two_mul_L_le hsub hs hA hα hc₂).mono hstar
  have hdata (i) (hi : i ≤ S.k) (b) (hb : b ∈ D.layerBonds i hi)
      (hbW : b ∈ S.bondsWithin i hi (Y ∩ W.sites)) : V i b.1 b.2 = V' i b.1 b.2 := by
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbW
    exact hVV.layer i hi b hb hx hy
  obtain ⟨hcs₁, hcs₂⟩ := le_min_iff.1 hcs'
  have hdev' := hdev t t' D D' W.Ω_one_subset hα ((le_add_of_nonneg_right hα').trans hcs₁)
    hα' ((le_add_of_nonneg_left hα).trans hcs₁) U hu.1.2 hpl hax U' hu'.1.2 hpl' hax'
    hc hec hsep hi hik hcollar (hY.of_dvd (Scales.grid_side_dvd _ _ (Nat.le_add_left ..)))
    hΩ hs' hdata (by omega) hcol
  let O := fun (i : ℕ) ↦ {b | ∀ hi : i ≤ S.k, b ∉ D.layerBonds i hi}
  have hσ := (le_div_iff₀' (by positivity : 0 < Cs / Q.Cs)).1 hcs₂
  have key := h.joinPlaquettes_of_le_siteDist hδ hSL A hJ le_rfl le_rfl
    (V₁ := Data.averages hr (U.extend V.background))
    (V₂ := Data.averages hr (U'.extend V'.background))
    (U₁ := SupportField.restrict A.sites (U.extend V.background))
    (U₂ := SupportField.restrict A.sites (U'.extend V'.background))
    ?_ ?_ hreg O ?_ (by positivity) ?_ hrQ hσ (j := j) (x := x) (μ := μ) (ν := ν) ?_ ?_ ?_
    (m := Nat.dist i₀ j - 2) (Dc := Dc) ?_
  · rw [Data.background_averages, SupportField.extend_restrict, Data.background_averages,
      SupportField.extend_restrict] at key
    refine key.trans_eq ?_
    field_simp
  · apply IsCritical.restrict_averages_of_Ω_subset (V := V) hsub hD.two_mul_L_le
      hJ.two_mul_L_le hw hA hs
    rwa [SupportField.restrict_extend]
  · apply IsCritical.restrict_averages_of_Ω_subset (V := V') hsub' hD'.two_mul_L_le
      hJ.two_mul_L_le (W'.hasCollar hD'.two_le_R₂_mul) hA hs'
    rwa [SupportField.restrict_extend]
  · intro i hi b _ hb hx₁ hx₂
    have hb' : b ∈ D.layerBonds i hi := by_contra fun h ↦ hb (fun _ ↦ h)
    exact (DomainSeq.averages_eq_of_mem_layerBonds hr hu.1.2 hu'.1.2 hΩ hs' hdata hb'
      (Scales.mem_bondsWithin.2 ⟨hx₁, hx₂⟩)).symm
  · intro i hi b hb hb' hx₁ hx₂
    rw [← mul_assoc Q.Cs, mul_div_cancel₀ _ hQ.ne']
    exact hdev' i hi b hb (Scales.mem_bondsWithin.2 ⟨hx₁, hx₂⟩) (hb' hi)
  · intro z hz
    exact mem_inter.2 ⟨(hfar z hz).mem_of_dinf_le (by omega) (mem_singleton_self z)
      (by simp), hx hz⟩
  · intro z hz
    rw [← Blocks.DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω]
    exact (DomainSeq.mem_joinSeq_Ω_iff_of_distGE hik
      ((hfar z hz).mono (by omega) Subset.rfl Subset.rfl) j).2
      ((D.toDomSeq.mem_iff z j).2 (hj z hz).1)
  · rw [Data.background_averages, SupportField.extend_restrict]
    exact hp
  · intro z hz i hi b hb hb' hx₁ hx₂ y hy
    have hnear := DomainSeq.mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq hik hb
      (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 hx₁).1, (mem_inter.1 hx₂).1⟩) (hb' hi)
    refine le_trans (add_le_add le_rfl hhalf)
      (DomainSeq.le_siteDist_joinSeq_of_collarIn hik hcol hd (hfar z hz) (hj z hz) ?_)
    rcases mem_bondEnds.1 hy with rfl | rfl
    exacts [(Scales.mem_bondsWithin.1 hnear).1, (Scales.mem_bondsWithin.1 hnear).2]

/-- The particular case of `lem:join-plaquettes` for two regular data sets. Both backgrounds have
the uniform bound `B₃ ε` by `thm:minimiser`(i), so we may take `σ = 2 B₃ ε`. The constant
`B = 20 C_c C_s` uses the straight extension estimate on the common region. -/
theorem MinimiserConstants.TwoMinimisersComparison.exists_joinPlaquettes
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hL : 28 ≤ L)
    (hrQ : 8 * Q.Cs * K.B₃ * Q.aCirc ≤ r)
    (hδ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ch in 𝓝[>] 0, ∀ ⦃C : CubeSystem⦄ ⦃H : HistoryTests C G⦄,
      H.MinimiserSetting K hr hG eMc → H.UsesAxialOrMeanTransports →
      ∀ ⦃n : ℕ⦄ (ℓ ℓ' : Label C n) ⦃Y : Finset (Site C.size)⦄, 1 ≤ n →
        (C.r n ℓ.ord_le).IsUnion Y → ℓ.toDomainSeq.CollarIn Y n (C.M * C.R n * C.L ^ n) →
        (∀ i, ℓ'.Ω i ∩ Y = ℓ.Ω i ∩ Y) → ℓ.supportPlus ⊆ ℓ'.supportPlus →
      ∀ ⦃V V' : Data G C.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ ch →
        IsRegularData H.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus V ε →
        IsRegularData H.cubeTest.hr ℓ'.toDomainSeq ℓ'.supportPlus V' ε →
        V.EqOnLayers ℓ.toDomainSeq (Y ∩ ℓ.supportPlus) V' →
      ∀ ⦃j : ℕ⦄ ⦃x : Site C.size⦄ ⦃μ ν : Fin 4⦄, plaqCorners x μ ν ⊆ Y ∩ ℓ.supportPlus →
        (∀ z ∈ plaqCorners x μ ν, j ≤ ℓ.toDomainSeq.toDomSeq.sc z ∧
          ℓ.toDomainSeq.toDomSeq.sc z ≤ j + 1 ∧ ℓ.toDomainSeq.toDomSeq.sc z < n) →
        ((C.L : ℝ) ^ j) ^ 2 * plaqDev (ℓ.backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) ≤
          twoMinimisersThreshold N →
        ((C.L : ℝ) ^ j) ^ 2 * plaqDev (ℓ'.backgroundField H.cubeTest H.𝔱 V') (x, μ, ν) ≤
          ((C.L : ℝ) ^ j) ^ 2 * plaqDev (ℓ.backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) +
            B * Real.exp (-(Q.δ₂ * C.M * C.R n) / 4) * oldLayerDecay C.L n j *
              (K.B₃ * ε + K.B₃ * ε) := by
  obtain ⟨Cs, hCs, cs, hcs, Hjoin⟩ := h.exists_joinPlaquettes_of_isMinimal
    (by omega) hrQ hδ
  have := K.B₃_pos
  have := Q.Cc_nonneg
  have hc := regAvgSmallConst_pos G hr.pos K.L_pos
  have hs := K.εStar_pos Kd eMc
  refine ⟨20 * Q.Cc * Cs, by positivity, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds K.a₁v_pos),
    eventually_const_mul_le_nhdsGT_zero (K.B₃ + K.B₃) hcs,
    eventually_const_mul_le_nhdsGT_zero (2 * (L : ℝ) ^ 2 * (K.B₃ + K.B₃))
      (lt_min hs (mul_pos zero_lt_two hc))]
    with ch ha hcs' hs' C H hS h𝔱 n ℓ ℓ' Y hn hY hcol hΩ hWW V V' ε hε hch hV hV' hVV
      j x μ ν hx hj hp
  have hsmall : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε + K.B₃ * ε)) ≤
      min (K.εStar Kd eMc) (2 * regAvgSmallConst G r C.L) := by
    rw [hS.L_eq, ← add_mul, ← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans hs'
  have hcs₁ : K.B₃ * ε + K.B₃ * ε ≤ cs := by
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans hcs'
  have he := hS.eMc_add_two_le
  have hwidth : 31 * (C.L : ℝ) ^ eMc + 2 ≤ ↑(C.M * C.R n) := by
    have h₁ : 33 * C.L ^ eMc ≤ C.M * C.R n := calc
      _ ≤ C.L ^ 2 * C.L ^ eMc := Nat.mul_le_mul_right _ (by
        have hL' : 28 ≤ C.L := hS.L_eq ▸ hL
        nlinarith)
      _ = C.L ^ (eMc + 2) := by rw [mul_comm, pow_add]
      _ ≤ C.M := Nat.pow_le_pow_right C.L_pos he
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)
    have := pow_pos C.L_pos eMc
    exact_mod_cast (show 31 * C.L ^ eMc + 2 ≤ C.M * C.R n by omega)
  have hrnd : ⌊(↑(C.M * C.R n) : ℝ) * (C.L : ℝ) ^ n⌋₊ = C.M * C.R n * C.L ^ n := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast]
  have hfar (z) (hz : z ∈ plaqCorners x μ ν) :
      DistGE (C.M * C.R n * C.L ^ n) Yᶜ {z} := by
    by_contra hnear
    obtain ⟨w, hw, hzw⟩ := exists_dinf_le_of_not_distGE hnear
    rw [dinf_comm] at hzw
    have hzn := hcol z (mem_inter.1 (hx hz)).1 (mem_siteNbhd.2 ⟨w, hw, hzw⟩)
    exact (hj z hz).2.2.not_ge (ℓ.le_sc_iff.2 (mem_sdiff.1 hzn).1)
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  obtain ⟨W', hW'⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ'
  obtain ⟨t, ht⟩ := hS.exists_ofRetained_eq h𝔱
  have hn' : n ≠ 0 := by omega
  have ha' := (hch.trans ha).trans_eq hS.a₁v_eq.symm
  have hu := ℓ.isMinimal_background hn' _ H.𝔱
    (hS.minimiserHyp_supportPlus ℓ).toMinimiserUniquenessHyp ha' hV
  have hu' := ℓ'.isMinimal_background hn' _ H.𝔱
    (hS.minimiserHyp_supportPlus ℓ').toMinimiserUniquenessHyp ha' hV'
  have hax := hS.isAxialGaugeOn_background hn' ℓ ha' hV
  have hax' := hS.isAxialGaugeOn_background hn' ℓ' ha' hV'
  have hmem := hS.background_mem_constraintSet hn' ℓ hε ha' hV
  rw [hS.cubeTest_eq] at hu hu' hax hax' hmem hV' hp ⊢
  have hD := hS.fits hS.eMc_le_eM (by decide) ℓ.toDomainSeq
  have hD' := hS.fits hS.eMc_le_eM (by decide) ℓ'.toDomainSeq
  have hg := Nat.add_le_add hS.eMc_le_mT ℓ.ord_le
  have hgY : (C.grid _ hg).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have key := Hjoin hS.isMinimalOrbit hD hD' hS.eMc_le_eM le_rfl hS.R₂_mul_M₁_le
    W W' hW hW' hWW hn ℓ.ord_le hgY hwidth (hrnd.symm ▸ hcol) hΩ t t hu hu'
    (by rw [ht]; exact hax) (by rw [ht]; exact hax') hVV (mul_nonneg K.B₃_nonneg hε) hε
    (.of_mem_regularFields (mul_nonneg K.B₃_nonneg hε) hmem.1 _) hV' hsmall hcs₁
    (hx.trans inter_subset_right) (by rw [hrnd]; exact hfar)
    (fun z hz ↦ ⟨(hj z hz).1, (hj z hz).2.1⟩) hp
  have hjn := hj x (mem_plaqCorners_self x μ ν)
  rw [Nat.dist_eq_sub_of_le_right (hjn.1.trans hjn.2.2.le), Nat.cast_mul,
    show -(Q.δ₂ / 4 * ((C.M : ℝ) * C.R n)) = -(Q.δ₂ * C.M * C.R n) / 4 by ring] at key
  exact key

end CoreLean.WilsonLoop
