module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Core.HistoryBackgroundLayers
public import CoreLean.WilsonLoop.Core.JoinPlaquettes
public import CoreLean.WilsonLoop.Core.JoinSequenceData
public import CoreLean.WilsonLoop.Core.JoinSequenceSupport
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.OperationPlaquetteLayers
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
* `MinimiserConstants.TwoMinimisersComparison.exists_joinPlaquettes` compares the two
  backgrounds on this region when both data are regular.

## Implementation notes

For the top layer we use `dinf_div_pow_add_le_siteDist`. The auxiliary sequence has block size
`L M_c`, so that the factor `1 - L⁻¹` in this estimate still gives at least `27 M_c` per layer.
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
  obtain ⟨Cs, hCs, cs, hcs, hdev⟩ := DomainSeq.exists_bondDeviation_averages_joinSeq_le hr hG
  have hCs₀ := zero_lt_one.trans_le hCs
  have hB := K.B₃_pos
  have hQ := Q.Cs_pos
  have hroom : 0 < 4 * K.B₃ * Q.aCirc := by have := Q.aCirc_pos; positivity
  refine ⟨20 * Q.Cc * Cs, by have := Q.Cc_nonneg; positivity, ?_⟩
  -- The two occurrences of C_s are chosen independently. Express the deviation
  -- C_s (2 B₃ ε) in units of Q.Cs for the comparison.
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds K.a₁v_pos),
    eventually_const_mul_le_nhdsGT_zero K.B₃ hcs,
    eventually_const_mul_le_nhdsGT_zero ((L : ℝ) ^ 2 * K.B₃)
      (regAvgSmallConst_pos G hr.pos K.L_pos),
    eventually_const_mul_le_nhdsGT_zero (2 * ((L : ℝ) ^ 2 * K.B₃)) (K.εStar_pos Kd eMc),
    eventually_const_mul_le_nhdsGT_zero (Cs / Q.Cs * (K.B₃ + K.B₃)) hroom]
    with ch ha hcs' hc₂ hstar hs C H hS h𝔱 n ℓ ℓ' Y hn hY hcol hΩ hWW V V' ε hε hch hV hV' hVV
      j x μ ν hx hj hp
  have hα := mul_nonneg K.B₃_nonneg hε
  have hαc := (mul_le_mul_of_nonneg_left hch K.B₃_nonneg).trans hcs'
  have hsmall : Cs / Q.Cs * (K.B₃ * ε + K.B₃ * ε) ≤ 4 * K.B₃ * Q.aCirc := by
    rw [← add_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans hs
  have hc : (C.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r C.L := by
    rw [hS.L_eq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans hc₂
  have hεs : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ K.εStar Kd eMc := by
    rw [hS.L_eq, ← mul_assoc _ K.B₃, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hch (by positivity)).trans hstar
  -- The common sequence J and its support W.
  have he := hS.eMc_add_two_le
  have he' : eMc + 1 ≤ C.eM := by omega
  have hm := he'.trans C.eM_le_mT
  have hR : 27 * C.L ^ (eMc + 1) ≤ 27 * C.L ^ C.eM :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos he')
  have htop : ℓ.toDomainSeq.Ω (n + 1) = ∅ := ℓ.Ω_of_lt _ n.lt_succ_self
  have hK : ℓ.toDomainSeq.JoinCollar (eMc + 1) K.M₁ Y n := by
    rw [DomainSeq.JoinCollar, htop, inter_empty]
    exact fun _ _ _ hz ↦ (notMem_empty _ hz).elim
  let J := ℓ.toDomainSeq.joinSeq (eMc + 1) K.M₁ Y n hm he' hR hn hK
  have hJ : K.Fits J := hS.fits (Nat.le_succ _) (by decide) J
  have hM : K.R₂ * K.M₁ ≤ C.L ^ (eMc + 1) :=
    hS.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _))
  have hM₁ := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hM
  have hd := CubeSystem.join_depth_le (hS.L_eq ▸ hL) he hM₁ n
  have hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ (eMc + 1) := by
    rw [hS.L_eq]; exact hS.L_eq ▸ hM
  have hg : eMc + 1 + 1 ≤ C.mT + C.k := by have := C.eM_le_mT; omega
  have hgY : (C.grid _ hg).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  obtain ⟨W₀, hW₀⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  let W : J.Support K.eM₁ hS.eM₁_le K.R₂ :=
    W₀.joinInter ℓ.ord_le hgY (hJ.eM₁_le.trans (Nat.le_succ _)) K.M₁_pos hR₂
  have hw : W.sites = Y ∩ ℓ.supportPlus := congrArg (Y ∩ ·) hW₀
  have hw₁ : W.sites ⊆ ℓ.supportPlus := hw.le.trans inter_subset_right
  have hW := W.hasCollar hJ.two_le_R₂_mul
  have hsub (i) : J.Ω i ⊆ ℓ.Ω i := DomainSeq.joinSeq_Ω_subset i
  have hsub' (i) : J.Ω i ⊆ ℓ'.Ω i :=
    DomainSeq.joinSeq_Ω_subset_of_inter_eq (D' := ℓ'.toDomainSeq) (hΩ i)
  have hcrit := hS.isCritical_restrict_backgroundField hn hε (hch.trans ha) hV hJ hsub hW hw₁
  have hcrit' := hS.isCritical_restrict_backgroundField hn hε (hch.trans ha) hV' hJ hsub' hW
    (hw₁.trans hWW)
  -- On each original support the background is the axial minimiser.
  have axial {ℓ₁ : Label C n} {v : Data G C.toScales}
      (hv : IsRegularData H.cubeTest.hr ℓ₁.toDomainSeq ℓ₁.supportPlus v ε) :
      ℓ₁.background H.cubeTest H.𝔱 v ∈
        constraintSet hr ℓ₁.toDomainSeq ℓ₁.supportPlus hG (K.B₃ * ε) v ∧
      ℓ₁.toDomainSeq.IsAxialGaugeOn ℓ₁.supportPlus H.𝔱 hr v (ℓ₁.background H.cubeTest H.𝔱 v) := by
    have hm := (hS.minimiserHyp_supportPlus ℓ₁).toMinimiserUniquenessHyp
    rw [Label.background_of_ord_ne_zero _ _ (by omega : n ≠ 0), hm.measurableAxialMinimiser_eq]
    rw [hS.cubeTest_eq] at hm hv ⊢
    exact ⟨hm.axialMinimiser_mem_constraintSet H.𝔱 hε (hch.trans ha) hv,
      hm.isAxialGaugeOn_axialMinimiser H.𝔱 (hv.mono (hch.trans ha))⟩
  obtain ⟨hu, hax⟩ := axial hV
  obtain ⟨hu', hax'⟩ := axial hV'
  have hreg := (isRegularData_averages_extend_of_mem_regularFields hr J hJ.two_mul_L_le hW
    ℓ.toDomainSeq hsub hw₁ hG hα hc hu.1 V.background).mono hεs
  -- On the original layer bonds the averages agree. On the remaining bonds use
  -- cor:axial-straight in the collar of Y.
  have hdata (i) (hi : i ≤ C.k) (b) (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
      (hbW : b ∈ C.bondsWithin i hi (Y ∩ ℓ.supportPlus)) : V i b.1 b.2 = V' i b.1 b.2 := by
    obtain ⟨hx, hy⟩ := Scales.mem_bondsWithin.1 hbW
    exact hVV.layer i hi b hb hx hy
  have hs' : Y ∩ ℓ.supportPlus ⊆ ℓ'.supportPlus := inter_subset_right.trans hWW
  have h₁ : ℓ.toDomainSeq.Ω 1 ⊆ ℓ.supportPlus :=
    (ℓ.Ω_one_subset_support hn).trans ℓ.support_subset_supportPlus
  obtain ⟨t, ht⟩ := hS.exists_ofRetained_eq h𝔱
  have hdev' := hdev t t ℓ.toDomainSeq ℓ'.toDomainSeq h₁ hα hαc hα hαc
    _ hu (by rw [ht]; exact hax) _ hu' (by rw [ht]; exact hax')
    hm he' hR hn ℓ.ord_le hK (hY.of_dvd (C.cells_side_dvd_r ℓ.ord_le))
    hΩ hs' hdata (d := C.M * C.R n * C.L ^ n) (by omega) hcol
  have hfar (z) (hz : z ∈ plaqCorners x μ ν) :
      DistGE (C.M * C.R n * C.L ^ n) Yᶜ {z} := by
    intro w hw z' hz'
    rw [mem_singleton] at hz'
    subst z'
    by_contra! hnear
    rw [dinf_comm] at hnear
    have hzn := hcol z (mem_inter.1 (hx hz)).1 (mem_siteNbhd.2 ⟨w, hw, by omega⟩)
    exact (hj z hz).2.2.not_ge (ℓ.le_sc_iff.2 (mem_sdiff.1 hzn).1)
  let O := fun (i : ℕ) ↦ {b | ∀ hi : i ≤ C.k, b ∉ ℓ.toDomainSeq.layerBonds i hi}
  have key := h.joinPlaquettes_of_le_siteDist hδ hS.L_eq W hJ (Nat.le_succ _) le_rfl
    hcrit hcrit' hreg O ?_ (by positivity) ?_ hrQ hsmall (j := j) (hx.trans hw.ge)
    ?_ ?_ (m := n - j - 2) (Dc := ↑(C.M * C.R n)) ?_
  · rw [Data.background_averages, SupportField.extend_restrict, Data.background_averages,
      SupportField.extend_restrict] at key
    refine key.trans_eq (congrArg (fun a : ℝ ↦ ((C.L : ℝ) ^ j) ^ 2 *
      plaqDev (ℓ.backgroundField H.cubeTest H.𝔱 V) (x, μ, ν) + a) ?_)
    rw [Nat.cast_mul, show -(Q.δ₂ / 4 * ((C.M : ℝ) * C.R n)) =
      -(Q.δ₂ * C.M * C.R n) / 4 by ring, oldLayerDecay]
    field_simp
  · intro i hi b _ hb hx₁ hx₂
    have hb' : b ∈ ℓ.toDomainSeq.layerBonds i hi :=
      by_contra fun h ↦ hb (fun _ ↦ h)
    exact (DomainSeq.averages_eq_of_mem_layerBonds hr hu.2 hu'.2 hΩ hs' hdata hb'
      (Scales.mem_bondsWithin.2 ⟨hw.le hx₁, hw.le hx₂⟩)).symm
  · intro i hi b hb hb' hx₁ hx₂
    rw [← mul_assoc Q.Cs, mul_div_cancel₀ _ hQ.ne']
    exact hdev' i hi b hb (Scales.mem_bondsWithin.2 ⟨hw.le hx₁, hw.le hx₂⟩) (hb' hi)
  · intro z hz
    rw [← Blocks.DomSeq.mem_iff, DomainSeq.mem_toDomSeq_Ω]
    exact (DomainSeq.mem_joinSeq_Ω_iff_of_distGE ℓ.ord_le
      ((hfar z hz).mono (by omega) Subset.rfl Subset.rfl) j).2 (ℓ.le_sc_iff.1 (hj z hz).1)
  · rw [Data.background_averages, SupportField.extend_restrict]
    exact hp
  · intro z hz i hi b hb hb' hx₁ hx₂ y hy
    have hnear := DomainSeq.mem_bondsWithin_siteNbhd_of_notMem_layerBonds_joinSeq ℓ.ord_le hb
      (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 (hw.le hx₁)).1, (mem_inter.1 (hw.le hx₂)).1⟩)
      (hb' hi)
    refine DomainSeq.le_siteDist_joinSeq ℓ.ord_le htop hcol hd (hfar z hz) (hj z hz).2.1 ?_
    rcases mem_bondEnds.1 hy with rfl | rfl
    exacts [(Scales.mem_bondsWithin.1 hnear).1, (Scales.mem_bondsWithin.1 hnear).2]

end CoreLean.WilsonLoop
