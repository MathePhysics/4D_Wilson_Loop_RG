module

public import CoreLean.WalkSmall
public import CoreLean.WalkBlockDirichlet
public import CoreLean.WilsonLoop.Core.DataShellGeometry
public import CoreLean.WilsonLoop.Core.LocalCubeShift
public import CoreLean.WilsonLoop.Core.SummationNumbers
public import CoreLean.WilsonLoop.Core.TwoRunAverages
public import CoreLean.WilsonLoop.Core.TwoRunSequence
import CoreLean.WilsonLoop.Core.GridCentresTorus
import CoreLean.WilsonLoop.Core.LocalShiftUniv
import CoreLean.WilsonLoop.Core.ScalarDefect

/-!
# Shared layers and retained data of two local sequences

## Main statements

* `DomainSeq.cubeSpec_shift_Γ` identifies the shared layers and `dataSites_filter_eq`
  identifies the retained data on them.
* `data_defect_sum_le_sites` gives the two kernel sums with the coefficient
  `dataDefectConstant` and the site spacing to the power `-4`.
* `DomainSeq.exists_isLocalShift_shift` identifies run B's sequence of domains with the local
  shift of run A's.
* `ScalarGalerkinBound` specifies the scalar estimate on the retained blocks.

## Implementation notes

The local sequence is extended to the whole torus at index zero. The Dirichlet
cut for A is the first positive domain of B, as required by [WL] `eq:shared-shells`.

## References

* Supplement `def:two-local-sequences`, `prop:data-operators`(i), (iii).
* Core `def:walk-cubes`, `thm:walks`, [WL] `eq:shared-shells`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices WalkLocal MultiscaleAverages SequenceOperators
  SmallFieldBlocks SFBounds Real

section Shared

variable {S : Scales} {d R : ℕ} [NeZero R] {hd : d ≤ S.mT} (D : DomainSeq S d hd R)

/-- Under refinement the union of the closed cells of a domain is unchanged
(Supplement `def:equal-data`, [WL] `eq:shared-shells`). -/
theorem DomainSeq.shift_toSeqDom_Ω_succ (n : ℕ) :
    (D.shift S.isShift_succ).toSeqDom.Ω (n + 1) = D.toSeqDom.Ω n := by
  rw [toSeqDom_Ω, toSeqDom_Ω, (D.isShift_shift S.isShift_succ).Ω_succ]
  by_cases hn : n ≤ S.k
  · have h := Nat.add_le_add hd hn
    have h' : d + n + 1 ≤ S.succ.mT + S.succ.k := by
      change _ ≤ S.mT + (S.k + 1)
      omega
    have g := S.isShift_succ.isLift_grid h h' rfl
    have hsp : sp S.succ.L S.succ.k (d + n + 1) = sp S.L S.k (d + n) := by
      rw [Scales.sp_eq_spacing, Scales.sp_eq_spacing, S.isShift_succ.spacing_succ]
    have hc (i : (S.grid _ h).Idx) :
        S.succ.emb ((S.succ.grid _ h').centre (g.cubeEquiv i)) =
          S.emb ((S.grid _ h).centre i) := by
      funext ν
      have ht : (((i ν).val : ℤ) : ZMod (S.grid _ h).num) = i ν := by simp
      have ht' : (((i ν).val : ℤ) : ZMod (S.succ.grid _ h').num) = g.cubeEquiv i ν := by
        rw [g.cubeEquiv_apply, ← Site.val_cast_apply g.num_eq.symm i ν]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [Scales.emb_grid_centre_apply h' _ _ ht', Scales.emb_grid_centre_apply h _ _ ht, hsp]
      rfl
    rw [Scales.toTorus_eq_biUnion_cell h' (g.isUnion_blockPreimage (D.isUnion n hn)),
      g.inner_blockPreimage, Scales.toTorus_eq_biUnion_cell h (D.isUnion n hn), hsp]
    apply Set.ext
    intro x
    erw [Set.mem_iUnion₂, Set.mem_iUnion₂]
    simp only [exists_prop, Finset.mem_map, Equiv.toEmbedding_apply,
      exists_exists_and_eq_and, hc]
    rfl
  · rw [D.Ω_eq_empty n (by omega), blockPreimage_empty, Scales.toTorus_empty,
      Scales.toTorus_empty]
    rfl

/-- Run B of Supplement `def:equal-data` is the local shift of run A's sequence whose extra shell is
empty (`def:two-local-sequences`(i)). This connects the sequences of domains of the two runs with
the statements for local shifts. -/
theorem DomainSeq.exists_isLocalShift_shift :
    ∃ t : D.toSeqDom.IsLocalShift, t.E = Set.univ ∧
      t.fine = (D.shift S.isShift_succ).toSeqDom := by
  obtain ⟨t, ht⟩ := D.toSeqDom.exists_isLocalShift_univ
  refine ⟨t, ht, (SeqDom.mk.injEq ..).mpr ⟨rfl, rfl, rfl, rfl, rfl, heq_of_eq ?_⟩⟩
  funext n
  match n with
  | 0 => exact ((D.shift S.isShift_succ).toSeqDom.Ω_zero).symm
  | 1 => exact ht.trans ((D.shift_toSeqDom_Ω_succ 0).trans D.toSeqDom.Ω_zero).symm
  | n + 2 => exact (D.shift_toSeqDom_Ω_succ (n + 1)).symm

variable {e m j : ℕ} (r : ℕ) (hme : m + 1 ≤ e) (hed : e + 1 ≤ d)
  (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

local notation "LA" => cubeSpec D.toSeqDom e m r hme hed j hj c
local notation "LB" => cubeSpec (DomainSeq.toSeqDom (DomainSeq.shift S.isShift_succ D))
  e m r hme hed (j + 1) (Nat.succ_le_succ hj) c

/-- The grid sides and targets in Core `def:walk-cubes` coincide at every shared
scale, including the target at zero before extension to the torus. -/
theorem DomainSeq.cubeSpec_shift (n : ℕ) :
    (LB).sl (n + 1) = (LA).sl n ∧ (LB).tgt (n + 1) = (LA).tgt n := by
  -- Grid sides and radii depend only on the scales. The two intersections use the domains.
  obtain ⟨s, -⟩ := D.toSeqDom.exists_isLocalShift_univ
  refine ⟨s.cubeSpec_sl_succ r hme hed hj c n, ?_⟩
  have hρ (i : ℕ) : (LB).ρ (i + 1) = (LA).ρ i := s.cubeSpec_ρ_succ r hme hed hj c i
  have hρ₁ : (LB).ρ1 = (LA).ρ1 := by
    change (4 + r : ℝ) * (((S.L ^ d : ℕ) : ℝ) * sp S.L (S.k + 1) (j + 1)) = _
    rw [show sp S.L (S.k + 1) (j + 1) = sp S.L S.k j from D.toSeqDom.sp_shift j]
    rfl
  rw [LocalSpec.tgt, LocalSpec.tgt, show (LB).j = j + 1 from rfl, show (LA).j = j from rfl,
    hρ n, hρ j, hρ₁, D.shift_toSeqDom_Ω_succ j, D.shift_toSeqDom_Ω_succ (j + 1)]
  simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  rfl

/-- [WL] `eq:shared-shells` for the finite-site shift. The domain at index zero
on A's side is the cell union within its target. -/
theorem DomainSeq.cubeSpec_shift_Ω (n : ℕ) :
    (LB).Ωl (n + 1) = cellUnion ((LA).sl n) ((LA).tgt n) := by
  obtain ⟨hs, ht⟩ := D.cubeSpec_shift r hme hed hj c n
  rw [LocalSpec.Ωl_of_ne _ (Nat.succ_ne_zero _), hs, ht]
  rfl

/-- The shared layers of Supplement `def:two-local-sequences`(i), with the
Dirichlet cut on A at index zero. -/
theorem DomainSeq.cubeSpec_shift_Γ (n : ℕ) :
    (LB).toSeqDom.Γ (n + 1) = (LA).toSeqDom.Γ n ∩ (LB).Ωl 1 := by
  have hΩ (i : ℕ) : (LB).toSeqDom.Ω (i + 1 + 1) = (LA).toSeqDom.Ω (i + 1) :=
    (D.cubeSpec_shift_Ω r hme hed hj c (i + 1)).trans
      ((LA).Ωl_of_ne (Nat.succ_ne_zero i)).symm
  have ht : (LB).toSeqDom.TL (n + 1) = (LA).toSeqDom.TL n :=
    congrArg (Lat (ellT S.L S.mT)) (D.toSeqDom.sp_shift n)
  rw [SeqDom.Γ, SeqDom.Γ, ht, hΩ n]
  cases n with
  | zero =>
    rw [SeqDom.Ω_zero]
    ext x
    exact ⟨fun h ↦ ⟨⟨⟨Set.mem_univ _, h.1.2⟩, h.2⟩, h.1.1⟩,
      fun h ↦ ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩
  | succ i =>
    rw [hΩ i]
    exact (Set.inter_eq_left.mpr fun x hx ↦ (LB).toSeqDom.Ω_anti
      (Nat.succ_pos (i + 1)) ((hΩ i).symm ▸ hx.1.1)).symm

/-- Run B's local sequence at a cube of Supplement `def:two-local-sequences`, formed with the
sequence of domains of `def:equal-data`, is the one of the shifted local sequence of run A. Only
the domains of run A at positive scales enter, so `s` may be any local shift of run A. -/
theorem DomainSeq.cubeShift_fine_eq (s : D.toSeqDom.IsLocalShift) (hj₀ : 0 < j) :
    (s.cubeShift r hme hed hj c hj₀).fine = (LB).toSeqDom := by
  refine (SeqDom.mk.injEq ..).mpr ⟨rfl, rfl, rfl, rfl, rfl, heq_of_eq ?_⟩
  funext n
  match n with
  | 0 => exact (LB).toSeqDom.Ω_zero.symm
  | 1 =>
    refine Eq.trans ?_ (D.cubeSpec_shift_Ω r hme hed hj c 0).symm
    have ht := (LocalSpec.tgt_lt (n := 1) (cubeSpec s.fine e m r hme hed (j + 1)
      (Nat.succ_le_succ hj) c) (Nat.succ_lt_succ hj₀)).trans ((congrArg (Metric.closedBall c)
        (s.cubeSpec_ρ_succ r hme hed hj c 0)).trans (LA).tgt_zero_eq_closedBall.symm)
    exact (LocalSpec.Ωl_of_ne _ one_ne_zero).trans
      (congrArg₂ cellUnion (s.cubeSpec_sl_succ r hme hed hj c 0) ht)
  | n + 2 =>
    exact ((LA).Ωl_of_ne (Nat.succ_ne_zero n)).trans
      (D.cubeSpec_shift_Ω r hme hed hj c (n + 1)).symm

end Shared

open Classical in
/-- Torus coordinates of the retained data in Supplement `def:two-local-sequences`. -/
@[expose] noncomputable def dataSites (A : SeqDom) (D : Set (Site (SequenceAverages.N0 A))) :=
  (BD A D).image A.ef

/-- A cut containing the first domain retains exactly the determining points
inside it (Supplement `def:two-local-sequences`). -/
theorem mem_dataSites_iff {A : SeqDom} {Ω : Set (Tor (ellT A.L A.mT))}
    (hΩ : A.Ω 1 ⊆ Ω) {x : Tor (ellT A.L A.mT)} :
    x ∈ dataSites A (A.ef ⁻¹' Ω) ↔ x ∈ A.toContSeq.BF ∧ x ∈ Ω := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd, hb⟩ := (mem_BD A).mp hy
    have h := mem_blk_bc A y
    rw [bc_of_detB A hd] at h
    exact ⟨(A.mem_detB_iff y).mp hd, hb y h⟩
  rintro ⟨hx, ho⟩
  rw [← A.image_detB] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨y, (mem_BD A).mpr ⟨hy, ?_⟩, rfl⟩
  intro z hz
  rcases Nat.eq_zero_or_pos (A.toDomSeq.sc y) with h | h
  · have he : Blocks.cen A.L (A.toDomSeq.sc y) z = y := (Finset.mem_filter.mp hz).2
    rw [h, cen_zero] at he
    exact he.symm ▸ ho
  exact hΩ (A.mem_toDomSeq_Ω.mp ((A.toDomSeq.mem_iff z 1).mpr
    (h.trans_eq (sc_of_mem_blk A hy hz).symm)))

open Classical in
/-- In Supplement `prop:data-operators`(ii) run B's data on the first domain
are precisely A's retained data. -/
theorem dataSites_filter_eq {S : Scales} {d R : ℕ} [NeZero R] {hd : d ≤ S.mT}
    {D : DomainSeq S d hd R} (A : LocalSpec D.toSeqDom)
    (B : LocalSpec (D.shift S.isShift_succ).toSeqDom)
    (hΓ : ∀ n, B.toSeqDom.Γ (n + 1) = A.toSeqDom.Γ n ∩ B.Ωl 1)
    (hA : A.Ωl 1 ⊆ B.Ωl 1) (hB : B.Ωl 1 ⊆ B.tgt 0) :
    (dataSites B.toSeqDom (B.toSeqDom.ef ⁻¹' B.tgt 0)).filter (· ∈ B.Ωl 1) =
      dataSites A.toSeqDom (A.toSeqDom.ef ⁻¹' B.Ωl 1) := by
  ext x
  refine (Finset.mem_filter.trans ?_).trans
    (mem_dataSites_iff (A := A.toSeqDom) hA (x := x)).symm
  rw [mem_dataSites_iff (A := B.toSeqDom) hB]
  refine (and_congr (and_congr B.toSeqDom.mem_BF Iff.rfl) Iff.rfl).trans
    (Iff.trans ?_ (and_congr A.toSeqDom.mem_BF Iff.rfl).symm)
  constructor
  · rintro ⟨⟨⟨_ | n, hn, hx⟩, -⟩, ho⟩
    · exact (hx.2 ho).elim
    rw [hΓ n] at hx
    exact ⟨⟨n, Nat.le_of_succ_le_succ hn, hx.1⟩, ho⟩
  rintro ⟨⟨n, hn, hx⟩, ho⟩
  exact ⟨⟨⟨n + 1, Nat.succ_le_succ hn, (hΓ n).symm ▸ ⟨hx, ho⟩⟩, hB ho⟩, ho⟩

/-- Supplement `eq:data-defect-core`. The two contributions to `C_C(β)` come
from the shared and extra data, respectively. -/
@[expose] noncomputable def dataDefectConstant (L N : ℕ) (δ β B F : ℝ) : ℝ :=
  (L : ℝ) ^ (3 * β + 6) * summationC1 L (1 / 3) (δ / 9) ^ 2 * B ^ 2 *
    (8 * N * (L : ℝ) ^ 6 * summationC1 L (1 / 3) (δ / 3) * B * F) +
  4 * (L : ℝ) ^ 10 * summationC1 L (1 / 3) δ * summationC1 L (1 / 3) (δ / 3) ^ 2 * B ^ 4

/-- Positivity of the coefficient in Supplement `eq:data-defect-core`. -/
theorem dataDefectConstant_pos {L N : ℕ} (hL : 1 ≤ L) {δ β B F : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) (hF : 0 < F) : 0 < dataDefectConstant L N δ β B F := by
  have hL₀ : 0 < L := hL
  have hc₁ := summationC1_pos hL (α := 1 / 3) (δ := δ) (by positivity)
  have hc₃ := summationC1_pos hL (α := 1 / 3) (δ := δ / 3) (by positivity)
  unfold dataDefectConstant
  positivity

open Classical in
/-- Supplement `prop:data-operators`(iii), the two kernel sums at site coordinates.
The extra sites are exactly the difference of the two sets of data. -/
theorem data_defect_sum_le_sites (A : SeqDom) (Ω : Set (Tor (ellT A.L A.mT)))
    (hsep : ∀ w ∉ Ω, ∀ y ∈ A.Ω 1, A.toContSeq.RM * sp A.L A.k 0 < dist y w)
    {δ β B F : ℝ} {N : ℕ} [NeZero N] (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (hβ : 0 < β) (hβ' : β < 1) (hB : 0 < B) (hF : 0 < F)
    (hr : A.toContSeq.r1 (1 / 3) (δ / 81) ≤ A.toContSeq.RM)
    (hw : 2 ^ 10 * log A.L ≤ δ * A.toContSeq.RM)
    {a b : Finset (Tor (ellT A.L A.mT))}
    (ha : ∀ x ∈ a, x ∈ A.toContSeq.BF ∧ x ∈ Ω)
    (hb : ∀ x ∈ b, x ∈ T A.L (A.k + 1) A.mT 0)
    (hab : b.filter (· ∈ Ω) = a)
    {y z : Site (SequenceAverages.N0 A)} (hy : A.ef y ∈ a) (hz : A.ef z ∈ a)
    {G E H Δ K C P : Tor (ellT A.L A.mT) → Tor (ellT A.L A.mT) → ℝ}
    (bounds : DataShell.KernelBounds A.toContSeq.dd (A.dataIndex Ω) (A.dataScaleSq Ω)
      A.L δ β B N F a b (b \ a) (A.ef y) (A.ef z) G E H Δ K C P) :
    (∑ x ∈ a, ∑ u ∈ a, C (A.ef y) x * Δ x u * P u (A.ef z)) +
      ∑ w ∈ b \ a, ∑ u ∈ a, C (A.ef y) w * K w u * P u (A.ef z) ≤
      dataDefectConstant A.L N δ β B F *
        (A.L : ℝ) ^ (-β * (min (A.toDomSeq.sc y) (A.toDomSeq.sc z) : ℕ)) /
        sp A.L A.k (A.toDomSeq.sc y) ^ 4 * exp (-(δ / 27 * A.dF y z)) := by
  have sub : a ⊆ b := hab ▸ Finset.filter_subset _ _
  have extra (x) (hx : x ∈ b \ a) : x ∈ T A.L (A.k + 1) A.mT 0 ∧ x ∉ Ω := by
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hx
    exact ⟨hb x h, fun ho ↦ h' (hab ▸ Finset.mem_filter.mpr ⟨h, ho⟩)⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have h := A.data_defect_sum_le Ω hsep hδ.1 hδ.2 hβ.le hβ'.le hB.le hF.le hN hr hw
    ha extra (Finset.union_sdiff_of_subset sub).symm hy hz le_rfl le_rfl le_rfl bounds
  have scale : A.dataScaleSq Ω (A.ef y) ^ 2 = sp A.L A.k (A.toDomSeq.sc y) ^ 4 := by
    rw [SeqDom.dataScaleSq, A.dataIndex_of_mem Ω (ha _ hy).2, A.scale_ef, Int.cast_natCast,
      Real.rpow_natCast, ← pow_mul]
    simp only [sp, pow_zero, one_mul]
  rw [scale, A.dataIndex_of_mem Ω (ha _ hy).2, A.dataIndex_of_mem Ω (ha _ hz).2,
    A.scale_ef, A.scale_ef, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_min,
    div_mul_eq_mul_div] at h
  exact h

/-- The scalar Galerkin estimate of Supplement `prop:data-operators`(i) on the
retained blocks, with the coefficient and rate specified in advance. -/
@[expose] def ScalarGalerkinBound {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {S : Scales} {d R : ℕ} [NeZero R] {hd : d ≤ S.mT} {D : DomainSeq S d hd R}
    (A : LocalSpec D.toSeqDom) (B : LocalSpec (D.shift S.isShift_succ).toSeqDom)
    (DA : Set (Site (SequenceAverages.N0 A.toSeqDom)))
    (DB : Set (Site (SequenceAverages.N0 B.toSeqDom)))
    (U : Config N (SequenceAverages.N0 B.toSeqDom))
    (V : Config N (SequenceAverages.N0 A.toSeqDom)) (δ β F : ℝ) : Prop :=
  ∀ y ∈ BD A.toSeqDom DA,
    ∀ w ∈ BD B.toSeqDom DB, ∀ g : Form0 N (SequenceAverages.N0 B.toSeqDom),
      Function.support g ⊆ ↑(Blk B.toSeqDom.toDomSeq (B.toSeqDom.toDomSeq.sc w) w) →
      ∀ x ∈ Blk A.toSeqDom.toDomSeq (A.toSeqDom.toDomSeq.sc y) y,
        ‖firstQp U (Gp B.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val) U 1 DB g) x -
          Gp A.toSeqDom hG (fun _ ↦ True) (fun W ↦ LogM W.val) V 1 DA
            (DA.indicator (firstQp U g)) x‖ ≤
        F * (S.L : ℝ) ^ (-β * A.toSeqDom.toDomSeq.sc y) *
          sp S.L S.k (A.toSeqDom.toDomSeq.sc y) ^ 2 *
          exp (-(δ / 3 * A.toSeqDom.toContSeq.dd (A.toSeqDom.ef y) (B.toSeqDom.ef w))) *
          ‖g‖

end CoreLean.WilsonLoop
