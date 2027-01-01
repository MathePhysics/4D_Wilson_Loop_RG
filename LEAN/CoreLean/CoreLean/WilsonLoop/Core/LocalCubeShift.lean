module

public import CoreLean.WalkSmall
public import CoreLean.WilsonLoop.Core.TwoLocalSequences
import CoreLean.LayerBonds
import CoreLean.WalkCubeOps

/-!
# Local sequences of a shared cube

## Main definitions and statements

* `IsLocalShift.cubeShift` shifts the local sequence at any centre and enlargement.
  Its fine sequence is the local sequence of the same cube in run B.
* `cubeSpec_ρ_zero_le` bounds the Dirichlet radius by `(b + 6) M a_j`.
* `cubeSpec_ρ_one_add` is the gap `2 L ^ e a₀` between the first two radii.
* `IsLocalShift.cubeShift_sc_le` bounds the layer index in run B by `j + 2`.
* `IsLocalShift.cubeShift_margin` and `IsLocalShift.cubeShift_margin_coarse` place
  the ten-spacing neighbourhood of the first domain of run B inside the
  enlargement of order `b + 9` on the sites of each run.

## Implementation notes and references

The last possible layers have indices `j + 1` in A and `j + 2` in B. Their spacings
agree, and ten such spacings fit in four grid sides. All distances are on the torus.

Core `def:walk-cubes`, `eq:local-sequence`, Supplement `def:two-local-sequences`,
`prop:scalar-defect`, `prop:form-defect`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices WalkLocal

namespace WalkLocal

variable {S : SeqDom}

/-- At scale zero the target of Core `def:walk-cubes`(ii) is a closed ball,
including when the cube itself is at scale zero. -/
theorem LocalSpec.tgt_zero_eq_closedBall (D : LocalSpec S) :
    D.tgt 0 = Metric.closedBall D.c (D.ρ 0) := by
  rcases Nat.eq_zero_or_pos D.j with hj | hj
  · simpa only [hj, S.Ω_zero, Set.inter_univ] using D.tgt_eq
  · exact D.tgt_lt hj

/-- Up to the scale of the cube the target of Core `def:walk-cubes`(ii) lies in the ball of its
index. -/
theorem LocalSpec.tgt_subset_closedBall (D : LocalSpec S) {n : ℕ} (hn : n ≤ D.j) :
    D.tgt n ⊆ Metric.closedBall D.c (D.ρ n) := by
  rcases hn.lt_or_eq with h | rfl
  · exact (D.tgt_lt h).subset
  · exact D.tgt_eq.subset.trans Set.inter_subset_left

/-- No site of the local sequence in Core `def:walk-cubes`(ii) has an index
above the last possible layer `j + 1`. -/
theorem LocalSpec.sc_le_succ (D : LocalSpec S) (x : Site (SequenceAverages.N0 D.toSeqDom)) :
    D.toSeqDom.toDomSeq.sc x ≤ D.j + 1 := by
  by_contra! h
  have ht := D.Ωl_subset_tgt (by omega : D.toSeqDom.toDomSeq.sc x ≠ 0) (D.toSeqDom.ef_mem_sc x)
  rw [D.tgt_gt h] at ht
  exact ht

variable (S : SeqDom) {e m b : ℕ} (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM)
  {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

/-- Core `eq:local-sequence`. The shell widths add at most one grid side to
the radius, for any centre and any enlargement. -/
theorem cubeSpec_ρ_zero_le :
    (cubeSpec S e m b hme heM j hj c).ρ 0 ≤ ((b : ℝ) + 6) * sM S j := by
  have hsum : ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i ≤ sp S.L S.k j / 2 := sum_sp_le S j
  have hp : ((S.L ^ e : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right S.Lpos (Nat.le_of_succ_le heM)
  have hwidth : 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 j, sp S.L S.k i ≤ sM S j := by
    calc
      _ ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * (sp S.L S.k j / 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k j := by ring
      _ ≤ sM S j := mul_le_mul_of_nonneg_right hp (Lattices.sp_pos S.Lpos _).le
  simp only [cubeSpec]
  linarith

/-- Core `eq:local-sequence`. The ball of index zero is wider than that of index one by `2 L ^ e`
fine spacings. -/
theorem cubeSpec_ρ_one_add (hj₀ : 0 < j) :
    (cubeSpec S e m b hme heM j hj c).ρ 1 + 2 * (S.L : ℝ) ^ e * sp S.L S.k 0 =
      (cubeSpec S e m b hme heM j hj c).ρ 0 := by
  simp only [cubeSpec]
  rw [Finset.sum_eq_sum_Ico_succ_bot hj₀]
  push_cast
  ring

end WalkLocal

namespace Lattices.SeqDom.IsLocalShift

section

variable {S : SeqDom} (s : S.IsLocalShift) {e m' : ℕ} (r : ℕ) (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k) (c : Tor (ellT S.L S.mT))

local notation "LA" => cubeSpec S e m' r hme heM j hj c
local notation "LB" => cubeSpec s.fine e m' r hme heM (j + 1) (Nat.succ_le_succ hj) c

/-- The radii at corresponding indices agree (Core `eq:local-sequence`). -/
theorem cubeSpec_ρ_succ (n : ℕ) : (LB).ρ (n + 1) = (LA).ρ n := by
  simp only [cubeSpec, sM, ← Finset.sum_Ico_add' _ n j 1, S.sp_shift]

/-- The grid sides of the local sequences agree (Supplement `def:two-local-sequences`). -/
theorem cubeSpec_sl_succ (n : ℕ) : (LB).sl (n + 1) = (LA).sl n := by
  simp only [LocalSpec.sl, cubeSpec, S.sp_shift]

/-- Positive domains of the same cube in both runs ([WL] `eq:shared-shells`). -/
theorem cubeSpec_Ω_succ (hj₀ : 0 < j) {n : ℕ} (hn : 0 < n) :
    (LB).Ωl (n + 1) = (LA).Ωl n := by
  rw [LocalSpec.Ωl_of_ne _ (Nat.succ_ne_zero _), LocalSpec.Ωl_of_ne _ hn.ne',
    s.cubeSpec_sl_succ r hme heM hj c n]
  have hρ₁ : (LB).ρ1 = (LA).ρ1 := by
    simp only [cubeSpec, sM, S.sp_shift]
  congr 1
  rw [LocalSpec.tgt, LocalSpec.tgt, show (LB).j = j + 1 from rfl, show (LA).j = j from rfl,
    s.cubeSpec_ρ_succ r hme heM hj c n, s.cubeSpec_ρ_succ r hme heM hj c j, hρ₁,
    s.fine_Ω_succ hj₀, s.fine_Ω_succ (Nat.succ_pos j)]
  simp only [Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  rfl

/-- Shift of the local sequences of a shared cube (Supplement `def:two-local-sequences`(i)).
`cubeLoc` is `cubeSpec` with the centre of a walk cube. -/
def cubeShift (hj₀ : 0 < j) : (LA).toSeqDom.IsLocalShift where
  E := (LB).Ωl 1
  sub := by
    change (LA).Ωl 1 ⊆ _
    rw [← s.cubeSpec_Ω_succ r hme heM hj c hj₀ one_pos]
    exact (LB).toSeqDom.Ω_succ 1
  cells := by
    have h := (LB).toSeqDom.cubes 1 le_rfl (Nat.succ_pos _)
    simpa only [LocalSpec.toSeqDom, fine_L, fine_k, fine_mT, S.sp_shift, cubeSpec] using h
  sep := by
    intro hk
    change 0 < S.k at hk
    have h := (LB).toSeqDom.sep 1 le_rfl (Nat.succ_lt_succ hk)
    change _ → ((LA).Ωl 1).Nonempty → _ < setDist _ ((LA).Ωl 1)
    rw [← s.cubeSpec_Ω_succ r hme heM hj c hj₀ one_pos]
    simpa only [LocalSpec.toSeqDom, fine_L, fine_k, fine_mT, S.sp_shift, cubeSpec] using h

/-- The fine sequence of the shifted cube is the local sequence at the same centre
and the next scale (Supplement `def:two-local-sequences`(i)). -/
theorem cubeShift_fine (hj₀ : 0 < j) :
    (s.cubeShift r hme heM hj c hj₀).fine = (LB).toSeqDom := by
  let t := s.cubeShift r hme heM hj c hj₀
  refine (SeqDom.mk.injEq ..).mpr
    ⟨t.fine_L, t.fine_k, t.fine_mT, t.fine_mM, t.fine_R, heq_of_eq ?_⟩
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => exact (s.cubeSpec_Ω_succ r hme heM hj c hj₀ (Nat.succ_pos n)).symm

end

variable {S : SeqDom} (s : S.IsLocalShift) (b : ℕ) {e m : ℕ}
  (hme : m + 1 ≤ e) (heM : e + 1 ≤ S.mM) {j : ℕ} (hj : j ≤ S.k)
  (c : Tor (ellT S.L S.mT)) (hj₀ : 0 < j)

local notation "B" => s.cubeShift b hme heM hj c hj₀

/-- In run B the last possible layer is `j + 2`, one beyond the shared cube's
index in that run (Supplement `def:two-local-sequences`(i)). -/
theorem cubeShift_sc_le :
    ∀ x, (B).fine.toDomSeq.sc x ≤ j + 2 := by
  rw [s.cubeShift_fine]
  exact (cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c).sc_le_succ

/-- The first domain of run B, which gives run A's Dirichlet cut, lies in the ball of run A's
local sequence at index zero ([WL] `eq:shared-shells`, Supplement
`def:two-local-sequences`(ii)). -/
theorem cubeShift_E_subset : (B).E ⊆ (cubeSpec S e m b hme heM j hj c).tgt 0 := by
  intro w hw
  let D := cubeSpec s.fine e m b hme heM (j + 1) (Nat.succ_le_succ hj) c
  have ht := D.Ωl_subset_tgt one_ne_zero hw
  rw [D.tgt_lt (n := 1) (Nat.succ_lt_succ hj₀), Metric.mem_closedBall] at ht
  rw [LocalSpec.tgt_zero_eq_closedBall]
  exact ht.trans_eq (s.cubeSpec_ρ_succ b hme heM hj c 0)

/-- Ten spacings of the last possible layer around the first domain of run B stay within
`b + 10` grid sides of the centre (Core `def:walk-cubes`(ii)). -/
private theorem dist_centre_le {w p : Tor (ellT S.L S.mT)} (hw : w ∈ (B).E)
    (hp : dist p w ≤ 10 * sp S.L S.k (j + 1)) : dist p c ≤ ((b : ℝ) + 10) * sM S j := by
  have ht := s.cubeShift_E_subset b hme heM hj c hj₀ hw
  rw [LocalSpec.tgt_zero_eq_closedBall, Metric.mem_closedBall] at ht
  have hwc : dist w c ≤ ((b : ℝ) + 6) * sM S j := ht.trans (cubeSpec_ρ_zero_le S hme heM hj c)
  have hM : 10 * (S.L : ℝ) ≤ 4 * ((S.L ^ S.mM : ℕ) : ℝ) := by
    have hp := Nat.pow_le_pow_right S.Lpos (by omega : 2 ≤ S.mM)
    have := S.three_le_L
    exact_mod_cast (by nlinarith : 10 * S.L ≤ 4 * S.L ^ S.mM)
  rw [SeqDom.sp_succ] at hp
  have hpw : dist p w ≤ 4 * sM S j := hp.trans (by
    rw [sM, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM (Lattices.sp_pos S.Lpos _).le)
  linarith [dist_triangle p w c]

/-- The margin for Supplement `prop:scalar-defect` and `prop:form-defect`.
Ten spacings of the last possible layer around the first domain of run B
stay in the ninth further enlargement of the cube. -/
theorem cubeShift_margin :
    ∀ w ∈ (B).E, ∀ z, dist ((B).fine.ef z) w ≤ 10 * sp S.L (B).fine.k (j + 2) →
      z ∈ tcube s.fine (j + 1) c (b + 9) := by
  intro w hw z hz
  change dist (s.fine.ef z) w ≤ 10 * sp S.L (S.k + 1) (j + 1 + 1) at hz
  rw [S.sp_shift] at hz
  change dist (s.fine.ef z) c ≤ ((↑(b + 9) : ℝ) + 1) * sM s.fine (j + 1)
  rw [show sM s.fine (j + 1) = sM S j by simp only [sM, S.sp_shift]]
  push_cast
  linarith [s.dist_centre_le b hme heM hj c hj₀ hw hz]

/-- The margin of `cubeShift_margin` on the fine sites of run A. Its last possible layer is
`j + 1`, with the same spacing (Supplement `def:two-local-sequences`(iii)). -/
theorem cubeShift_margin_coarse :
    ∀ w ∈ (B).E, ∀ z, dist (S.ef z) w ≤ 10 * sp S.L S.k (j + 1) → z ∈ tcube S j c (b + 9) := by
  intro w hw z hz
  change dist (S.ef z) c ≤ ((↑(b + 9) : ℝ) + 1) * sM S j
  push_cast
  linarith [s.dist_centre_le b hme heM hj c hj₀ hw hz]

end Lattices.SeqDom.IsLocalShift

end CoreLean
