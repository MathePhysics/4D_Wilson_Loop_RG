module

public import CoreLean.RetainedProjectionDifference

@[expose] public section

/-! The exterior case of the physical projection comparison. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "spacing[" y "]" => (SequenceAverages.a0 S * aB S y)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

omit [NeZero N] in
/-- The pointwise consequence of a block bound on a single source block. -/
theorem RetainedProjectionSourceBound.single_block
    {F : Op} {B ρ : ℝ} {k : ℤ} (hB : 0 ≤ B)
    (hF : RetainedProjectionSourceBound G F B ρ k)
    (y p : Bp S) (x : Fine) (hx : x ∈ blk[y])
    (g : Form) (hg : ∀ z, g z ∈ G.lieC) (hgs : ∀ z ∉ blk[p], g z = 0) :
    ‖F g x‖ ≤ B * spacing[y]^k * Real.exp (-(ρ * dB S y p)) * ‖g‖ := by
  have h := hF g hg y
  have h0 (z : Bp S) (hz : z ≠ p) : nrmB S g z = 0 := by
    refine le_antisymm (nrmB_le_of le_rfl fun u hu => ?_) (nrmB_nonneg g z)
    have hb : u ∉ blk[p] := fun hup => hz (Subtype.ext
      ((bc_of_mem_blk S.toDomSeq z.2 hu).symm.trans (bc_of_mem_blk S.toDomSeq p.2 hup)))
    rw [hgs u hb, norm_zero]
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)
    (fun z _ hz => by rw [h0 z hz, mul_zero])] at h
  have hy : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  refine (norm_le_nrmB (F g) y hx).trans (h.trans ?_)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nrmB_le g p)
    (Real.exp_pos _).le) (mul_nonneg hB (zpow_pos hy _).le)).trans_eq (by ring)

omit [NeZero N] in
/-- The final constant dominates the exterior contribution. -/
theorem retained_projection_exterior_coefficient
    {δ cSum Bsf Cn : ℝ} (hL : (1 : ℝ) ≤ S.L) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn)
    (hC : 1 ≤ cSum) :
    retainedProjectionCoefficient S.L cSum Bsf Cn ≤
      retainedProjectionDifferenceCoefficient S.L δ cSum Bsf Cn := by
  let B := retainedProjectionCoefficient S.L cSum Bsf Cn
  let Kd := retainedDomainDifferenceCoefficient S.L δ cSum Bsf Cn
  let Kc := retainedBlockInverseDifferenceCoefficient S.L δ cSum Bsf Cn
  let W := 2^10 * cSum^3 * (S.L : ℝ)^9
  have hC₀ : 0 ≤ cSum := zero_le_one.trans hC
  have hL₀ : 0 ≤ (S.L : ℝ) := zero_le_one.trans hL
  have hB₀ : 0 ≤ B := by dsimp only [B, retainedProjectionCoefficient]; positivity
  have hKd : 0 ≤ Kd := by dsimp only [Kd, retainedDomainDifferenceCoefficient]; positivity
  have hKc : 0 ≤ Kc := by
    dsimp only [Kc, retainedBlockInverseDifferenceCoefficient]
    positivity
  have hW : 1 ≤ W := by
    dsimp only [W]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC)) (one_le_pow₀ hL)
  have hAdd : B ≤ B + Bsf^3 + Kd * (2304 * Cn * Bsf) * (96 * Bsf) +
      Kc * (2304 * Cn * Bsf) * Bsf + Kd * Bsf^2 := by
    apply le_add_of_nonneg_right
      (show 0 ≤ Kd * Bsf^2 by positivity) |>.trans'
    apply le_add_of_nonneg_right
      (show 0 ≤ Kc * (2304 * Cn * Bsf) * Bsf by positivity) |>.trans'
    apply le_add_of_nonneg_right
      (show 0 ≤ Kd * (2304 * Cn * Bsf) * (96 * Bsf) by positivity) |>.trans'
    exact le_add_of_nonneg_right (show 0 ≤ Bsf^3 by positivity)
  exact (le_mul_of_one_le_left hB₀ hW).trans (mul_le_mul_of_nonneg_left hAdd
    (zero_le_one.trans hW))

set_option maxHeartbeats 1200000 in
omit [NeZero N] in
/-- When one block is exterior, the separation alone gives (iii)
from the exact global projection estimate. -/
theorem retained_projection_difference_exterior
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {δ Bsf Cn cSum : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn) (hc : 1 ≤ cSum)
    (l r : Option (Bool × Fin 4))
    (hP : RetainedProjectionSourceBound G (retainedProjectionVariant U P l r)
      (retainedProjectionCoefficient S.L cSum Bsf Cn) (δ / 2^6) (retainedProjectionOrder l r))
    (y p : Bp S) (x : Fine) (hx : x ∈ blk[y]) (g : Form)
    (hg : ∀ z, g z ∈ G.lieC) (hgs : ∀ z ∉ blk[p], g z = 0)
    (hInner : (∀ z ∉ retainedProjectionInnerCube q.1 (cubeC hM hR (q := q)), g z = 0) ∨
      x ∈ retainedProjectionInnerCube q.1 (cubeC hM hR (q := q)))
    (hOut : ¬(y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0 ∧
      p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)) :
    ‖retainedProjectionVariant U P l r g x‖ ≤
      retainedProjectionDifferenceCoefficient S.L δ cSum Bsf Cn *
        Real.exp (-(δ / 2^9 * gap)) * spacing[y]^(retainedProjectionOrder l r) *
        Real.exp (-(δ / 2^9 * dB S y p)) * ‖g‖ := by
  classical
  let B := retainedProjectionCoefficient S.L cSum Bsf Cn
  let Kp := retainedProjectionDifferenceCoefficient S.L δ cSum Bsf Cn
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hc₀ : 0 ≤ cSum := zero_le_one.trans hc
  have hB₀ : 0 ≤ B := by dsimp only [B, retainedProjectionCoefficient]; positivity
  have hCoef : B ≤ Kp := retained_projection_exterior_coefficient hL hB hCn hc
  have hPos : 0 ≤ Kp := hB₀.trans hCoef
  have hSp : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hPow : 0 ≤ spacing[y]^(retainedProjectionOrder l r) := (zpow_pos hSp _).le
  by_cases hg0 : g = 0
  · subst g
    simp only [map_zero, Pi.zero_apply, norm_zero, mul_zero, le_refl]
  have hNear (v : Bp S) (z : Fine) (hz : z ∈ blk[v])
      (hzI : z ∈ retainedProjectionInnerCube q.1 (cubeC hM hR (q := q))) :
      v ∈ projectionNearF hM hR q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨z, hz, hzI⟩⟩
  have hGap : gap / 4 ≤ dB S y p := by
    rcases hInner with hSrc | hTar
    · have hEx : ∃ z, g z ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hg0 (funext hn)
      obtain ⟨z, hz⟩ := hEx
      have hzB := Classical.byContradiction fun h => hz (hgs z h)
      have hzI := Classical.byContradiction fun h => hz (hSrc z h)
      obtain ⟨hp, hFar⟩ := projectionNearF_distance hM hR hq hML p (hNear p z hzB hzI)
      have hp' : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0 := by
        have hp'' := inC_ne hM hR (Finset.mem_filter.mp hp).2
        change dist (S.ef p.1) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1
        rw [Nat.cast_zero]
        simpa only [zero_add, one_mul] using hp''
      have hy0 : inC hM hR (q := q) y.1 = 0 := by
        have hy' : ¬dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := fun hy =>
          hOut ⟨by simpa only [tcube, Set.mem_ofPred_eq, Nat.cast_zero, zero_add, one_mul] using hy, hp'⟩
        simp only [inC, ite_eq_right hy']
      unfold dB
      rw [S.dF_comm]
      exact (le_of_eq (by ring : gap / 4 = (S.L : ℝ)^S.mM / (4 * (S.L : ℝ)^3))).trans
        (hFar _ hy0)
    · obtain ⟨hy, hFar⟩ := projectionNearF_distance hM hR hq hML y (hNear y x hx hTar)
      have hy' : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0 := by
        have hy'' := inC_ne hM hR (Finset.mem_filter.mp hy).2
        change dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1
        rw [Nat.cast_zero]
        simpa only [zero_add, one_mul] using hy''
      have hp0 : inC hM hR (q := q) p.1 = 0 := by
        have hp' : ¬dist (S.ef p.1) (cubeC hM hR (q := q)) ≤ sM S q.1 := fun hp =>
          hOut ⟨hy', by simpa only [tcube, Set.mem_ofPred_eq, Nat.cast_zero, zero_add, one_mul] using hp⟩
        simp only [inC, ite_eq_right hp']
      exact (le_of_eq (by ring : gap / 4 = (S.L : ℝ)^S.mM / (4 * (S.L : ℝ)^3))).trans
        (hFar _ hp0)
  have hDecay : Real.exp (-(δ / 2^6 * dB S y p)) ≤
      Real.exp (-(δ / 2^9 * gap)) * Real.exp (-(δ / 2^9 * dB S y p)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hGap hδ
    have hδd : 0 ≤ δ * dB S y p := mul_nonneg hδ (S.dF_nonneg _ _)
    norm_num
    linarith only [h, hδd]
  refine (hP.single_block hB₀ y p x hx g hg hgs).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right hCoef hPow) hDecay (Real.exp_pos _).le
      (mul_nonneg hPos hPow)) (norm_nonneg _)).trans_eq (by ring)

end

end CoreLean.WalkLocal
