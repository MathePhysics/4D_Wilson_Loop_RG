module

public import CoreLean.RetainedWalkUnitsBlockL2
public import CoreLean.RetainedWalkUnitsCommutator
public import CoreLean.WalkUnitsL2

@[expose] public section

/-! The physical scalar precision commutator on one output block. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 2400000 in
/-- Convert the existing constraint estimate to the physical block norm. -/
theorem retained_walk_unit_blockL2_constraint (U : Cfg) (y : Bp S)
    (hW : WBound S (Wf S U)) (h g : Fine → ℝ) (hg : ∀ z, z ∉ block[y] → g z = 0)
    {m : ℝ} (hm : 0 ≤ m)
    (hVar : ∀ x ∈ block[y], ∀ z ∈ block[y], |h x - h z| ≤ m * (a0 S * aB S y))
    (v : J) :
    let a := a0 S * aB S y
    let B (z : Fine) := (h z : ℂ) • Ncon S.toDomSeq (Wf S U) v z -
      Ncon S.toDomSeq (Wf S U) (hmulL h v) z
    physicalScalarBlockL2 y (hmulL g (fun z => ((aC S)^2)⁻¹ • B z)) ≤
      (4 * N * m / a) * ‖g‖ * physicalScalarBlockL2 y v := by
  intro a B
  let c : ℂ := ((aC S)^2)⁻¹
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have hA := L2_Ncomm hW h v y.2 g (norm_nonneg g) (mul_nonneg hm ha.le) hg
    (fun z => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm g z) hVar
  let u : J := hmulL g B
  have hu : physicalScalarBlockL2 y u ≤
      ‖g‖ * (4 * N * ((aB S y)^2)⁻¹ * (m * a)) * physicalScalarBlockL2 y v := by
    unfold physicalScalarBlockL2 nrm2
    have h := Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ block[y]) (fun z _ _ => hs2_nonneg (u z)))
    change Real.sqrt (∑ z ∈ block[y], hs2 (u z)) ≤ Real.sqrt (∑ z : Fine, hs2 (u z)) at h
    have h' : Real.sqrt (∑ z : Fine, hs2 (u z)) ≤ ‖g‖ *
        (4 * N * ((S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1))⁻¹ * (m * a)) *
        Real.sqrt (∑ z ∈ block[y], hs2 (v z)) := hA
    rw [Nat.mul_comm 2, pow_mul] at h'
    change Real.sqrt (∑ z : Fine, hs2 (u z)) ≤ ‖g‖ * (4 * N * ((aB S y)^2)⁻¹ * (m * a)) *
        Real.sqrt (∑ z ∈ block[y], hs2 (v z)) at h'
    exact (mul_le_mul_of_nonneg_left (h.trans h') (sq_nonneg (a0 S))).trans_eq (by ac_rfl)
  have he : hmulL g (fun z => c • B z) = c • u := by
    funext z
    change (g z : ℂ) • (c • B z) = c • ((g z : ℂ) • B z)
    rw [smul_comm]
  change physicalScalarBlockL2 y (hmulL g (fun z => c • B z)) ≤ _
  rw [he]
  have h := retained_walk_unit_blockL2_of_pointwise y (c • u) u (norm_nonneg c) (fun z _ => by
    change hs (c • u z) ≤ _
    rw [RegularAverages.hs_smul])
  refine h.trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg c)).trans_eq ?_)
  have hc : ‖c‖ = ((a0 S)^2)⁻¹ := by
    dsimp only [c]; rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  rw [hc]
  dsimp only [a]
  field_simp [(a0_pos S).ne', (aB_pos S y).ne']

set_option maxHeartbeats 2700000 in
/-- The precision commutator gains an inverse cutoff scale in the block
norm, for either a plain or a signed source response. -/
theorem retained_walk_unit_blockL2_commutator (U : Cfg) (y : Bp S)
    (hW : WBound S (Wf S U)) (h g : Fine → ℝ) (hg : ∀ z, z ∉ block[y] → g z = 0)
    (v : J) {m Q : ℝ} (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (hFirst : ∀ b i z, ‖walkCubeCutoffDifference b i h z‖ ≤ m)
    (hVar : ∀ x ∈ block[y], ∀ z ∈ block[y], |h x - h z| ≤ m * (a0 S * aB S y))
    (hSecond : ∀ z, v z ≠ 0 → ‖WalkCommutators.lapF (aC S) (fun x => (h x : ℂ)) z‖ ≤ 4 * m / (a0 S * aB S y))
    (hVal : physicalScalarBlockL2 y v ≤ (a0 S * aB S y) * Q)
    (hGrad : ∀ b i, physicalScalarBlockL2 y (hmulL g (signedDiff (T := S) b (aC S) U i v)) ≤ ‖g‖ * Q) :
    physicalScalarBlockL2 y (hmulL g ((WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) v)) ≤
      (12 + 4 * N) * m * ‖g‖ * Q := by
  let a := a0 S * aB S y
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  let Y (b : Bool) (i : Fin 4) : J := fun z => walkCubeCutoffDifference b i h z • signedDiff (T := S) b (aC S) U i v z
  let Z : J := fun z => WalkCommutators.lapF (aC S) (fun x => (h x : ℂ)) z • v z
  let B : J := fun z => ((aC S)^2)⁻¹ • ((h z : ℂ) • Ncon S.toDomSeq (Wf S U) v z -
    Ncon S.toDomSeq (Wf S U) (hmulL h v) z)
  have hSplit : (WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) v =
      ((∑ i : Fin 4, (Y true i + Y false i)) - Z) + B := by
    funext z
    have he : (h z : ℂ) • Lap (aC S) U v z - Lap (aC S) U (hmulL h v) z =
        (∑ i : Fin 4, (Y true i z + Y false i z)) - Z z :=
      WalkCommutators.comm_lap_scalar (aC S) U (fun t => (h t : ℂ)) v z
    rw [retained_walk_unit_scalar_commutator_at U h v z, he]
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, B]
  have hY (b : Bool) (i : Fin 4) : physicalScalarBlockL2 y (hmulL g (Y b i)) ≤ m * (‖g‖ * Q) := by
    refine (retained_walk_unit_blockL2_weighted y g (Y b i) (signedDiff (T := S) b (aC S) U i v) hm ?_).trans
      (mul_le_mul_of_nonneg_left (hGrad b i) hm)
    intro z _
    change hs (walkCubeCutoffDifference b i h z • signedDiff (T := S) b (aC S) U i v z) ≤ _
    rw [RegularAverages.hs_smul]
    exact mul_le_mul_of_nonneg_right (hFirst b i z) (hs_nonneg _)
  have hSum : physicalScalarBlockL2 y (∑ i : Fin 4, hmulL g (Y true i + Y false i)) ≤ 8 * m * ‖g‖ * Q := by
    refine (retained_walk_unit_blockL2_sum Finset.univ y _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 4, (m * (‖g‖ * Q) + m * (‖g‖ * Q)) := Finset.sum_le_sum fun i _ => by
        rw [map_add]
        exact (retained_walk_unit_blockL2_add y _ _).trans (add_le_add (hY true i) (hY false i))
      _ = _ := by simp; ring
  have hb : 0 ≤ 4 * m / a := div_nonneg (mul_nonneg (by norm_num) hm) ha.le
  have hZ : physicalScalarBlockL2 y (hmulL g Z) ≤ 4 * m * ‖g‖ * Q := by
    refine (retained_walk_unit_blockL2_weighted y g Z v hb ?_).trans ?_
    · intro z _
      change hs (WalkCommutators.lapF (aC S) (fun x => (h x : ℂ)) z • v z) ≤ _
      by_cases hz : v z = 0
      · simp [hz, hs, hs2, ntr]
      · rw [RegularAverages.hs_smul]
        exact mul_le_mul_of_nonneg_right (hSecond z hz) (hs_nonneg _)
    · have hCut := retained_walk_unit_blockL2_mul y g v (norm_nonneg g)
        (fun z _ => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm g z)
      exact (mul_le_mul_of_nonneg_left (hCut.trans (mul_le_mul_of_nonneg_left hVal (norm_nonneg g))) hb).trans_eq
        (by field_simp [ha.ne']; ring)
  have hB : physicalScalarBlockL2 y (hmulL g B) ≤ 4 * N * m * ‖g‖ * Q := by
    have H := retained_walk_unit_blockL2_constraint U y hW h g hg hm hVar v
    refine H.trans ?_
    exact (mul_le_mul_of_nonneg_left hVal (by positivity : 0 ≤ (4 * N * m / a) * ‖g‖)).trans_eq
      (by field_simp [ha.ne']; ring)
  rw [hSplit, map_add, map_sub, map_sum]
  exact (retained_walk_unit_blockL2_add y _ _).trans (add_le_add
    ((retained_walk_unit_blockL2_sub y _ _).trans (add_le_add hSum hZ)) hB) |>.trans_eq (by ring)

end

end CoreLean.WalkLocal
