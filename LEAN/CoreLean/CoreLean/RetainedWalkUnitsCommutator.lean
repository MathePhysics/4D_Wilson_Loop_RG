module

public import CoreLean.RetainedWalkCube
public import CoreLean.WalkCommutatorFine
public import CoreLean.SFVectorLap

@[expose] public section

/-! Physical divergence and remainder sources of the scalar commutator. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The two coefficient fields in the scalar commutator divergence. -/
def walkUnitCommutatorDivergence (U : Cfg) (h : Fine → ℝ) (u : J) : J :=
  ∑ i : Fin 4, (Dbw (aC S) U i (fun z => walkCubeCutoffDifference false i h z • u z) +
    Dfw (aC S) U i (fun z => walkCubeCutoffDifference true i h (z - unit _ i) • u z))

/-- The two value sources left after exposing the two signed divergences. -/
def walkUnitCommutatorRemainder (U : Cfg) (h : Fine → ℝ) (u : J) : J := fun z =>
  ((aC S)^2)⁻¹ •
      ((h z : ℂ) • SmallFieldDecay.Ncon S.toDomSeq (Wf S U) u z -
        SmallFieldDecay.Ncon S.toDomSeq (Wf S U) (hmulL h u) z) -
    ∑ i : Fin 4,
      WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z •
        walkCubeShiftTransport U false i u z

set_option maxHeartbeats 1700000 in
-- Use the scalar precision bridge to translate the two unit-spacing commutators.
/-- The physical scalar commutator splits into its Laplacian and
constraint contributions. -/
theorem retained_walk_unit_scalar_commutator_at (U : Cfg) (h : Fine → ℝ) (u : J) (z : Fine) :
    (WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h)) u z =
      ((h z : ℂ) • Lap (aC S) U u z - Lap (aC S) U (hmulL h u) z) +
      ((aC S)^2)⁻¹ • ((h z : ℂ) • Ncon S.toDomSeq (Wf S U) u z -
        Ncon S.toDomSeq (Wf S U) (hmulL h u) z) := by
  let a := aC S
  let H : Module.End ℂ J := hmulL h
  let P := DeltaS S.toDomSeq U (Wf S U)
  let c := (a^2)⁻¹
  have hK : WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H = c • WalksG.Kp P H := by
    rw [DeltaP_eq S U, WalksG.Kp, WalksG.Kp, mul_smul_comm, smul_mul_assoc, smul_sub]
  have hN := DeltaS_comm S.toDomSeq U (Wf S U) h u z
  have hLap : c • ((h z : ℂ) • Lap 1 U u z - Lap 1 U (hmulL h u) z) =
      (h z : ℂ) • Lap a U u z - Lap a U (hmulL h u) z := by
    rw [smul_sub, smul_comm c (h z : ℂ)]
    change (h z : ℂ) • ((a^2)⁻¹ • Lap 1 U u z) -
      (a^2)⁻¹ • Lap 1 U (hmulL h u) z = _
    rw [← Lap_scale' S a U u z, ← Lap_scale' S a U (hmulL h u) z]
  change (WalksG.Kp (DeltaP S (fun _ => True) logM U 1) H) u z = _
  rw [hK]
  change c • ((h z : ℂ) • P u z - P (hmulL h u) z) = _
  change (h z : ℂ) • P u z - P (hmulL h u) z =
      ((h z : ℂ) • Lap 1 U u z - Lap 1 U (hmulL h u) z) +
      ((h z : ℂ) • SmallFieldDecay.Ncon S.toDomSeq (Wf S U) u z -
        SmallFieldDecay.Ncon S.toDomSeq (Wf S U) (hmulL h u) z) at hN
  rw [hN, smul_add, hLap]

/-- The physical scalar commutator has two signed source families and
one value remainder. -/
theorem retained_walk_unit_scalar_commutator_split (U : Cfg) (h : Fine → ℝ) (u : J) :
    WalksG.Kp (DeltaP S (fun _ => True) logM U 1) (hmulL h) u =
      walkUnitCommutatorDivergence U h u + walkUnitCommutatorRemainder U h u := by
  funext z
  let a := aC S
  let hC : Fine → ℂ := fun z => h z
  have hDiv := WalkCommutators.comm_lap_divergence a U hC u z
  change (h z : ℂ) • Lap a U u z - Lap a U (hmulL h u) z = _ at hDiv
  rw [retained_walk_unit_scalar_commutator_at U h u z, hDiv]
  simp only [walkUnitCommutatorDivergence, walkUnitCommutatorRemainder,
    Finset.sum_apply, Pi.add_apply]
  change
    (∑ i : Fin 4, (Dbw a U i (fun z => walkCubeCutoffDifference false i h z • u z) z +
      Dfw a U i (fun z => walkCubeCutoffDifference true i h (z - unit _ i) • u z) z)) - _ + _ = _
  have hSecond :
      (∑ i : Fin 4, WalkCommutators.dbw a i (WalkCommutators.dbw a i hC) z •
        (WalkCommutators.sBw U i).T u z) =
      ∑ i : Fin 4, WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z •
        walkCubeShiftTransport U false i u z := rfl
  rw [hSecond]
  dsimp only [a]
  abel

omit [NeZero N] in
set_option maxHeartbeats 1300000 in
-- Cancel the actual cardinality of the block in the normalized average.
/-- The scalar constraint on a block whose transports each cost at most two. -/
theorem retained_walk_unit_constraint_value (U : Cfg) (p : Bp S) (x : Fine) (hx : x ∈ block[p])
    (hW : ∀ z ∈ block[p], ∀ v : Mat,
      ‖Ad (Wf S U p.1 z) v‖ ≤ 2 * ‖v‖ ∧ ‖Ad (Wf S U p.1 z)⁻¹ v‖ ≤ 2 * ‖v‖)
    (u : J) {A : ℝ} (hA : 0 ≤ A) (hu : ∀ z ∈ block[p], ‖u z‖ ≤ A) :
    ‖Ncon S.toDomSeq (Wf S U) u x‖ ≤ 4 * ((aB S p)^2)⁻¹ * A := by
  let j := S.toDomSeq.sc p.1
  let L : ℝ := S.L
  have hL : 0 < L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hBlock := sc_mem_blk S.toDomSeq p.2 hx
  let avg := avgW S.toDomSeq (Wf S U) p.1 u
  have hSum : ‖∑ z ∈ block[p], Ad (Wf S U p.1 z) (u z)‖ ≤ ((block[p]).card : ℝ) * (2 * A) := by
    calc
      _ ≤ ∑ z ∈ block[p], ‖Ad (Wf S U p.1 z) (u z)‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ block[p], 2 * A := Finset.sum_le_sum fun z hz =>
        ((hW z hz (u z)).1).trans (mul_le_mul_of_nonneg_left (hu z hz) (by norm_num))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hAvg : ‖avg‖ ≤ 2 * A := by
    dsimp only [avg]
    rw [avgW_blk S.toDomSeq (Wf S U) p.2, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    rw [card_Blk S p.2] at hSum
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr (by positivity))).trans_eq
      (by change (L^(4*j))⁻¹ * (L^(4*j) * (2 * A)) = _
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), one_mul])
  let c := aseq 1 S.L j * (L^(2*j))⁻¹
  have hc : 0 ≤ c := mul_nonneg (aseq_pos (by norm_num) S.L j).le (by positivity)
  have hc' : c ≤ (L^(2*j))⁻¹ :=
    (mul_le_mul_of_nonneg_right (aseq_le_one S.L j)
      (inv_nonneg.mpr (pow_pos hL (2*j)).le)).trans_eq (one_mul _)
  unfold Ncon
  rw [hBlock.1, hBlock.2]
  change ‖(c : ℂ) • Ad (Wf S U p.1 x)⁻¹ avg‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc
    _ ≤ c * (2 * (2 * A)) := mul_le_mul_of_nonneg_left
      (((hW x hx avg).2).trans (mul_le_mul_of_nonneg_left hAvg (by norm_num))) hc
    _ ≤ (L^(2*j))⁻¹ * (2 * (2 * A)) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [Nat.mul_comm 2, pow_mul]; change ((aB S p)^2)⁻¹ * (2 * (2 * A)) = _; ring

/-- The local constraint commutator uses only values in the output block. -/
theorem retained_walk_unit_constraint_at_block (U : Cfg) (h : Fine → ℝ) (p : Bp S)
    (hW : ∀ z ∈ block[p], ∀ v : Mat,
      ‖Ad (Wf S U p.1 z) v‖ ≤ 2 * ‖v‖ ∧ ‖Ad (Wf S U p.1 z)⁻¹ v‖ ≤ 2 * ‖v‖)
    (x : Fine) (hx : x ∈ block[p]) (u : J) {m A : ℝ}
    (hm : 0 ≤ m) (hA : 0 ≤ A) (hu : ∀ z ∈ block[p], ‖u z‖ ≤ A)
    (hh : ∀ z ∈ block[p], |h x - h z| ≤ m * (a0 S * aB S p)) :
    ‖((aC S)^2)⁻¹ • ((h x : ℂ) • Ncon S.toDomSeq (Wf S U) u x -
      Ncon S.toDomSeq (Wf S U) (hmulL h u) x)‖ ≤ 4 * m / (a0 S * aB S p) * A := by
  let a := a0 S * aB S p
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S p)
  let v : J := fun z => ((h x - h z : ℝ) : ℂ) • u z
  have hv (z : Fine) (hz : z ∈ block[p]) : ‖v z‖ ≤ (m * a) * A := by
    change ‖((h x - h z : ℝ) : ℂ) • u z‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hh z hz) (hu z hz) (norm_nonneg _) (by positivity)
  have hN := retained_walk_unit_constraint_value U p x hx hW v (by positivity) hv
  have hComm : (h x : ℂ) • Ncon S.toDomSeq (Wf S U) u x -
      Ncon S.toDomSeq (Wf S U) (hmulL h u) x = Ncon S.toDomSeq (Wf S U) v x :=
    Ncon_comm_eq S.toDomSeq (Wf S U) h u x
  rw [hComm, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  calc
    _ ≤ ((a0 S)^2)⁻¹ * (4 * ((aB S p)^2)⁻¹ * ((m * a) * A)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by dsimp only [a]; field_simp [(a0_pos S).ne', (aB_pos S p).ne']

set_option maxHeartbeats 1800000 in
-- Bound the constraint on its supporting block and use disjointness elsewhere.
/-- The physical constraint part of the scalar commutator is supported
in the source block and has the bound (4m_h A/a_p). -/
theorem retained_walk_unit_constraint_commutator (U : Cfg) (h : Fine → ℝ) (p : Bp S)
    (hW : ∀ z ∈ block[p], ∀ v : Mat,
      ‖Ad (Wf S U p.1 z) v‖ ≤ 2 * ‖v‖ ∧ ‖Ad (Wf S U p.1 z)⁻¹ v‖ ≤ 2 * ‖v‖)
    (u : J) {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hu : ∀ z, ‖u z‖ ≤ A) (huSupp : ∀ z, z ∉ block[p] → u z = 0)
    (hh : ∀ x ∈ block[p], ∀ z ∈ block[p], |h x - h z| ≤ m * (a0 S * aB S p)) :
    let r : J := fun x =>
      ((aC S)^2)⁻¹ • ((h x : ℂ) • Ncon S.toDomSeq (Wf S U) u x -
        Ncon S.toDomSeq (Wf S U) (hmulL h u) x)
    (∀ x ∉ block[p], r x = 0) ∧ ∀ x, ‖r x‖ ≤ 4 * m / (a0 S * aB S p) * A := by
  intro r
  let a := a0 S * aB S p
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S p)
  have hForm (x : Fine) : r x = ((aC S)^2)⁻¹ •
      Ncon S.toDomSeq (Wf S U) (fun z => ((h x - h z : ℝ) : ℂ) • u z) x := by
    exact congrArg (fun v : Mat => ((aC S)^2)⁻¹ • v)
      (Ncon_comm_eq S.toDomSeq (Wf S U) h u x)
  have hZero (x : Fine) (hx : x ∉ block[p]) : r x = 0 := by
    rw [hForm, Ncon, avgW_blk S.toDomSeq (Wf S U) (bc_mem_detB S x)]
    have hsum : (∑ z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x),
        Ad (Wf S U (bc S.toDomSeq x) z) (((h x - h z : ℝ) : ℂ) • u z)) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have hz' : z ∉ block[p] := by
        intro hp
        have hbc := (bc_of_mem_blk S.toDomSeq (bc_mem_detB S x) hz).symm.trans
          (bc_of_mem_blk S.toDomSeq p.2 hp)
        have hx' := mem_blk_bc S x
        rw [hbc] at hx'
        exact hx hx'
      rw [huSupp z hz', smul_zero]
      simp [Ad]
    rw [hsum]
    simp [Ad]
  refine ⟨hZero, ?_⟩
  intro x
  by_cases hx : x ∈ block[p]
  · exact retained_walk_unit_constraint_at_block U h p hW x hx u hm hA (fun z _ => hu z) (hh x hx)
  · rw [hZero x hx, norm_zero]
    positivity

set_option maxHeartbeats 2200000 in
-- The translated value in each second difference is the only site that reads the source.
/-- Support and value bound of the physical scalar commutator remainder. -/
theorem retained_walk_unit_commutator_remainder_bound {U : Cfg} {j : ℕ}
    {c : Tor (ellT S.L S.mT)} {δ Ch : ℝ} (p : Bp S)
    (hp : p.1 ∈ tcube S j c 0) (hNear : RetainedWalkCubeNeighbourhood j c δ Ch p p)
    (hLeibniz : RetainedWalkCubeLeibniz U j c)
    (h : Fine → ℝ) (u : J) {m d₂ A : ℝ} (hm : 0 ≤ m) (hd₂ : 0 ≤ d₂) (hA : 0 ≤ A)
    (hu : ∀ z, ‖u z‖ ≤ A) (huSupp : ∀ z, z ∉ block[p] → u z = 0)
    (hW : ∀ z ∈ block[p], ∀ v : Mat,
      ‖Ad (Wf S U p.1 z) v‖ ≤ 2 * ‖v‖ ∧ ‖Ad (Wf S U p.1 z)⁻¹ v‖ ≤ 2 * ‖v‖)
    (hh : ∀ x ∈ block[p], ∀ z ∈ block[p], |h x - h z| ≤ m * (a0 S * aB S p))
    (hCentered : ∀ i z, u (z - unit _ i) ≠ 0 →
      ‖WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z‖ ≤ d₂) :
    let r := walkUnitCommutatorRemainder U h u
    (∀ x, S.L ^ S.toDomSeq.sc p.1 < Blocks.dinf x p.1 → r x = 0) ∧
      ∀ x, ‖r x‖ ≤ (4 * m / (a0 S * aB S p) + 8 * d₂) * A := by
  intro r
  let r₀ : J := fun x => ((aC S)^2)⁻¹ •
    ((h x : ℂ) • Ncon S.toDomSeq (Wf S U) u x - Ncon S.toDomSeq (Wf S U) (hmulL h u) x)
  obtain ⟨hr₀Supp, hr₀⟩ := retained_walk_unit_constraint_commutator U h p hW u hm hA hu huSupp hh
  let r₁ (i : Fin 4) (x : Fine) : Mat :=
    WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) x •
      walkCubeShiftTransport U false i u x
  have hDist {x : Fine} {i : Fin 4} (hx : x - unit _ i ∈ block[p]) :
      Blocks.dinf x p.1 ≤ S.L ^ S.toDomSeq.sc p.1 := by
    have h₁ := dinf_le_half S hx
    have h₂ := dinf_sub_unit x i
    have h₃ := Blocks.dinf_triangle x (x - unit _ i) p.1
    rw [Blocks.dinf_comm x (x - unit _ i)] at h₃
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    omega
  constructor
  · intro x hx
    have hx₀ : x ∉ block[p] := by
      intro hx'
      have h := dinf_le_half S hx'
      have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
      omega
    have hSum : ∑ i : Fin 4, r₁ i x = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hu' := huSupp (x - unit _ i) (fun hi => (not_lt_of_ge (hDist hi)) hx)
      simp only [r₁, walkCubeShiftTransport, walkCubeShift, Bool.false_eq_true, ite_false,
        hu', Ad, mul_zero, zero_mul, smul_zero]
    change r₀ x - (∑ i : Fin 4, r₁ i x) = 0
    have hZero : r₀ x = 0 := hr₀Supp x hx₀
    rw [hZero, hSum, sub_self]
  · intro x
    have h₁ (i : Fin 4) : ‖r₁ i x‖ ≤ 2 * d₂ * A := by
      by_cases h0 : u (x - unit _ i) = 0
      · simp only [r₁, walkCubeShiftTransport, walkCubeShift, Bool.false_eq_true, ite_false,
          h0, Ad, mul_zero, zero_mul, smul_zero, norm_zero]
        positivity
      have hx : x - unit _ i ∈ block[p] := not_not.mp (fun h => h0 (huSupp _ h))
      have hx' := walkCube_near_region hNear p hp ((hDist hx).trans (by omega))
      have ht := ((hLeibniz false i x h u).2.2 hx').1
      change ‖walkCubeShiftTransport U false i u x‖ ≤ 2 * ‖u (x - unit _ i)‖ at ht
      dsimp only [r₁]
      rw [norm_smul]
      refine (mul_le_mul (hCentered i x h0)
        (ht.trans (mul_le_mul_of_nonneg_left (hu _) (by norm_num))) (norm_nonneg _) hd₂).trans_eq ?_
      ring
    have hSum : ‖∑ i : Fin 4, r₁ i x‖ ≤ 8 * d₂ * A := by
      calc
        _ ≤ ∑ i : Fin 4, ‖r₁ i x‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 4, 2 * d₂ * A := Finset.sum_le_sum fun i _ => h₁ i
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
          ring
    change ‖r₀ x - (∑ i : Fin 4, r₁ i x)‖ ≤ _
    have h₀ : ‖r₀ x‖ ≤ 4 * m / (a0 S * aB S p) * A := hr₀ x
    exact ((norm_sub_le _ _).trans (add_le_add h₀ hSum)).trans_eq (by ring)

/-- Block averaging and its physical scalar constraint preserve Lie-valued
inputs when the block transports belong to the complexified group. -/
theorem retained_walk_unit_constraint_lie {G : GaugeGroup N} (hG : G.LieInput) (U : Cfg)
    (hW : ∀ p : Bp S, ∀ z ∈ block[p], Wf S U p.1 z ∈ G.complexified)
    (f : J) (hf : ∀ z, f z ∈ G.lieC) (x : Fine) :
    Ncon S.toDomSeq (Wf S U) f x ∈ G.lieC := by
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let L := G.lieCSubmodule hG
  have hx : x ∈ block[p] := mem_blk_bc S x
  unfold Ncon
  rw [avgW_blk S.toDomSeq (Wf S U) p.2]
  refine L.smul_mem _ (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hW p x hx)) ?_)
  apply L.smul_mem
  exact L.sum_mem (fun z hz => GaugeGroup.Ad_mem_lieC hG (hW p z hz) (hf z))

/-- Both terms of the scalar commutator remainder are Lie-valued. -/
theorem retained_walk_unit_commutator_remainder_lie {G : GaugeGroup N} (hG : G.LieInput) (U : Cfg)
    (hW : ∀ p : Bp S, ∀ z ∈ block[p], Wf S U p.1 z ∈ G.complexified)
    (hU : ∀ i z, U i z ∈ G.complexified)
    (h : Fine → ℝ) (f : J) (hf : ∀ z, f z ∈ G.lieC) (x : Fine) :
    walkUnitCommutatorRemainder U h f x ∈ G.lieC := by
  let L := G.lieCSubmodule hG
  have hf' (z : Fine) : hmulL h f z ∈ G.lieC := L.smul_mem _ (hf z)
  have hN := retained_walk_unit_constraint_lie hG U hW f hf x
  have hN' := retained_walk_unit_constraint_lie hG U hW (hmulL h f) hf' x
  unfold walkUnitCommutatorRemainder
  refine L.sub_mem (L.smul_mem _ (L.sub_mem (L.smul_mem _ hN) hN')) ?_
  apply L.sum_mem
  intro i _
  exact L.smul_mem _ (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hU i (x - unit _ i)))
    (hf (x - unit _ i)))

end

end CoreLean.WalkLocal
