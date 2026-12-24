module

public import CoreLean.RetainedWalkUnitsBlockL2
public import CoreLean.WalkUnitsL2TT
public import CoreLean.PropagatorsCorRightKernel

@[expose] public section

/-! Trace transposition in physical block Hilbert–Schmidt norms. -/
namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SequenceAverages SFBounds SequenceOperators PairConcrete
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

/-- Transfer a supported block bound by transposition in the trace pairing.
The common fine volume cancels between the two physical norms. -/
theorem retained_walk_unit_blockL2_of_transpose [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (y p : Bp S) (L R : Module.End ℂ J) (f : J) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (hRf : ∀ z ∈ block[y], R f z ∈ G.lieC) {C : ℝ} (hC : 0 ≤ C)
    (hPair : ∀ u, P0 u (R f) = P0 (L u) f)
    (hL : ∀ u : J, (∀ z, u z ∈ G.lieC) → (∀ z, z ∉ block[y] → u z = 0) →
      physicalScalarBlockL2 p (L u) ≤ C * physicalScalarBlockL2 y u) :
    physicalScalarBlockL2 y (R f) ≤ C * physicalScalarBlockL2 p f := by
  classical
  let Z := R f
  let φ : J := fun z => if z ∈ block[y] then (Z z)ᴴ else 0
  have hφLie (z : Fine) : φ z ∈ G.lieC := by
    dsimp only [φ]
    split
    · exact G.conjTranspose_mem_lieC (hRf z ‹z ∈ block[y]›)
    · exact (G.lieCSubmodule hG).zero_mem
  have hφSupp (z : Fine) (hz : z ∉ block[y]) : φ z = 0 := ite_eq_right hz
  have hφNorm : nrm2 S φ y = nrm2 S Z y := by
    unfold nrm2
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun z hz => ?_)
    simp only [φ, ite_eq_left hz, hs2_conjTranspose]
  have hL' : nrm2 S (L φ) p ≤ C * nrm2 S Z y := by
    have H := hL φ hφLie hφSupp
    unfold physicalScalarBlockL2 at H
    rw [hφNorm] at H
    exact le_of_mul_le_mul_left (H.trans_eq (by ac_rfl)) (pow_pos (a0_pos S) 2)
  have hZ : nrm2 S Z y ^ 2 = (P0 φ Z).re := by
    rw [nrm2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => hs2_nonneg _), P0_apply', Complex.re_sum]
    rw [← Finset.sum_subset (Finset.subset_univ block[y]) (fun z _ hz => by rw [hφSupp z hz]; simp [ntr])]
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [φ, ite_eq_left hz, hs2]
  have hfZero (w : Bp S) (hw : w ≠ p) : nrm2 S f w = 0 := by
    refine nrm2_eq_zero S f w fun z hz => hf z fun hzp => hw ?_
    exact Subtype.ext ((bc_of_mem_blk S.toDomSeq w.2 hz).symm.trans (bc_of_mem_blk S.toDomSeq p.2 hzp))
  have hB : nrm2 S Z y ^ 2 ≤ nrm2 S Z y * (C * nrm2 S f p) := by
    rw [hZ]
    refine (Complex.re_le_norm _).trans ?_
    change ‖P0 φ (R f)‖ ≤ _
    rw [hPair]
    refine (P0_block_le S _ _).trans ?_
    rw [Finset.sum_eq_single p (fun w _ hw => by rw [hfZero w hw, mul_zero]) (by simp)]
    exact (mul_le_mul_of_nonneg_right hL' (nrm2_nonneg S _ _)).trans_eq (by ac_rfl)
  have hResult : nrm2 S Z y ≤ C * nrm2 S f p := by
    by_cases hz : 0 < nrm2 S Z y
    · rw [pow_two] at hB
      exact (mul_le_mul_iff_right₀ hz).mp (by simpa only [mul_comm (nrm2 S Z y) (C * nrm2 S f p)] using hB)
    · exact (le_of_not_gt hz).trans (mul_nonneg hC (nrm2_nonneg S f p))
  unfold physicalScalarBlockL2
  exact (mul_le_mul_of_nonneg_left hResult (sq_nonneg _)).trans_eq (by ac_rfl)

/-- Symmetry of the actual physical precision and its compressed inverse
in the trace pairing without the common fine volume. -/
theorem retained_walk_unit_trace_symmetries [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Cfg) (D : Set Fine)
    (hInv : IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP S (fun _ => True) logM U 1))) :
    let Δ := DeltaP S (fun _ => True) logM U 1
    let K := Gp S hG (fun _ => True) logM U 1 D
    (∀ u v : J, P0 (Δ u) v = P0 u (Δ v)) ∧ (∀ u v : J, P0 (K u) v = P0 u (K v)) := by
  intro Δ K
  let d : Data S N := ⟨fun _ => True, logM, U, 0, 1, D⟩
  have hVol : (aC S)^4 ≠ 0 := pow_ne_zero _ (aC_ne S)
  constructor
  · intro u v
    have H : pairForm0 (aC S) (Δ u) v = pairForm0 (aC S) u (Δ v) := SequenceSymmetry.DeltaP_symm S d u v
    rw [pairForm0_eq_P0, pairForm0_eq_P0] at H
    exact mul_left_cancel₀ hVol H
  · intro u v
    have H : pairForm0 (aC S) (K u) v = pairForm0 (aC S) u (K v) := SequenceSymmetry.Gp_symm S hG d hInv u v
    rw [pairForm0_eq_P0, pairForm0_eq_P0] at H
    exact mul_left_cancel₀ hVol H

/-- Signed scalar differences exchange orientation under trace transposition. -/
theorem retained_walk_unit_trace_difference [NeZero N] (U : Cfg) (b : Bool) (κ : Fin 4) (u v : J) :
    P0 u (physicalScalarDifference S U b κ v) = P0 (physicalScalarDifference S U (!b) κ u) v := by
  have H := physicalScalarDifference_trace_transpose U b κ u v
  rw [pairForm0_eq_P0, pairForm0_eq_P0] at H
  exact mul_left_cancel₀ (pow_ne_zero 4 (aC_ne S)) H

/-- Symmetry of a cutoff inverse and the negative transpose of the
precision commutator. -/
theorem retained_walk_unit_trace_factors (h : Fine → ℝ) (Δ K : Module.End ℂ J)
    (hΔ : ∀ u v : J, P0 (Δ u) v = P0 u (Δ v)) (hK : ∀ u v : J, P0 (K u) v = P0 u (K v)) :
    let H := hmulL h
    let C := WalksG.Kp Δ H
    let F := H * K * H
    (∀ u v : J, P0 u (F v) = P0 (F u) v) ∧
    (∀ u v : J, P0 u ((H * K * C) v) = P0 (-(C * K * H) u) v) := by
  intro H C F
  have hSymm (u v : J) : P0 (H u) v = P0 u (H v) := P0_hmul S h u v
  have hC (u v : J) : P0 u (C v) = -(P0 (C u) v) := by
    change P0 u (H (Δ v) - Δ (H v)) = -(P0 (H (Δ u) - Δ (H u)) v)
    have hs : P0 (H (Δ u) - Δ (H u)) v = P0 (H (Δ u)) v - P0 (Δ (H u)) v :=
      congrArg (fun A : J →ₗ[ℂ] ℂ => A v) (map_sub (P0 : J →ₗ[ℂ] J →ₗ[ℂ] ℂ) (H (Δ u)) (Δ (H u)))
    rw [map_sub, hs, ← hSymm u (Δ v), ← hΔ (H u) v, ← hΔ u (H v), ← hSymm (Δ u) v]
    ring
  constructor
  · intro u v
    change P0 u (H (K (H v))) = P0 (H (K (H u))) v
    rw [← hSymm, ← hK, ← hSymm]
  · intro u v
    change P0 u (H (K (C v))) = P0 (-(C (K (H u)))) v
    rw [← hSymm, ← hK, hC, map_neg, LinearMap.neg_apply]

/-- Move a real output weight to the input of the transposed estimate. -/
theorem retained_walk_unit_blockL2_weighted_transpose [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (y p : Bp S) (L R : Module.End ℂ J) (g : Fine → ℝ) (f : J) (hf : ∀ z, z ∉ block[p] → f z = 0)
    (hRf : ∀ z ∈ block[y], R f z ∈ G.lieC) {C : ℝ} (hC : 0 ≤ C)
    (hPair : ∀ u, P0 u (R f) = P0 (L u) f)
    (hL : ∀ u : J, (∀ z, u z ∈ G.lieC) → (∀ z, z ∉ block[y] → u z = 0) →
      physicalScalarBlockL2 p (L u) ≤ C * physicalScalarBlockL2 y u) :
    physicalScalarBlockL2 y (hmulL g (R f)) ≤ (C * ‖g‖) * physicalScalarBlockL2 p f := by
  let T := hmulL g * R
  let A := L * hmulL g
  have hTR (z : Fine) (hz : z ∈ block[y]) : T f z ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ (hRf z hz)
  have hTA (u : J) : P0 u (T f) = P0 (A u) f :=
    (P0_hmul S g u (R f)).symm.trans (hPair (hmulL g u))
  refine retained_walk_unit_blockL2_of_transpose hG y p A T f hf hTR (mul_nonneg hC (norm_nonneg _)) hTA ?_
  intro u hu huSupp
  have hgu (z : Fine) : hmulL g u z ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _ (hu z)
  have hgs (z : Fine) (hz : z ∉ block[y]) : hmulL g u z = 0 := by
    change (g z : ℂ) • u z = 0
    rw [huSupp z hz, smul_zero]
  have hBound := retained_walk_unit_blockL2_mul y g u (norm_nonneg g)
    (fun z _ => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm g z)
  exact (hL _ hgu hgs).trans ((mul_le_mul_of_nonneg_left hBound hC).trans_eq (by ac_rfl))

/-- The second input derivative is the transpose of the second output
derivative with the order and orientations reversed. -/
theorem retained_walk_unit_blockL2_second_input [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (y p : Bp S) (U : Cfg) (F : Module.End ℂ J) (g : Fine → ℝ) (f : J)
    (hf : ∀ z, z ∉ block[p] → f z = 0) (b d : Bool) (κ ν : Fin 4)
    (hF : ∀ u v : J, P0 u (F v) = P0 (F u) v)
    (hLie : ∀ u : J, ∀ z, F u z ∈ G.lieC) {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ u : J, (∀ z, u z ∈ G.lieC) → (∀ z, z ∉ block[y] → u z = 0) →
      physicalScalarBlockL2 p (physicalScalarDifference S U (!d) ν (physicalScalarDifference S U (!b) κ (F u))) ≤
        C * physicalScalarBlockL2 y u) :
    physicalScalarBlockL2 y (hmulL g (F (physicalScalarDifference S U b κ (physicalScalarDifference S U d ν f)))) ≤
      (C * ‖g‖) * physicalScalarBlockL2 p f := by
  let R := F * physicalScalarDifference S U b κ * physicalScalarDifference S U d ν
  let L := physicalScalarDifference S U (!d) ν * physicalScalarDifference S U (!b) κ * F
  have hPair (u : J) : P0 u (R f) = P0 (L u) f := by
    change P0 u (F (physicalScalarDifference S U b κ (physicalScalarDifference S U d ν f))) = _
    rw [hF, retained_walk_unit_trace_difference, retained_walk_unit_trace_difference]
    rfl
  exact retained_walk_unit_blockL2_weighted_transpose hG y p L R g f hf (fun z _ => hLie _ z) hC hPair hOut

/-- The transposed commutator inherits the block bound of its negative
transpose, with the real cutoff moved to the input. -/
theorem retained_walk_unit_blockL2_transposed_commutator [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (y p : Bp S) (E Ep : Module.End ℂ J) (g : Fine → ℝ) (f : J)
    (hf : ∀ z, z ∉ block[p] → f z = 0) (hEp : ∀ z ∈ block[y], Ep f z ∈ G.lieC)
    (hPair : ∀ u : J, P0 u (Ep f) = P0 (-E u) f)
    {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ u : J, (∀ z, u z ∈ G.lieC) → (∀ z, z ∉ block[y] → u z = 0) →
      physicalScalarBlockL2 p (E u) ≤ C * physicalScalarBlockL2 y u) :
    physicalScalarBlockL2 y (hmulL g (Ep f)) ≤ (C * ‖g‖) * physicalScalarBlockL2 p f := by
  refine retained_walk_unit_blockL2_weighted_transpose hG y p (-E) Ep g f hf hEp hC hPair ?_
  intro u hu huSupp
  have hNeg : physicalScalarBlockL2 p (-E u) ≤ physicalScalarBlockL2 p (E u) := by
    exact (retained_walk_unit_blockL2_of_pointwise p (-E u) (E u) zero_le_one (fun z _ => by
      change hs (-(E u z)) ≤ 1 * hs (E u z)
      rw [one_mul, SupportCont.hs_neg])).trans_eq (one_mul _)
  exact hNeg.trans (hE u hu huSupp)

end

end CoreLean.WalkLocal
