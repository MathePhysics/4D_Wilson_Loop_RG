import CoreLean.Algebra
import CoreLean.OpNorm
import CoreLean.WalkProjI

/-! The operator norm loss for transposition in the trace pairing. -/

namespace CoreLean.WalkLocal

open Matrix
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Transposing a map on the complexified Lie algebra in the trace
pairing increases the operator-norm bound by at most `N`. -/
theorem trace_transpose_lieC_norm_le {G : GaugeGroup N} (L R : Mat →ₗ[ℂ] Mat)
    {K : ℝ} (hK : 0 ≤ K)
    (hpair : ∀ W ∈ G.lieC, ∀ Z ∈ G.lieC, ntr (W * R Z) = ntr (L W * Z))
    (hL : ∀ W ∈ G.lieC, ‖L W‖ ≤ K * ‖W‖)
    (Z : Mat) (hZ : Z ∈ G.lieC) (hRZ : R Z ∈ G.lieC) :
    ‖R Z‖ ≤ (N : ℝ) * K * ‖Z‖ := by
  let X := R Z
  let W := Xᴴ
  let n := Real.sqrt (N : ℝ)
  have hW : W ∈ G.lieC := G.conjTranspose_mem_lieC hRZ
  have hTrace : hs X ^ 2 ≤ ‖ntr (L W * Z)‖ := by
    rw [← hpair W hW Z hZ, hs_sq]
    exact Complex.re_le_norm (ntr (W * X))
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hN : 0 < N := NeZero.pos N
  have hWNorm : ‖W‖ ≤ n * hs X := by
    refine (opNorm_le_sqrt_mul_hs W).trans_eq ?_
    rw [show hs W = hs X from hs_conjTranspose X]
  have hsq : hs X * hs X ≤ hs X * (n * K * ‖Z‖) := by
    calc
      hs X * hs X = hs X ^ 2 := (pow_two _).symm
      _ ≤ ‖ntr (L W * Z)‖ := hTrace
      _ ≤ hs (L W) * hs Z := norm_ntr_mul_le _ _
      _ ≤ ‖L W‖ * ‖Z‖ := mul_le_mul (hs_le_opNorm hN _) (hs_le_opNorm hN _)
        (hs_nonneg _) (norm_nonneg _)
      _ ≤ (K * ‖W‖) * ‖Z‖ := mul_le_mul_of_nonneg_right (hL W hW) (norm_nonneg _)
      _ ≤ (K * (n * hs X)) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWNorm hK) (norm_nonneg _)
      _ = _ := by ring
  have hsmall : hs X ≤ n * K * ‖Z‖ := by
    by_cases h : 0 < hs X
    · exact (mul_le_mul_iff_right₀ h).mp hsq
    · exact (le_of_not_gt h).trans (mul_nonneg (mul_nonneg hn hK) (norm_nonneg _))
  calc
    ‖R Z‖ ≤ n * hs X := opNorm_le_sqrt_mul_hs X
    _ ≤ n * (n * K * ‖Z‖) := mul_le_mul_of_nonneg_left hsmall hn
    _ = n ^ 2 * K * ‖Z‖ := by ring
    _ = _ := by rw [show n ^ 2 = (N : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]

section Pairings

open Lattices SmallFieldBlocks SFBounds SequenceOperators SequenceIndex ConcretePairing

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "a" => SequenceAverages.a0 S

omit [NeZero N] in
/-- Testing against a site datum picks out the fine pairing weight. -/
theorem fine_pair_single_right (f : Form) (x : Fine) (Z : Mat) :
    pairForm0 (a : ℂ) f (Pi.single x Z) = (a : ℂ) ^ 4 * ntr (f x * Z) := by
  classical
  rw [wpair_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro z _ hzx
    rw [Pi.single_eq_of_ne hzx, mul_zero]
    simp [ntr]

omit [NeZero N] in
set_option maxHeartbeats 1300000 in
-- Translate the sum on the dependent block index to the sum on the determining sites.
/-- Testing the block transpose against a one-block datum picks out
the physical block pairing weight. -/
theorem block_transpose_single_pair (U : Config N (SequenceAverages.N0 S))
    (p : Bp S) (Z : Mat) (f : Form) :
    pairForm0 (a : ℂ) (Qsd S U (Pi.single p.1 Z)) f =
      ((a * aB S p : ℝ) : ℂ) ^ 4 * ntr (Z * Qd S U f p.1) := by
  classical
  let Q := Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
  have hp : Qd S U f p.1 = Q f (toBP S p.1 p.2) := by
    change extB S (Q f) p.1 = _
    rw [extB, dite_eq_left p.2]
  change pairForm0 (a : ℂ)
    (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S (Pi.single p.1 Z))) f = _
  rw [QpseqStar_spec, hp]
  simp only [pairB, CriticalConcrete.pairF, wpair_apply]
  rw [sum_BPt, Finset.sum_eq_single p.1]
  · rw [dite_eq_left p.2]
    change _ * ntr ((Pi.single p.1 Z : Form) (ptOfBP S (toBP S p.1 p.2)) *
      Q f (toBP S p.1 p.2)) = _
    rw [ptOfBP_toBP, Pi.single_eq_same]
    have hay : ((toBP S p.1 p.2).ay : ℝ) = aB S p * a := rfl
    rw [hay, mul_comm (aB S p) a, Complex.ofReal_pow]
  · intro z hz hne
    rw [dite_eq_left hz]
    change _ * ntr ((Pi.single p.1 Z : Form) (ptOfBP S (toBP S z hz)) *
      Q f (toBP S z hz)) = 0
    rw [ptOfBP_toBP, Pi.single_eq_of_ne hne, zero_mul]
    simp [ntr]
  · intro hp'
    exact (hp' p.2).elim

open SmallFieldDecay CompressedInverse in
set_option maxHeartbeats 1700000 in
-- The fine trace pairing and the physical pairing differ by the common fine volume.
/-- The physical scalar inverse is trace-symmetric on the retained
Dirichlet domain. -/
theorem retained_Gp_pair_symm {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq U (Wf S U))))
    (f g : Form) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    pairForm0 (a : ℂ) (F f) g = pairForm0 (a : ℂ) f (F g) := by
  intro F
  let π : Module.End ℂ Form := piF0 hG Set.univ
  let G' := Gp' S.toDomSeq U (Wf S U) D
  have hweight (u v : Form) : pairForm0 (a : ℂ) u v = (a : ℂ) ^ 4 * P0 u v := by
    simp only [pairForm0, P0, wpair_apply, Finset.mul_sum, a1]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast
    ring
  have hπs (u v : Form) : P0 (π u) v = P0 u (π v) := by
    have hπx (w : Form) (x : Fine) : π w x = piProj hG (w x) := by simp [π, piF0]
    simp only [P0, wpair_apply, hπx]
    exact Finset.sum_congr rfl fun x _ => by rw [ntr_proj_symm hG]
  have hπD (u : Form) : π (piD D u) = piD D (π u) := by
    funext x
    by_cases hx : x ∈ D
    · simp [π, piF0, piD_apply, hx]
    · have hz : piProj hG (0 : Mat) = 0 := by
        simpa using proj_smul hG (0 : ℂ) (0 : Mat)
      simp [π, piF0, piD_apply, hx, hz]
  have hπG (u : Form) : π (G' u) = G' (π u) := commute_cinv π _ _ hπD hcomm hK u
  have hF (u : Form) : F u = (a : ℂ) ^ 2 • π (G' u) := by
    dsimp only [F]
    rw [Gp_eq S hG U D hcomm hK]
    rfl
  rw [hF, hF, hweight, hweight, LinearMap.map_smul₂, map_smul, hπs,
    Gp'_symm S.toDomSeq U (Wf S U) D hK, ← hπG]

open SmallFieldDecay CompressedInverse in
set_option maxHeartbeats 1700000 in
-- Pair the fine and block test data before dividing by their respective volumes.
/-- The weighted evaluations of the right and left projection factors
are transposes in the matrix trace pairing. -/
theorem retained_projection_trace_pair
    {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (D : Set Fine)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS S.toDomSeq U (Wf S U))))
    (L R : Module.End ℂ Form)
    (hLR : ∀ u v : Form, pairForm0 (a : ℂ) u (R v) = pairForm0 (a : ℂ) (L u) v)
    (p : Bp S) (x : Fine) (W Z : Mat) :
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    ntr (W * (((a ^ (-4 : ℤ) : ℝ) : ℂ) • Qd S U (F (R (Pi.single x Z))) p.1)) =
      ntr (((((a * aB S p) ^ (-4 : ℤ) : ℝ) : ℂ) •
        L (F (Qsd S U (Pi.single p.1 W))) x) * Z) := by
  classical
  intro F
  let f : Form := Pi.single x Z
  let u := Qsd S U (Pi.single p.1 W)
  let A := (a : ℂ) ^ 4
  let B := ((a * aB S p : ℝ) : ℂ) ^ 4
  let q := ntr (W * Qd S U (F (R f)) p.1)
  let k := ntr (L (F u) x * Z)
  have h := block_transpose_single_pair U p W (F (R f))
  change pairForm0 (a : ℂ) u (F (R f)) = B * q at h
  have hSym := retained_Gp_pair_symm hG U D hcomm hK u (R f)
  change pairForm0 (a : ℂ) (F u) (R f) = pairForm0 (a : ℂ) u (F (R f)) at hSym
  rw [← hSym, hLR, fine_pair_single_right (L (F u)) x Z] at h
  change A * k = B * q at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, ntr_smul, _root_.zpow_neg, Complex.ofReal_inv]
  change (((a ^ (4 : ℕ) : ℝ) : ℂ))⁻¹ * q =
    ((((a * aB S p) ^ (4 : ℕ) : ℝ) : ℂ))⁻¹ * k
  simp only [Complex.ofReal_pow]
  change A⁻¹ * q = B⁻¹ * k
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hb : ((a * aB S p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)).ne'
  have hA : A ≠ 0 := pow_ne_zero _ ha
  have hB : B ≠ 0 := pow_ne_zero _ hb
  apply mul_left_cancel₀ (mul_ne_zero hA hB)
  calc
    (A * B) * (A⁻¹ * q) = B * q := by field_simp [hA]
    _ = A * k := h.symm
    _ = (A * B) * (B⁻¹ * k) := by field_simp [hB]

end Pairings

end CoreLean.WalkLocal
