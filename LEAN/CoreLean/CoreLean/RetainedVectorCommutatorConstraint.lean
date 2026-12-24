module

public import CoreLean.RetainedVectorCommutatorGeometry
public import CoreLean.WalkVectorDirichletConstraintL2

@[expose] public section

/-! The constraint contribution to the retained vector commutator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
-- Elaborate the physical spacing in the constraint commutator formula.
/-- The physical averaging constraint costs the inverse spacing of the
input bond. The kernel witness may be enlarged to at least sixteen. -/
theorem retained_vector_constraint_commutator_bound
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (A : Forms)
    (μ : Fin 4) (x : Fine) {m M C_Q : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (hC_Q : 16 ≤ C_Q)
    (hLip : ∀ x z, |h x - h z| ≤ a0 S * m * (Blocks.dinf x z : ℝ))
    (hQ : ∀ (v : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U v q‖ ≤ 2 * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖v b.2 b.1‖)
    (hVal : ∀ ν z, ‖A ν z‖ ≤ M) :
    ‖constraintCutoffComm U h A μ x‖ ≤
      2^7 * N * C_Q * m * (sp S.L S.k (S.toDomSeq.sc x))⁻¹ * M := by
  classical
  let a := a0 S
  let u := (S.L : ℝ)^S.toDomSeq.sc x
  let E := (QB S).filter fun q => (x, μ) ∈ Bq S q.1 q.2.1 q.2.2
  let η (q : ℕ × Fine × Fin 4) := 2 * a * m * (S.L : ℝ)^q.1
  have ha : 0 < a := a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hu : 0 < u := pow_pos hL _
  have hη (q : ℕ × Fine × Fin 4) (_ : q ∈ QB S) (_ : (x, μ) ∈ Bq S q.1 q.2.1 q.2.2)
      (b : Fine × Fin 4) (hb : b ∈ Bq S q.1 q.2.1 q.2.2) : |h b.1 - h q.2.1| ≤ η q := by
    have hd : (Blocks.dinf b.1 q.2.1 : ℝ) ≤ 2 * (S.L : ℝ)^q.1 := by
      exact_mod_cast (dinf_Xc S (Finset.mem_filter.mp hb).2.1).1
    refine (hLip _ _).trans ((mul_le_mul_of_nonneg_left hd (mul_nonneg ha.le hm)).trans_eq ?_)
    dsimp only [η]
    ring
  have hMain := comm_constraint_bound S U 1 h A μ x (by norm_num) hM η hQ hη
    (fun _ _ _ b _ => hVal b.2 b.1)
  let B := 128 * (N : ℝ) * m * (a * u)⁻¹ * M
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  change ‖((h x : ℝ) : ℂ) •
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        U 1 A μ x -
      SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
        U 1 (fun ν z => ((h z : ℝ) : ℂ) • A ν z) μ x‖ ≤ _
  refine hMain.trans ?_
  change (N : ℝ) * ‖(1 : ℂ)‖ * (a^2)⁻¹ *
    (∑ q ∈ E, ((S.L : ℝ)^q.1)^2 * (((S.L : ℝ)^q.1)^4)⁻¹ * (16 * 2^2 * η q * M)) ≤ _
  rw [norm_one, mul_one, Finset.mul_sum]
  calc
    _ ≤ ∑ _q ∈ E, B := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq, hb⟩ := Finset.mem_filter.mp hq
      have hScale := (retained_vector_constraint_box_scale hRM hq hb).1
      have hw : 0 < (S.L : ℝ)^q.1 := pow_pos hL _
      have hp : u ≤ (S.L : ℝ)^q.1 := pow_le_pow_right₀ hL₁ hScale
      have hInv : ((S.L : ℝ)^q.1)⁻¹ ≤ u⁻¹ := inv_anti₀ hu hp
      calc
        _ = (128 * (N : ℝ) * m * a⁻¹ * M) * ((S.L : ℝ)^q.1)⁻¹ := by
          dsimp only [η]
          field_simp [ha.ne', hw.ne']; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (by
          dsimp only [B]
          rw [mul_inv]
          ring)
    _ = (E.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * B := mul_le_mul_of_nonneg_right
      (by exact_mod_cast retained_vector_constraint_box_count hRM x μ) hB
    _ = 2^7 * (N : ℝ) * 16 * m * (sp S.L S.k (S.toDomSeq.sc x))⁻¹ * M := by
      have hsp : a * u = sp S.L S.k (S.toDomSeq.sc x) := mul_comm _ _
      dsimp only [B]
      rw [hsp]
      ring
    _ ≤ _ := by
      gcongr
      exact inv_nonneg.mpr (Lattices.sp_pos S.Lpos _).le

/-- Both kernel estimates remain valid with the enlarged witness, with
the same threshold on the input configuration. -/
theorem retained_vector_kernel_witness {C_Q W₁ W₂ B₁ B₂ : ℝ}
    (h₁ : 0 ≤ W₁) (h₂ : 0 ≤ W₂) (hB₁ : B₁ ≤ C_Q * W₁) (hB₂ : B₂ ≤ C_Q * W₂) :
    16 ≤ max C_Q 16 ∧ B₁ ≤ max C_Q 16 * W₁ ∧ B₂ ≤ max C_Q 16 * W₂ :=
  ⟨le_max_right _ _, hB₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁),
    hB₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h₂)⟩

end

end CoreLean.WalkLocal
