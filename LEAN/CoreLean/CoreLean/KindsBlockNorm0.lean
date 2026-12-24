module

public import CoreLean.KindsBlockNorm

@[expose] public section

/-! # The block norms of scalar sources and fields

`ObjKind.IsBlockNorm` for `sourceKind` (`[f]_y = max_{x ∈ Δ(y)}|f(x)|`) and `fieldKind β` (`N_y`, the field norm of
`def:block-bounds`(ii) of a `0`-form), the scalar forms of `sourceKind1_isBlockNorm` and `fieldKind1_isBlockNorm`. -/

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SmallFieldBlocks WalkLocal Transports

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The block norms of scalar sources.** -/
theorem sourceKind_isBlockNorm : (sourceKind (N := N) (S := S)).IsBlockNorm := by
  refine ⟨fun U f y => ?_, fun U c f y => ?_, fun U => ⟨1, fun f => ?_⟩⟩
  · show 0 ≤ sSup {t | ∃ x ∈ (Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 : Set _), t = ‖fun _ : Unit => f x‖}
    exact Real.sSup_nonneg (by rintro t ⟨x, -, rfl⟩; exact norm_nonneg _)
  · show sSup {t | ∃ x ∈ (Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 : Set _), t = ‖fun _ : Unit => (c • f) x‖} =
      ‖c‖ * sSup {t | ∃ x ∈ (Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 : Set _), t = ‖fun _ : Unit => f x‖}
    exact sSup_scale (fun x => x ∈ (Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 : Set _))
      (fun x => ‖fun _ : Unit => f x‖) (fun x => ‖fun _ : Unit => (c • f) x‖) ‖c‖ (norm_nonneg c) fun x => by
        rw [show (fun _ : Unit => (c • f) x) = c • fun _ : Unit => f x from rfl, norm_smul]
  · rw [one_mul]
    have hnn : ∀ y : Bp S, 0 ≤ (sourceKind (N := N) (S := S)).blk U f y := fun y =>
      Real.sSup_nonneg (by rintro t ⟨x, -, rfl⟩; exact norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ => hnn y)).mpr fun x => ?_
    let y₀ : Bp S := ⟨bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩
    have h1 : ‖f x‖ ≤ (sourceKind (N := N) (S := S)).blk U f y₀ := by
      have hb : BddAbove {t | ∃ x' ∈ (Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1 : Set _),
          t = ‖fun _ : Unit => f x'‖} := by
        obtain ⟨M, hM⟩ := bdd_of_finset (Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1)
          (fun x' => ‖fun _ : Unit => f x'‖)
        exact ⟨M, fun t ht => hM (by obtain ⟨x', hx', rfl⟩ := ht; exact ⟨x', hx', rfl⟩)⟩
      have hle := le_csSup hb ⟨x, SFBounds.mem_blk_bc S x, rfl⟩
      exact (norm_le_pi_norm (fun _ : Unit => f x) ()).trans hle
    exact h1.trans (Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ y₀))

/-- **The block norms of scalar fields** (`N_y` of a `0`-form). -/
theorem fieldKind_isBlockNorm (β : ℝ) : (fieldKind (N := N) (S := S) β).IsBlockNorm := by
  have hsp : ∀ y : Bp S, 0 < a0 S * aB S y := fun y => mul_pos (a0_pos S) (aB_pos S y)
  have hA0 : ∀ U (u : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
      0 ≤ sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, t = (a0 S * aB S y)⁻¹ * ‖fun _ : Fin 1 => u x‖ +
        ‖fun j : Fin 1 × Fin 4 => Dfw (a0 S : ℂ) U j.2 u x‖} := fun U u y =>
    Real.sSup_nonneg (by
      rintro t ⟨x, -, rfl⟩
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr (hsp y).le) (norm_nonneg _)) (norm_nonneg _))
  have hH0 : ∀ (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
      0 ≤ sSup {t | ∃ j : Fin 1 × Fin 4, ∃ x x' γ,
        Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
        IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
          ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 u x') - Dfw (a0 S : ℂ) U j.2 u x‖} := fun U u y =>
    Real.sSup_nonneg (by
      rintro t ⟨j, x, x', γ, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _) (norm_nonneg _))
  refine ⟨fun U u y => ?_, fun U c u y => ?_, fun U => ?_⟩
  · exact add_nonneg (hA0 U u y) (hH0 U u y)
  · show sSup _ + sSup _ = ‖c‖ * (sSup _ + sSup _)
    rw [mul_add]
    congr 1
    · refine sSup_scale (fun x => x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) _ _ ‖c‖ (norm_nonneg c)
        fun x => ?_
      have e1 : (fun _ : Fin 1 => (c • u) x) = c • fun _ : Fin 1 => u x := rfl
      have e2 : (fun j : Fin 1 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (c • u) x) =
          c • fun j : Fin 1 × Fin 4 => Dfw (a0 S : ℂ) U j.2 u x := by
        funext j
        rw [Dfw_smul]
        rfl
      simp only [e1, e2, norm_smul]
      ring
    · have e : ∀ (j : Fin 1 × Fin 4) (x : Site (SequenceAverages.N0 S)),
          Dfw (a0 S : ℂ) U j.2 (c • u) x = c • Dfw (a0 S : ℂ) U j.2 u x := fun j x => by
        rw [Dfw_smul]
        rfl
      have hset : {t | ∃ j : Fin 1 × Fin 4, ∃ x x' γ,
          Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
          IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
            ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 (c • u) x') - Dfw (a0 S : ℂ) U j.2 (c • u) x‖} =
          ‖c‖ • {t | ∃ j : Fin 1 × Fin 4, ∃ x x' γ,
          Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
          IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
            ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 u x') - Dfw (a0 S : ℂ) U j.2 u x‖} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul, e, Ad_smul, ← smul_sub, norm_smul]
        constructor
        · rintro ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩
          exact ⟨_, ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨j, x, x', γ, h1, h2, h3, h4, rfl⟩, rfl⟩
          exact ⟨j, x, x', γ, h1, h2, h3, h4, by ring⟩
      rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]
  · -- `‖u‖ ≤ (Σ_y a_y)Σ_y N_y(u)`
    refine ⟨∑ y : Bp S, a0 S * aB S y, fun u => ?_⟩
    have hnn : ∀ y : Bp S, 0 ≤ (fieldKind (N := N) (S := S) β).blk U u y := fun y =>
      add_nonneg (hA0 U u y) (hH0 U u y)
    have hC : 0 ≤ ∑ y : Bp S, a0 S * aB S y := Finset.sum_nonneg fun y _ => (hsp y).le
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.sum_nonneg fun y _ => hnn y))).mpr fun x => ?_
    let y₀ : Bp S := ⟨bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩
    have h1 : (a0 S * aB S y₀)⁻¹ * ‖fun _ : Fin 1 => u x‖ ≤ (fieldKind (N := N) (S := S) β).blk U u y₀ := by
      have hle := le_csSup (bdd_of_finset (Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1)
        (fun x => (a0 S * aB S y₀)⁻¹ * ‖fun _ : Fin 1 => u x‖ +
          ‖fun j : Fin 1 × Fin 4 => Dfw (a0 S : ℂ) U j.2 u x‖)) ⟨x, SFBounds.mem_blk_bc S x, rfl⟩
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hle.trans (le_add_of_nonneg_right (hH0 U u y₀)))
    have h2 : ‖fun _ : Fin 1 => u x‖ ≤ (a0 S * aB S y₀) * (fieldKind (N := N) (S := S) β).blk U u y₀ := by
      have := mul_le_mul_of_nonneg_left h1 (hsp y₀).le
      rwa [← mul_assoc, mul_inv_cancel₀ (hsp y₀).ne', one_mul] at this
    calc ‖u x‖ ≤ ‖fun _ : Fin 1 => u x‖ := norm_le_pi_norm (fun _ : Fin 1 => u x) 0
      _ ≤ (a0 S * aB S y₀) * (fieldKind (N := N) (S := S) β).blk U u y₀ := h2
      _ ≤ (∑ y : Bp S, a0 S * aB S y) * ∑ y, (fieldKind (N := N) (S := S) β).blk U u y :=
        mul_le_mul (Finset.single_le_sum (fun y _ => (hsp y).le) (Finset.mem_univ y₀))
          (Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ y₀)) (hnn y₀) hC

end WalkFamilies
end CoreLean

end
