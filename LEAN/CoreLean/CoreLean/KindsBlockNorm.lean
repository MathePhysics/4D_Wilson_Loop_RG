module

public import CoreLean.WalkLemmaStatements

@[expose] public section

/-! # The block norms of sources and fields

`ObjKind.IsBlockNorm` for `sourceKind1` (`[f]_y = max_{x ∈ Δ(y)}|f(x)|`) and `fieldKind1 β` (`N_y`, the values with the
spacing, the differences, and their Hölder quotients): nonnegative, homogeneous, and `‖f‖ ≤ CΣ_y[f]_y` (every site
lies in the block of its block point, `mem_blk_bc`). -/

open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SmallFieldBlocks WalkLocal Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
lemma Dfw_smul (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4) (c : ℂ)
    (l : Form0 N (SequenceAverages.N0 S)) : Dfw a U μ (c • l) = c • Dfw a U μ l := by
  funext x
  simp only [Dfw, Pi.smul_apply, Ad_smul, ← smul_sub]
  rw [smul_comm]

lemma bdd_of_finset {α : Type*} (B : Finset α) (g : α → ℝ) : BddAbove {t | ∃ x ∈ B, t = g x} :=
  ((B.finite_toSet.image g).subset (by rintro t ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)).bddAbove

/-- The scaling of a supremum of a family of numbers each multiplied by `‖c‖`. -/
lemma sSup_scale {α : Type*} (P : α → Prop) (g g' : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ x, g' x = c * g x) :
    sSup {t | ∃ x, P x ∧ t = g' x} = c * sSup {t | ∃ x, P x ∧ t = g x} := by
  have e : {t | ∃ x, P x ∧ t = g' x} = c • {t | ∃ x, P x ∧ t = g x} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨g x, ⟨x, hx, rfl⟩, (h x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (h x).symm⟩
  rw [e, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- **The block norms of sources.** -/
theorem sourceKind1_isBlockNorm : (sourceKind1 (N := N) (S := S)).IsBlockNorm := by
  refine ⟨fun U f y => ?_, fun U c f y => ?_, fun U => ⟨1, fun f => ?_⟩⟩
  · show 0 ≤ sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, t = ‖fun i => f i x‖}
    exact Real.sSup_nonneg (by rintro t ⟨x, -, rfl⟩; exact norm_nonneg _)
  · show sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, t = ‖fun i => (c • f) i x‖} =
      ‖c‖ * sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, t = ‖fun i => f i x‖}
    exact sSup_scale (fun x => x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (fun x => ‖fun i => f i x‖)
      (fun x => ‖fun i => (c • f) i x‖) ‖c‖ (norm_nonneg c) fun x => by
        rw [show (fun i => (c • f) i x) = c • fun i => f i x from rfl, norm_smul]
  · rw [one_mul]
    have hnn : ∀ y : Bp S, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y := fun y =>
      Real.sSup_nonneg (by rintro t ⟨x, -, rfl⟩; exact norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ => hnn y)).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ => hnn y)).mpr fun x => ?_
    let y₀ : Bp S := ⟨bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩
    have h1 : ‖f i x‖ ≤ (sourceKind1 (N := N) (S := S)).blk U f y₀ :=
      (norm_le_pi_norm (fun i => f i x) i).trans
        (le_csSup (bdd_of_finset _ _) ⟨x, SFBounds.mem_blk_bc S x, rfl⟩)
    exact h1.trans (Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ y₀))

/-- **The block norms of fields.** -/
theorem fieldKind1_isBlockNorm (β : ℝ) : (fieldKind1 (N := N) (S := S) β).IsBlockNorm := by
  have hsp : ∀ y : Bp S, 0 < a0 S * aB S y := fun y => mul_pos (a0_pos S) (aB_pos S y)
  -- the two suprema
  have hA0 : ∀ U (u : Form1 N (SequenceAverages.N0 S)) (y : Bp S),
      0 ≤ sSup {t | ∃ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, t = (a0 S * aB S y)⁻¹ * ‖fun i => u i x‖ +
        ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖} := fun U u y =>
    Real.sSup_nonneg (by
      rintro t ⟨x, -, rfl⟩
      exact add_nonneg (mul_nonneg (inv_nonneg.mpr (hsp y).le) (norm_nonneg _)) (norm_nonneg _))
  have hH0 : ∀ (U : Config N (SequenceAverages.N0 S)) (u : Form1 N (SequenceAverages.N0 S)) (y : Bp S),
      0 ≤ sSup {t | ∃ j : Fin 4 × Fin 4, ∃ x x' γ,
        Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
        IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
          ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 (u j.1) x') - Dfw (a0 S : ℂ) U j.2 (u j.1) x‖} := fun U u y =>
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
      have e1 : (fun i => (c • u) i x) = c • fun i => u i x := rfl
      have e2 : (fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 ((c • u) j.1) x) =
          c • fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x := by
        funext j
        show Dfw (a0 S : ℂ) U j.2 (c • u j.1) x = c • Dfw (a0 S : ℂ) U j.2 (u j.1) x
        rw [Dfw_smul]
        rfl
      simp only [e1, e2, norm_smul]
      ring
    · have e : ∀ (j : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)),
          Dfw (a0 S : ℂ) U j.2 ((c • u) j.1) x = c • Dfw (a0 S : ℂ) U j.2 (u j.1) x := fun j x => by
        show Dfw (a0 S : ℂ) U j.2 (c • u j.1) x = c • Dfw (a0 S : ℂ) U j.2 (u j.1) x
        rw [Dfw_smul]
        rfl
      have hset : {t | ∃ j : Fin 4 × Fin 4, ∃ x x' γ,
          Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
          IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
            ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 ((c • u) j.1) x') - Dfw (a0 S : ℂ) U j.2 ((c • u) j.1) x‖} =
          ‖c‖ • {t | ∃ j : Fin 4 × Fin 4, ∃ x x' γ,
          Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
          IsShortest x x' γ ∧ t = ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) *
            ‖Ad (U.hol γ) (Dfw (a0 S : ℂ) U j.2 (u j.1) x') - Dfw (a0 S : ℂ) U j.2 (u j.1) x‖} := by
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
    have hnn : ∀ y : Bp S, 0 ≤ (fieldKind1 (N := N) (S := S) β).blk U u y := fun y =>
      add_nonneg (hA0 U u y) (hH0 U u y)
    have hC : 0 ≤ ∑ y : Bp S, a0 S * aB S y := Finset.sum_nonneg fun y _ => (hsp y).le
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.sum_nonneg fun y _ => hnn y))).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Finset.sum_nonneg fun y _ => hnn y))).mpr fun x => ?_
    let y₀ : Bp S := ⟨bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩
    have h1 : (a0 S * aB S y₀)⁻¹ * ‖fun i => u i x‖ ≤ (fieldKind1 (N := N) (S := S) β).blk U u y₀ := by
      have hle := le_csSup (bdd_of_finset (Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1)
        (fun x => (a0 S * aB S y₀)⁻¹ * ‖fun i => u i x‖ +
          ‖fun j : Fin 4 × Fin 4 => Dfw (a0 S : ℂ) U j.2 (u j.1) x‖)) ⟨x, SFBounds.mem_blk_bc S x, rfl⟩
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hle.trans (le_add_of_nonneg_right (hH0 U u y₀)))
    have h2 : ‖fun i => u i x‖ ≤ (a0 S * aB S y₀) * (fieldKind1 (N := N) (S := S) β).blk U u y₀ := by
      have := mul_le_mul_of_nonneg_left h1 (hsp y₀).le
      rwa [← mul_assoc, mul_inv_cancel₀ (hsp y₀).ne', one_mul] at this
    calc ‖u i x‖ ≤ ‖fun i => u i x‖ := norm_le_pi_norm (fun i => u i x) i
      _ ≤ (a0 S * aB S y₀) * (fieldKind1 (N := N) (S := S) β).blk U u y₀ := h2
      _ ≤ (∑ y : Bp S, a0 S * aB S y) * ∑ y, (fieldKind1 (N := N) (S := S) β).blk U u y :=
        mul_le_mul (Finset.single_le_sum (fun y _ => (hsp y).le) (Finset.mem_univ y₀))
          (Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ y₀)) (hnn y₀) hC

end WalkFamilies
end CoreLean

end
