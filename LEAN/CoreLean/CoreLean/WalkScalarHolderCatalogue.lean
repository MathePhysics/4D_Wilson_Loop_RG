module

public import CoreLean.WalkScalarMixedCoefficientUniform
public import CoreLean.WalkScalarTransposeCoefficientUniform

@[expose] public section

/-! Common coefficients for the three scalar Hölder profiles. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox
/-- At a fixed lattice ratio, the one-sided coefficients depend on the
upper output exponent and the mixed coefficients depend also on the
positive margin for the source exponent. The step coefficient is shared
by all three profiles. -/
theorem exists_scalar_walk_holder_catalogue (R : SeqDom) (N : ℕ)
    (C₁ C₂ C_w : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC_w : 0 < C_w) :
    ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ K : ℝ, 0 ≤ K ∧
      (∀ (T S : SeqDom), T.L = R.L → S.L = R.L → ∀ α β : ℝ, 0 ≤ α → α ≤ 1 →
        1 / 2 ≤ β → β ≤ max β₀ (1 / 2) →
        0 ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 →
        let b := (C_w / S.toContSeq.c1 (3 / 8) (dsf0 S)) / (S.L : ℝ) ^ S.mM
        Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L ≤ K ∧
        scalarFirstHolderWalkCoeff T S N α β C₁ C₂ 2 4 1 ≤ K ∧
        scalarTransposeHolderWalkCoeff S N α β C₁ C₂ b 4 1 ≤ K) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (T S : SeqDom),
        T.L = R.L → S.L = R.L → ∀ α β γ : ℝ, 0 ≤ α → α ≤ 1 →
          min ε (1 / 2) ≤ β → β ≤ max β₀ (1 / 2) → ε ≤ γ →
          let B_w := C_w / S.toContSeq.c1 (3 / 8) (dsf0 S)
          scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w ≤ K' ∧
          scalarMixedHolderWalkCoeff T S N α β γ C₁ C₂ B_w 2 4 1 ≤ K' := by
  intro β₀ hβ₀ hβ₁
  let hi := max β₀ (1 / 2)
  have hhi : hi < 1 := max_lt hβ₁ (by norm_num)
  have hhalf : (1 / 2 : ℝ) ≤ hi := le_max_right _ _
  obtain ⟨K₀, hK₀, hFirst⟩ := exists_uniform_scalar_first_walk_coeff R N 1 (1 / 2) hi C₁ C₂ 2 4 1 hC₂
    (by norm_num) hhi
  let c := R.toContSeq.c1 (3 / 8) (dsf0 R)
  let b₀ := C_w / c
  have hc : 0 < c := by
    have hδ := dsf0_pos R
    have hL : (0 : ℝ) < R.toContSeq.L := by change (0 : ℝ) < R.L; exact_mod_cast R.Lpos
    dsimp only [c, Summation.ContSeq.c1]
    positivity
  have hb₀ : 0 < b₀ := div_pos hC_w hc
  have hcEq (S : SeqDom) (hS : S.L = R.L) : S.toContSeq.c1 (3 / 8) (dsf0 S) = c := by
    have hδ : dsf0 S = dsf0 R := by simp only [dsf0, hS]
    rw [hδ, c1_congr hS]
  let J₀ := K₀ * (R.L : ℝ)
  have hJ (S : SeqDom) (hS : S.L = R.L) (α : ℝ) (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
      Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L ≤ J₀ := by
    have hCoeff := hFirst S S hS hS α (1 / 2) hα hα₁ le_rfl hhalf
    have h := (scalar_first_holder_walk_coeff_controls_factors S S N (β := (1 / 2 : ℝ))
      (C₂ := C₂) hα hC₁ (show (1 : ℝ) ≤ 2 by norm_num)).1.trans hCoeff
    exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg S.L)).trans_eq (by simp only [J₀, hS])
  obtain ⟨K₁, hK₁, hTranspose⟩ :=
    exists_uniform_scalar_transpose_walk_coeff R N 1 (1 / 2) hi C₁ C₂ b₀ J₀ hC₁ hb₀ (by norm_num) hhi
  let K := max J₀ (max K₀ K₁)
  refine ⟨K, (by dsimp only [J₀]; positivity : 0 ≤ J₀).trans (le_max_left _ _), ?_, ?_⟩
  · intro T S hT hS α β hα hα₁ hβ hβu hρ b
    have h := hTranspose S hS α β hα hα₁ hβ hβu (hJ S hS α hα hα₁) hρ
    have hb : b = b₀ / (S.L : ℝ) ^ S.mM := by dsimp only [b, b₀]; rw [hcEq S hS]
    rw [hb]
    exact ⟨(hJ S hS α hα hα₁).trans (le_max_left _ _),
      (hFirst T S hT hS α β hα hα₁ hβ hβu).trans ((le_max_left _ _).trans (le_max_right _ _)),
      h.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · intro ε hε
    let lo := min ε (1 / 2)
    obtain ⟨K', hK', hMixed⟩ := exists_uniform_scalar_mixed_walk_coeff R N 1 lo hi C₁ C₂ b₀ 2
      zero_le_one hC₁ hC₂ hb₀ (by norm_num) (lt_min hε (by norm_num)) (min_le_right _ _) hhalf hhi
    refine ⟨K', hK', ?_⟩
    intro T S hT hS α β γ hα hα₁ hβl hβu hγ B_w
    have hb : B_w = b₀ := by dsimp only [B_w, b₀]; rw [hcEq S hS]
    rw [hb]
    exact hMixed T S hT hS α β γ hα hα₁ hβl hβu ((min_le_left _ _).trans hγ)

end CoreLean.WalkLocal
