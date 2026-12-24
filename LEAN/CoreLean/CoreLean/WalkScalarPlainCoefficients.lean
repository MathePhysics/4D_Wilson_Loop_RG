module

public import CoreLean.WalkScalarHolderCoefficientUniform
public import CoreLean.WalkScalarDirichletMixedThreshold
public import CoreLean.WalkScalarDirichletL2Walk

@[expose] public section

/-! Uniform scalar coefficients for pointwise and Hilbert–Schmidt bounds. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox SFLocal
/-- The scalar value, first-order and Laplacian coefficients and the
unweighted part of the block (L^2) coefficients are bounded by one
constant at fixed lattice ratio. -/
theorem exists_scalar_walk_plain_coefficients (R : SeqDom) (N : ℕ) (C₁ C₂ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : SeqDom, S.L = R.L → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let δ := dsf0 S
      max 0 (scalarValueCoeff S N δ) ≤ B ∧
      Real.sqrt N * Cuw1 S S N δ α C₁ 0 * S.L ≤ B ∧
      scalarWalkLapCoeff S N δ α C₁ C₂ ≤ B ∧
      Csc S N * Real.exp (4 * δ) ≤ B ∧
      scalarWalkFirstL2Coeff S N δ C₁ ≤ B ∧
      2 * max 0 (KDDF S S N δ C₁ C₂) * (S.L : ℝ) ^ 2 ≤ B ∧
      scalarWalkSingleL2Coeff S N δ C₁ ≤ B := by
  let L := (R.L : ℝ)
  let δ := dsf0 R
  let K₁ := (776 * max C₁ 3 * L + 3) * L
  let K₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 4
  let CS := Csc R N
  let CN := 4 * N * L ^ 4
  let J := Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) K₁ ×ˢ Set.Icc (0 : ℝ) K₂)
  let F (x : ℝ × ℝ × ℝ) :=
    let lap := CDel R δ CS CN +
      4 * (x.2.1 * (1 + 2 * L * Real.exp (7 / 8 * δ * (L + 4))) * Cg R δ CS CN x.1 +
        x.2.2 * Cv R δ CS CN)
    let sec := K2s R N δ + Real.exp (2 * δ) * (CS * Real.exp (2 * δ)) * (24 * L * x.2.1 + x.2.2)
    max (max 0 (Real.sqrt N * lap)) (2 * max 0 sec * L ^ 2)
  have hF : ContinuousOn F J := by
    unfold F Cg
    dsimp only
    fun_prop
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact J).bddAbove_image hF
  obtain ⟨B₁, hB₁, hFirst⟩ := exists_uniform_scalar_first_walk_coeff R N 1 (1 / 2) (1 / 2) C₁ C₂ 2 4 1
    hC₂ (by norm_num) (by norm_num)
  obtain ⟨B₂, _, hB₂, _, hL2⟩ := scalar_walk_mixed_L2_coefficients R.L N hC₁ hC₂
  let V := max 0 (scalarValueCoeff R N δ)
  let K := max (8 * B₁) (B₁ * L)
  let B := max (max V (CS * Real.exp (4 * δ))) (max B₀ (max K B₂))
  have hB : 0 ≤ B := (le_max_left 0 _).trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B, hB, ?_⟩
  intro S hS α hα hα₁ d
  let M := (S.L : ℝ) ^ S.mM
  have hm : 1 ≤ M := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hm₀ : 0 < M := zero_lt_one.trans_le hm
  have hC : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hk₁ : Km1 S C₁ = K₁ / M := by simp only [Km1, K₁, L, hS, M]
  have hk₂ : Km2 S C₁ C₂ = K₂ / M := by simp only [Km2, K₂, L, hS, M]
  have hx : (α, Km1 S C₁, Km2 S C₁ C₂) ∈ J :=
    ⟨⟨hα, hα₁⟩, ⟨hk₁.symm ▸ div_nonneg hK₁ hm₀.le, hk₁.symm ▸ div_le_self hK₁ hm⟩,
      ⟨hk₂.symm ▸ div_nonneg hK₂ hm₀.le, hk₂.symm ▸ div_le_self hK₂ hm⟩⟩
  have hImage : F (α, Km1 S C₁, Km2 S C₁ C₂) ∈ F '' J := Set.mem_image_of_mem F hx
  have hUpper : F (α, Km1 S C₁, Km2 S C₁ C₂) ≤ B₀ := hB₀ hImage
  have hB₀' : B₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₂' : B₂ ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK' : K ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc (T : SeqDom) : T.toContSeq.L = T.L := rfl
  have hδ : d = δ := by simp only [d, δ, dsf0, hS]
  have hCs : Csc S N = CS := by simp only [CS, Csc, hS]
  have hV : max 0 (scalarValueCoeff S N d) = V := by
    simp only [V, scalarValueCoeff, hδ, Cv, Csc, SFBounds.C2, CTh, CF, Summation.ContSeq.c1, hc, hS]
  have h1 := ((scalar_first_holder_walk_coeff_controls_factors S S N (β := (1 / 2 : ℝ))
    (C₂ := C₂) hα hC₁ (show (1 : ℝ) ≤ 2 by norm_num)).1).trans
      (hFirst S S hS hS α (1 / 2) hα hα₁ le_rfl le_rfl)
  have h2 : max 0 (Real.sqrt N * Cuw2 S S N d α C₁ C₂) ≤ B₀ := by
    have he : max 0 (Real.sqrt N * Cuw2 S S N d α C₁ C₂) = max 0 (Real.sqrt N *
        (CDel R δ CS CN + 4 * (Km1 S C₁ * (1 + 2 * L * Real.exp (7 / 8 * δ * (L + 4))) *
          Cg R δ CS CN α + Km2 S C₁ C₂ * Cv R δ CS CN))) := by
      change max 0 (Real.sqrt N * (CDel S d (Csc S N) (4 * N * (S.L : ℝ) ^ 4) +
        4 * (Km1 S C₁ * (1 + 2 * S.L * Real.exp (7 / 8 * d * (S.L + 4))) *
          Cg S d (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α +
          Km2 S C₁ C₂ * Cv S d (Csc S N) (4 * N * (S.L : ℝ) ^ 4)))) = _
      simp only [hδ, L, CS, CN, CDel, Cg, Cv, Cd, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, hS]
    rw [he]
    exact (le_max_left _ _).trans hUpper
  have hLlap : scalarWalkLapCoeff S N d α C₁ C₂ ≤ B := by
    unfold scalarWalkLapCoeff
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _)]
    refine max_le hB (max_le (le_max_right 0 _ |>.trans (h2.trans hB₀')) ?_)
    rw [show Real.sqrt N * (8 * Cuw1 S S N d α C₁ 0) = 8 * (Real.sqrt N * Cuw1 S S N d α C₁ 0) by ring]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ((le_max_left _ _).trans hK')
  have hDDF : 2 * max 0 (KDDF S S N d C₁ C₂) * (S.L : ℝ) ^ 2 ≤ B₀ := by
    have he : KDDF S S N d C₁ C₂ =
        K2s R N δ + Real.exp (2 * δ) * (CS * Real.exp (2 * δ)) * (24 * L * Km1 S C₁ + Km2 S C₁ C₂) := by
      change K2s S N d + Real.exp (2 * d) * (Csc S N * Real.exp (2 * d)) *
        (24 * S.L * Km1 S C₁ + Km2 S C₁ C₂) = _
      simp only [hδ, L, CS, K2s, K2L, Kdd, K2Lb, KddSh, K2b, CF, Csc, Summation.ContSeq.c1, hc, hS]
    rw [he, hS]
    exact (le_max_right _ _).trans hUpper
  have hL2s := hL2 S hS
  refine ⟨?_, ?_, hLlap, ?_, hL2s.1.trans hB₂', hDDF.trans hB₀', hL2s.2.1.trans hB₂'⟩
  · exact hV.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  · calc
      _ ≤ B₁ * (S.L : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg S.L)
      _ = B₁ * L := by simp only [hS, L]
      _ ≤ B := (le_max_right _ _).trans hK'
  · rw [hCs, hδ]
    exact (le_max_right _ _).trans (le_max_left _ _)

end CoreLean.WalkLocal
