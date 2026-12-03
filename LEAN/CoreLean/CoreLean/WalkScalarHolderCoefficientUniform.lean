import CoreLean.WalkScalarDirichletHolderAll
import CoreLean.WalkVectorDirichletMixedHolderConstants

/-! Uniform scalar Holder coefficients on closed positive-exponent intervals. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox SFLocal

set_option maxHeartbeats 1350000 in
-- On an interior exponent interval the local difference coefficient is continuous.
/-- A uniform first-factor Holder coefficient on a compact range of
exponents, field strengths, and cutoff constants. -/
theorem exists_uniform_scalar_first_holder_coeff (T : SeqDom) (N : ℕ)
    (δ A lo hi K₁ K₂ Z I : ℝ) (hlo : 0 < lo) (hhi : hi < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α β k₁ k₂ : ℝ, 0 ≤ α → α ≤ A → lo ≤ β → β ≤ hi →
      0 ≤ k₁ → k₁ ≤ K₁ → 0 ≤ k₂ → k₂ ≤ K₂ →
      max 0 ((1 + 12 * T.L * α) *
        (QDFu T N δ α β k₁ k₂ Z I * (16 * T.L * Csc T N * (T.L : ℝ) ^ 6))) ≤ B := by
  let R := Set.Icc (0 : ℝ) A ×ˢ (Set.Icc lo hi ×ˢ (Set.Icc (0 : ℝ) K₁ ×ˢ Set.Icc (0 : ℝ) K₂))
  let n := 4 * N * (T.L : ℝ) ^ 4
  let F (x : ℝ × ℝ × ℝ × ℝ) := max 0 ((1 + 12 * T.L * x.1) *
    (QDFu T N δ x.1 x.2.1 x.2.2.1 x.2.2.2 Z I * (16 * T.L * Csc T N * (T.L : ℝ) ^ 6)))
  have hβ : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) R :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hβR : Set.MapsTo (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) R (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨hlo.trans_le hx.2.1.1, hx.2.1.2.trans_lt hhi⟩
  have hKs : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => Ksfb n x.2.1) R :=
    (continuousOn_ksfb n).comp hβ hβR
  have hKhb : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => Khb T N δ (Csc T N) n x.1 x.2.1) R := by
    unfold Khb
    fun_prop
  have hF : ContinuousOn F R := by
    unfold F QDFu
    change ContinuousOn (fun _ : ℝ × ℝ × ℝ × ℝ => (_ : ℝ)) R
    dsimp only [n] at hKhb
    fun_prop
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨B, hB⟩ := hR.bddAbove_image hF
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro α β k₁ k₂ hα hαA hβl hβh hk₁ hk₁K hk₂ hk₂K
  have hx : (α, β, k₁, k₂) ∈ R := ⟨⟨hα, hαA⟩, ⟨hβl, hβh⟩, ⟨hk₁, hk₁K⟩, ⟨hk₂, hk₂K⟩⟩
  exact (hB (Set.mem_image_of_mem F hx)).trans (le_max_right _ _)

set_option maxHeartbeats 2500000 in
/-- The first-output profile is uniform over clipped cubes and large-block
sizes when the cutoff constants and the positive exponent interval are fixed. -/
theorem exists_uniform_scalar_first_walk_coeff (R : SeqDom) (N : ℕ)
    (A lo hi C₁ C₂ B_tr Z I : ℝ) (hC₂ : 0 ≤ C₂) (hlo : 0 < lo) (hhi : hi < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T S : SeqDom, T.L = R.L → S.L = R.L →
      ∀ α β : ℝ, 0 ≤ α → α ≤ A → lo ≤ β → β ≤ hi →
      scalarFirstHolderWalkCoeff T S N α β C₁ C₂ B_tr Z I ≤ B := by
  let L := (R.L : ℝ)
  let δ := dsf0 R
  let M₁ := (776 * max C₁ 3 * L + 3) * L
  let M₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 4
  let E := Real.exp (7 / 16 * δ * (8 * L ^ 2 + 2))
  let n := 16 * (L + 3) ^ 4 * L ^ 4
  obtain ⟨BM, hBM, hBound⟩ :=
    exists_uniform_scalar_first_holder_coeff R N δ A lo hi M₁ M₂ Z I hlo hhi
  let D (α : ℝ) := max (B_tr * I) ((1 + 12 * L * α) * (2 * I) * L * E)
  let P (α k : ℝ) :=
    Real.sqrt N * ((2 * L * Real.exp (7 / 8 * δ * (L + 4)) *
        Cg R δ (Csc R N) (4 * N * L ^ 4) α +
        8 * Real.exp (7 / 8 * δ * (L + 2)) * Cv R δ (Csc R N) (4 * N * L ^ 4)) +
      2 * k * Real.exp (7 / 8 * δ * (L + 2)) * Cv R δ (Csc R N) (4 * N * L ^ 4))
  let F (x : ℝ × ℝ) := D x.1 * P x.1 x.2
  let J := Set.Icc (0 : ℝ) A ×ˢ Set.Icc 0 M₁
  have hF : ContinuousOn F J := by
    unfold F D P Cg
    fun_prop
  obtain ⟨BP, hBP⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact J).bddAbove_image hF
  have hb : 0 ≤ max BM BP := hBM.trans (le_max_left _ _)
  refine ⟨n * max BM BP * E, by dsimp only [n]; positivity, ?_⟩
  intro T S hT hS α β hα hαA hβl hβh
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast R.Lpos
  have hm : 1 ≤ (S.L : ℝ) ^ S.mM := by rw [hS]; exact one_le_pow₀ hL
  have hC : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  have hnum₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hnum₂ : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have h₁ : 0 ≤ Km1 S C₁ ∧ Km1 S C₁ ≤ M₁ := by
    have he : Km1 S C₁ = M₁ / (S.L : ℝ) ^ S.mM := by simp only [Km1, M₁, L, hS]
    rw [he]
    exact ⟨by positivity, div_le_self hnum₁ hm⟩
  have h₂ : 0 ≤ Km2 S C₁ C₂ ∧ Km2 S C₁ C₂ ≤ M₂ := by
    have he : Km2 S C₁ C₂ = M₂ / (S.L : ℝ) ^ S.mM := by simp only [Km2, M₂, L, hS]
    rw [he]
    exact ⟨by positivity, div_le_self hnum₂ hm⟩
  have hM :
      scalarFirstHolderCoeff T S N (dsf0 S) α β C₁ C₂ Z I ≤ BM := by
    have hc (Q : SeqDom) : Q.toContSeq.L = Q.L := rfl
    have he : scalarFirstHolderCoeff T S N (dsf0 S) α β C₁ C₂ Z I =
        max 0 ((1 + 12 * R.L * α) *
          (QDFu R N δ α β (Km1 S C₁) (Km2 S C₁ C₂) Z I * (16 * R.L * Csc R N * (R.L : ℝ) ^ 6))) := by
      simp only [scalarFirstHolderCoeff, QDFu, Khb, Csc, SFBounds.C2, Cd, CTh, CF,
        Summation.ContSeq.c1, hc, δ, dsf0, hT]
      rw [hS]
    rw [he]
    exact hBound α β (Km1 S C₁) (Km2 S C₁ C₂) hα hαA hβl hβh h₁.1 h₁.2 h₂.1 h₂.2
  have hP : Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 = P α (Km1 S C₁) := by
    have hc (Q : SeqDom) : Q.toContSeq.L = Q.L := rfl
    simp only [Cuw1, pow_zero, mul_one, P, Km1, Csc, Cg, Cv, SFBounds.C2, Cd, CTh, CF,
      Summation.ContSeq.c1, hc, δ, dsf0, L, hS]
  have hX : (α, Km1 S C₁) ∈ J := ⟨⟨hα, hαA⟩, h₁⟩
  have hImage : F (α, Km1 S C₁) ∈ F '' J := Set.mem_image_of_mem F hX
  have hPD : F (α, Km1 S C₁) ≤ BP := hBP hImage
  change D α * P α (Km1 S C₁) ≤ BP at hPD
  have he : scalarFirstHolderWalkCoeff T S N α β C₁ C₂ B_tr Z I =
      n * max (scalarFirstHolderCoeff T S N (dsf0 S) α β C₁ C₂ Z I) (D α * P α (Km1 S C₁)) * E := by
    simp only [scalarFirstHolderWalkCoeff, hP]
    simp only [n, D, E, δ, dsf0, L, hS]
  refine (le_of_eq he).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le_max hM hPD) (by dsimp only [n]; positivity))
    (Real.exp_pos _).le

/-- At the normalised cutoff the full coefficient dominates the first
factor and the sup-norm coefficient. -/
theorem scalar_first_holder_walk_coeff_controls_factors (T S : SeqDom) (N : ℕ)
    {α β C₁ C₂ B_tr : ℝ} (hα : 0 ≤ α) (hC₁ : 0 ≤ C₁) (hBtr : 1 ≤ B_tr) :
    let C := scalarFirstHolderWalkCoeff T S N α β C₁ C₂ B_tr 4 1
    Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 ≤ C ∧
    scalarFirstHolderCoeff T S N (dsf0 S) α β C₁ C₂ 4 1 ≤ C := by
  intro C
  let L := (S.L : ℝ)
  let ρ := 7 / 16 * dsf0 S
  let E := Real.exp (ρ * (8 * L ^ 2 + 2))
  let n := 16 * (L + 3) ^ 4 * L ^ 4
  let P := Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0
  let D := max (B_tr * 1) ((1 + 12 * L * α) * (2 * 1) * L * E)
  let K := scalarFirstHolderCoeff T S N (dsf0 S) α β C₁ C₂ 4 1
  have hK : 0 ≤ K := le_max_left _ _
  have hP : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (scalar_walk_first_sup_coeff_nonneg S N 0 (dsf0_pos S).le hα hC₁)
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hE : 1 ≤ E := Real.one_le_exp (by dsimp only [ρ]; have := dsf0_pos S; positivity)
  have hn : 1 ≤ n := by
    have hl3 : (1 : ℝ) ≤ L + 3 := by linarith only [hL]
    dsimp only [n]
    simpa only [one_mul] using mul_le_mul
      (mul_le_mul (show (1 : ℝ) ≤ 16 by norm_num) (one_le_pow₀ hl3 (n := 4)) zero_le_one (by norm_num))
      (one_le_pow₀ hL (n := 4)) zero_le_one (by positivity)
  have hD : 1 ≤ D := by
    have h := le_max_left (B_tr * 1) ((1 + 12 * L * α) * (2 * 1) * L * E)
    have hz : 1 ≤ B_tr * (1 : ℝ) := by simpa only [mul_one] using hBtr
    exact hz.trans h
  have hmax₀ : 0 ≤ max K (D * P) := hK.trans (le_max_left _ _)
  have hc : max K (D * P) ≤ C := by
    change max K (D * P) ≤ n * max K (D * P) * E
    exact (le_mul_of_one_le_left hmax₀ hn).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hn) hmax₀) hE)
  exact ⟨(le_mul_of_one_le_left hP hD).trans ((le_max_right _ _).trans hc), (le_max_left _ _).trans hc⟩

end CoreLean.WalkLocal
