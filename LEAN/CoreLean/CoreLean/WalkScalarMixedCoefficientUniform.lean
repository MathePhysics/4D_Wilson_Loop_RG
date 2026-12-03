import CoreLean.WalkScalarHolderCoefficientUniform

/-! Bounds on the mixed scalar units over compact positive exponent intervals. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox SFLocal

private noncomputable def mixedEmptyValue (S : SeqDom) (N : ℕ) (δ α β k : ℝ) : ℝ :=
  let Cv₀ := Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  KDV1 S N δ α β 1 1 * (1 + 12 * S.L * α + k) +
    4 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α * NSf S δ * k +
    2 * Cv₀ * NSf S δ * k + 2 * Cv₀ * NSf S δ * k ^ 2

private noncomputable def mixedTerminalNumerator (S : SeqDom) (N : ℕ) (δ α β K₁ K₂ k : ℝ) : ℝ :=
  let Cv₀ := Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4)
  8 * Real.sqrt N * K₁ * (KDV1 S N δ α β 1 1 * (1 + 12 * S.L * α + k)) +
    32 * Real.sqrt N * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α *
      NSf S δ * (K₁ * k) +
    8 * Real.sqrt N * Cv₀ * NSf S δ * K₂ +
    8 * Real.sqrt N * Cv₀ * NSf S δ * (K₂ * k) +
    8 * Real.sqrt N * Real.sqrt N * Real.sqrt N * Cv₀ * NSf S δ * (K₁ + K₁ * k)

set_option maxHeartbeats 3200000 in
/-- The mixed empty factor and the terminal factor have uniform bounds on
interior exponent intervals. The terminal bound retains its inverse
large-block size. -/
theorem exists_uniform_scalar_mixed_units (R : SeqDom) (N : ℕ)
    (A lo hi C₁ C₂ : ℝ) (hC₂ : 0 ≤ C₂) (hlo : 0 < lo) (hhi : hi < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T S : SeqDom), T.L = R.L → S.L = R.L →
      ∀ α β : ℝ, 0 ≤ α → α ≤ A → lo ≤ β → β ≤ hi →
      max 0 ((1 + 12 * S.L * α) * KHu T N (dsf0 S) α β (Km1 S C₁) (Km2 S C₁ C₂) * 5) ≤ B ∧
      max 0 (Real.sqrt N * KDu S S N (dsf0 S) α β C₁) ≤ B ∧
      max 0 (Real.sqrt N * KEu S S N (dsf0 S) α β C₁ C₂) * (S.L : ℝ) ^ S.mM ≤ B := by
  let L := (R.L : ℝ)
  let δ := dsf0 R
  let K₁ := (776 * max C₁ 3 * L + 3) * L
  let K₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 4
  let J := Set.Icc (0 : ℝ) A ×ˢ (Set.Icc lo hi ×ˢ (Set.Icc (0 : ℝ) K₁ ×ˢ Set.Icc (0 : ℝ) K₂))
  let CN := 4 * N * L ^ 4
  let F (x : ℝ × ℝ × ℝ × ℝ) :=
    max (max 0 ((1 + 12 * L * x.1) * KHu R N δ x.1 x.2.1 x.2.2.1 x.2.2.2 * 5))
      (max (max 0 (Real.sqrt N * mixedEmptyValue R N δ x.1 x.2.1 x.2.2.1))
        (max 0 (Real.sqrt N * mixedTerminalNumerator R N δ x.1 x.2.1 K₁ K₂ x.2.2.1)))
  have hβ : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) J :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hβR : Set.MapsTo (fun x : ℝ × ℝ × ℝ × ℝ => x.2.1) J (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨hlo.trans_le hx.2.1.1, hx.2.1.2.trans_lt hhi⟩
  have hβm : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => min x.2.1 (1 / 2)) J :=
    (continuous_min.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)).continuousOn
  have hβmR : Set.MapsTo (fun x : ℝ × ℝ × ℝ × ℝ => min x.2.1 (1 / 2)) J (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨lt_min (hβR hx).1 (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hKs : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => Ksfb CN x.2.1) J :=
    (continuousOn_ksfb CN).comp hβ hβR
  have hKsm : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => Ksfb CN (min x.2.1 (1 / 2))) J :=
    (continuousOn_ksfb CN).comp hβm hβmR
  have hF : ContinuousOn F J := by
    dsimp only [CN, L] at hKs hKsm
    unfold F mixedEmptyValue mixedTerminalNumerator KHu KDV1 SFBHyp.C2nd KS1 KS2 Khb cLw Lw Cg
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) :
    IsCompact J).bddAbove_image hF
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro T S hT hS α β hα hαA hβl hβh
  let M := (S.L : ℝ) ^ S.mM
  have hm : 1 ≤ M := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hm₀ : 0 < M := zero_lt_one.trans_le hm
  have hC : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have h₁ : Km1 S C₁ = K₁ / M := by simp only [Km1, K₁, L, hS, M]
  have h₂ : Km2 S C₁ C₂ = K₂ / M := by simp only [Km2, K₂, L, hS, M]
  have hx : (α, β, Km1 S C₁, Km2 S C₁ C₂) ∈ J :=
    ⟨⟨hα, hαA⟩, ⟨hβl, hβh⟩, ⟨h₁.symm ▸ div_nonneg hK₁ hm₀.le, h₁.symm ▸ div_le_self hK₁ hm⟩,
      ⟨h₂.symm ▸ div_nonneg hK₂ hm₀.le, h₂.symm ▸ div_le_self hK₂ hm⟩⟩
  have hImage : F (α, β, Km1 S C₁, Km2 S C₁ C₂) ∈ F '' J := Set.mem_image_of_mem F hx
  have hUpper : F (α, β, Km1 S C₁, Km2 S C₁ C₂) ≤ max 0 B :=
    (hB hImage).trans (le_max_right 0 B)
  have hc (Q : SeqDom) : Q.toContSeq.L = Q.L := rfl
  have hH : (1 + 12 * S.L * α) * KHu T N (dsf0 S) α β (Km1 S C₁) (Km2 S C₁ C₂) * 5 =
      (1 + 12 * L * α) * KHu R N δ α β (Km1 S C₁) (Km2 S C₁ C₂) * 5 := by
    simp only [KHu, NW, cLw, KS1, KS2, Khb, NSf, KDV1, Lw, SFBHyp.C2nd, Cg, Cv, Csc, Cd, SFBounds.C2, CTh, CF,
      Summation.ContSeq.c1, hc, hT, L, δ, dsf0]
    rw [hS]
  have hV : KDu S S N (dsf0 S) α β C₁ = mixedEmptyValue R N δ α β (Km1 S C₁) := by
    simp only [KDu, mixedEmptyValue, KDV1, SFBHyp.C2nd, NW, Lw, Cg, Cv, NSf, Csc, Cd, SFBounds.C2, CTh, CF,
      Summation.ContSeq.c1, hc, hS, δ, dsf0]
  have hk₁ : Km1 S C₁ * M = K₁ := by rw [h₁, div_mul_cancel₀ _ hm₀.ne']
  have hk₂ : Km2 S C₁ C₂ * M = K₂ := by rw [h₂, div_mul_cancel₀ _ hm₀.ne']
  have hE : KEu S S N (dsf0 S) α β C₁ C₂ * M = mixedTerminalNumerator R N δ α β K₁ K₂ (Km1 S C₁) := by
    have hs : KEu S S N (dsf0 S) α β C₁ C₂ * M =
        mixedTerminalNumerator S N (dsf0 S) α β (Km1 S C₁ * M) (Km2 S C₁ C₂ * M) (Km1 S C₁) := by
      simp only [KEu, mixedTerminalNumerator]
      ring
    rw [hs, hk₁, hk₂]
    simp only [mixedTerminalNumerator, KDV1, SFBHyp.C2nd, NW, Lw, Cg, Cv, NSf, Csc, Cd, SFBounds.C2,
      CTh, CF, Summation.ContSeq.c1, hc, hS, δ, dsf0]
  have hmE : max 0 (Real.sqrt N * KEu S S N (dsf0 S) α β C₁ C₂) * M =
      max 0 (Real.sqrt N * mixedTerminalNumerator R N δ α β K₁ K₂ (Km1 S C₁)) := by
    rw [max_mul_of_nonneg _ _ hm₀.le, zero_mul, mul_assoc, hE]
  refine ⟨?_, ?_, ?_⟩
  · rw [hH]
    exact (le_max_left _ _).trans hUpper
  · rw [hV]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hUpper)
  · rw [hmE]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hUpper)

set_option maxHeartbeats 2400000 in
/-- The mixed pointwise and Hölder coefficients have a common uniform
upper bound when the source exponent is bounded away from zero. -/
theorem exists_uniform_scalar_mixed_walk_coeff (R : SeqDom) (N : ℕ)
    (A lo hi C₁ C₂ B_w B_tr : ℝ) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB_w : 0 < B_w) (hBtr : 1 ≤ B_tr)
    (hlo : 0 < lo) (hlo' : lo ≤ 1 / 2) (hhi' : 1 / 2 ≤ hi) (hhi : hi < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T S : SeqDom), T.L = R.L → S.L = R.L →
      ∀ α β γ : ℝ, 0 ≤ α → α ≤ A → lo ≤ β → β ≤ hi → lo ≤ γ →
      scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w ≤ C ∧
      scalarMixedHolderWalkCoeff T S N α β γ C₁ C₂ B_w B_tr 4 1 ≤ C := by
  obtain ⟨B, hB, hUnits⟩ := exists_uniform_scalar_mixed_units R N A lo hi C₁ C₂ hC₂ hlo hhi
  obtain ⟨K, hK, hFirst⟩ := exists_uniform_scalar_first_walk_coeff R N A lo hi C₁ C₂ B_tr 4 1 hC₂ hlo hhi
  let L := (R.L : ℝ)
  let Cpoint := max B (K * L * (B / B_w))
  let E := Real.exp (7 / 16 * dsf0 R * (8 * L ^ 2 + 2))
  let F := max B_tr ((1 + 12 * L * A) * 2 * E)
  have hCpoint : 0 ≤ Cpoint := hB.trans (le_max_left _ _)
  let C := max Cpoint (F * Cpoint)
  refine ⟨C, hCpoint.trans (le_max_left _ _), ?_⟩
  intro T S hT hS α β γ hα hαA hβl hβh hγl
  let γ' := min γ (1 / 2)
  obtain ⟨hZ, _, _⟩ := hUnits T S hT hS α β hα hαA hβl hβh
  obtain ⟨_, hP₀, hB_e⟩ := hUnits T S hT hS α γ' hα hαA (le_min hγl hlo') ((min_le_right _ _).trans hhi')
  have hKcoeff := hFirst T S hT hS α β hα hαA hβl hβh
  obtain ⟨hK₀, hK₁⟩ := scalar_first_holder_walk_coeff_controls_factors T S N
    (β := β) (C₂ := C₂) hα hC₁ hBtr
  have hK₀' := hK₀.trans hKcoeff
  have hK₁' := hK₁.trans hKcoeff
  let M := (S.L : ℝ) ^ S.mM
  let B_e := max 0 (Real.sqrt N * KEu S S N (dsf0 S) α γ' C₁ C₂) * M
  have hB_e₀ : 0 ≤ B_e := mul_nonneg (le_max_left _ _) (by dsimp only [M]; positivity)
  have hBE := div_le_div_of_nonneg_right hB_e hB_w.le
  have hprod {x : ℝ} (hx : x ≤ K) : x * S.L * (B_e / B_w) ≤ K * L * (B / B_w) := by
    rw [show (S.L : ℝ) = L by simp only [L, hS]]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hx (by dsimp only [L]; positivity))
      hBE (div_nonneg hB_e₀ hB_w.le) (by dsimp only [L]; positivity)
  have hpoint : scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w ≤ Cpoint := by
    change max (max 0 (Real.sqrt N * KDu S S N (dsf0 S) α γ' C₁))
      (Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L * (B_e / B_w)) ≤ _
    exact max_le_max hP₀ (hprod hK₀')
  have hstrong : scalarMixedHolderCoeff T S N α β γ C₁ C₂ B_w 4 1 ≤ Cpoint := by
    have hNum : (4 : ℝ) + 1 = 5 := by norm_num
    simpa only [scalarMixedHolderCoeff, hNum] using max_le_max hZ (hprod hK₁')
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := (7 / 8 * dsf0 S - ε) / 2
  have hδ : dsf0 S = dsf0 R := by simp only [dsf0, hS]
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hρ : ρ ≤ 7 / 16 * dsf0 R := by dsimp only [ρ]; linarith only [hδ, hε]
  have hE : Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2)) ≤ E := by
    dsimp only [E, L]
    rw [hS]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hF : max (B_tr * 1) ((1 + 12 * S.L * α) * (2 * 1) *
      Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))) ≤ F := by
    dsimp only [F]
    have hA' : 1 + 12 * (S.L : ℝ) * α ≤ 1 + 12 * L * A := by
      rw [show (S.L : ℝ) = L by simp only [L, hS]]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hαA (by dsimp only [L]; positivity))
    have h2 : (1 + 12 * S.L * α) * (2 * 1) ≤ (1 + 12 * L * A) * 2 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right hA' (show (0 : ℝ) ≤ 2 by norm_num)
    exact max_le_max (by rw [mul_one])
      (mul_le_mul h2 hE (Real.exp_pos _).le (by dsimp only [L]; positivity))
  have hF₀ : 0 ≤ F := (zero_le_one.trans hBtr).trans (le_max_left _ _)
  have hP : 0 ≤ scalarMixedPointwiseCoeff S N α γ C₁ C₂ B_w :=
    (le_max_left 0 _).trans (le_max_left _ _)
  exact ⟨hpoint.trans (le_max_left _ _),
    max_le_max hstrong (mul_le_mul hF hpoint hP hF₀)⟩

end CoreLean.WalkLocal
