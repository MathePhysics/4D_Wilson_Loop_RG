module

public import CoreLean.WalkScalarDirichletTransposeHolder
public import CoreLean.WalkVectorDirichletMixedHolderConstants

@[expose] public section

/-! Uniform coefficients for the transposed scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SFBox SFLocal
/-- The transposed Hölder coefficient is uniform in the geometry once the
transposed step constant is expressed as a fixed numerator over the block size. -/
theorem exists_uniform_scalar_transpose_walk_coeff (R : SeqDom) (N : ℕ)
    (A lo hi C₁ C₂ b₀ J₀ : ℝ) (hC₁ : 0 ≤ C₁) (hb₀ : 0 < b₀)
    (hlo : 0 < lo) (hhi : hi < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : SeqDom, S.L = R.L → ∀ α β : ℝ,
      0 ≤ α → α ≤ A → lo ≤ β → β ≤ hi →
      Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L ≤ J₀ →
      0 ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 →
      scalarTransposeHolderWalkCoeff S N α β C₁ C₂ (b₀ / (S.L : ℝ) ^ S.mM) 4 1 ≤ B := by
  let L := (R.L : ℝ)
  let δ := dsf0 R
  let K₁ := (776 * max C₁ 3 * L + 3) * L
  let K₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 4
  let PE₀ := Real.exp (δ * (L + 2)) * L ^ 3 *
    (16 * L * Csc R N * ((4 * N + 9) * L ^ 4 * K₁ + 8 * L ^ 6 * K₂))
  let n := 16 * (L + 3) ^ 4 * L ^ 4
  let I := Set.Icc (0 : ℝ) A ×ˢ (Set.Icc lo hi ×ˢ
    (Set.Icc (0 : ℝ) K₁ ×ˢ (Set.Icc (0 : ℝ) J₀ ×ˢ Set.Icc (0 : ℝ) (7 / 16 * δ))))
  let Q (α β k : ℝ) := (1 + 12 * L * α) * ((4 + 1 * k + 1) * Qc R N δ β)
  let F (x : ℝ × ℝ × ℝ × ℝ × ℝ) :=
    let E := Real.exp (x.2.2.2.2 * (8 * L ^ 2 + 2))
    let Cterm := Q x.1 x.2.1 x.2.2.1 * (Real.exp (δ * (L + 2)) * L ^ 3 * (16 * L * Csc R N) *
      (2 * L ^ 4 * (1 + x.2.2.1)))
    let Cstep := max 0 (Q x.1 x.2.1 x.2.2.1 * PE₀) / b₀ * x.2.2.2.1
    let Cz := (1 + 12 * L * x.1) * (2 * 1) * x.2.2.2.1 * L * E
    n * max 0 (max Cterm (max Cstep Cz)) * E
  have hβ : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1) I :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hβR : Set.MapsTo (fun x : ℝ × ℝ × ℝ × ℝ × ℝ => x.2.1) I (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    exact ⟨hlo.trans_le hx.2.1.1, hx.2.1.2.trans_lt hhi⟩
  have hKs := (continuousOn_ksfb (4 * N * (R.L : ℝ) ^ 4)).comp hβ hβR
  have hF : ContinuousOn F I := by
    unfold F Q Qc
    dsimp only
    fun_prop
  have hI : IsCompact I :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨B, hB⟩ := hI.bddAbove_image hF
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro S hS α β hα hαA hβl hβh hJ₀ hρ
  let M := (S.L : ℝ) ^ S.mM
  let J := Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 * S.L
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := (7 / 8 * dsf0 S - ε) / 2
  have hδ : dsf0 S = δ := by simp only [δ, dsf0, hS]
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hρ' : ρ ≤ 7 / 16 * δ := by dsimp only [ρ]; linarith only [hδ, hε]
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (scalar_walk_first_sup_coeff_nonneg S N 0 (dsf0_pos S).le hα hC₁)) (Nat.cast_nonneg _)
  have hm : 1 ≤ M := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hm₀ : 0 < M := zero_lt_one.trans_le hm
  have hC : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hk₁ : Km1 S C₁ = K₁ / M := by simp only [Km1, K₁, L, hS, M]
  have hx : (α, β, Km1 S C₁, J, ρ) ∈ I :=
    ⟨⟨hα, hαA⟩, ⟨hβl, hβh⟩, ⟨hk₁.symm ▸ div_nonneg hK₁ hm₀.le, hk₁.symm ▸ div_le_self hK₁ hm⟩,
      ⟨hJ, hJ₀⟩, ⟨hρ, hρ'⟩⟩
  have hImage : F (α, β, Km1 S C₁, J, ρ) ∈ F '' I := Set.mem_image_of_mem F hx
  have hQ : (1 + 12 * S.L * α) * ((4 + 1 * Km1 S C₁ + 1) * Qc S N (dsf0 S) β) =
      Q α β (Km1 S C₁) := by
    have hc (T : SeqDom) : T.toContSeq.L = T.L := rfl
    simp only [Q, Qc, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hc, L, hS, hδ, one_mul]
  have hPE : PE S S N (dsf0 S) C₁ C₂ = PE₀ / M := by
    simp only [PE, PE₀, hδ, Csc, L, hS, K₁, K₂, M]
    ring
  have hterm : scalarTransposeTerminalHolderCoeff S N (dsf0 S) α β C₁ 4 1 =
      Q α β (Km1 S C₁) * (Real.exp (δ * (L + 2)) * L ^ 3 * (16 * L * Csc R N) *
        (2 * L ^ 4 * (1 + Km1 S C₁))) := by
    simp only [scalarTransposeTerminalHolderCoeff, hQ]
    simp only [hδ, Csc, L, hS]
  have hsw : max 0 ((1 + 12 * S.L * α) *
      ((4 + 1 * Km1 S C₁ + 1) * Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂)) / (b₀ / M) =
      max 0 (Q α β (Km1 S C₁) * PE₀) / b₀ := by
    have hmX (X : ℝ) : max 0 (X / M) = max 0 X / M := by
      simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hm₀.le), zero_mul]
    rw [← mul_assoc, hQ, hPE, ← mul_div_assoc, hmX]
    field_simp [hm₀.ne', hb₀.ne']
  have he : scalarTransposeHolderWalkCoeff S N α β C₁ C₂ (b₀ / M) 4 1 = F (α, β, Km1 S C₁, J, ρ) := by
    simp only [scalarTransposeHolderWalkCoeff, hterm, hsw]
    simp only [F, n, L, hS, J, ρ, ε]
  exact (le_of_eq he).trans ((hB hImage).trans (le_max_right _ _))

end CoreLean.WalkLocal
