import CoreLean.WalkScalarDirichletL2Walk
import CoreLean.WalkHolderTE

/-! Uniform scalar step coefficients for the forward and reversed chains. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldDecay SFBounds SFBox

set_option maxHeartbeats 1600000 in
-- Isolate the inverse large-block size before comparing the lattice ratios.
theorem transposed_scalar_step_prefactor_congr (S T : SeqDom) (h : S.L = T.L) (N : ℕ) (C₁ C₂ : ℝ) :
    bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM =
      bSE T T N (dsf0 T) C₁ C₂ * (T.L : ℝ) ^ T.mM := by
  have hS : ((S.L : ℝ) ^ S.mM) ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.Lpos.ne')
  have hT : ((T.L : ℝ) ^ T.mM) ≠ 0 := pow_ne_zero _ (by exact_mod_cast T.Lpos.ne')
  unfold bSE
  field_simp [hS, hT]
  have hC (R : SeqDom) : R.toContSeq.L = R.L := rfl
  simp only [dsf0, SFBounds.C2, Csc, CTh, CF, Summation.ContSeq.c1, hC, h]
  ring

theorem scalar_interior_l2_step_prefactor_congr (S T : SeqDom) (h : S.L = T.L) (N : ℕ) (C₁ C₂ : ℝ) :
    scalarWalkInteriorL2Coeff S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM =
      scalarWalkInteriorL2Coeff T N (dsf0 T) C₁ C₂ * (T.L : ℝ) ^ T.mM := by
  have hS : ((S.L : ℝ) ^ S.mM) ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.Lpos.ne')
  have hT : ((T.L : ℝ) ^ T.mM) ≠ 0 := pow_ne_zero _ (by exact_mod_cast T.Lpos.ne')
  unfold scalarWalkInteriorL2Coeff
  field_simp [hS, hT]
  simp only [dsf0, Csc, h]
  ring

/-- A sequence-independent upper bound for the last differentiated factor
after removing its inverse large-block size. -/
theorem scalar_terminal_l2_step_prefactor_le (S : SeqDom) (N : ℕ) (C₁ C₂ : ℝ) (hC₂ : 0 ≤ C₂) :
    let L := (S.L : ℝ)
    let δ := dsf0 S
    let K := 776 * max C₁ 3 * L + 3
    let P := 96 * L ^ 2 * K + 4 * (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 4 + 4 * N * K * L
    scalarWalkLastL2Coeff S N δ C₁ C₂ * L ^ S.mM ≤
      Csc S N * Real.exp (2 * δ) * Real.exp (δ * (L + 2)) * P * (4 * (1 + L ^ 2 * (K * L))) := by
  intro L δ K P
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hM : 1 ≤ L ^ S.mM := one_le_pow₀ hL
  have hM₀ : L ^ S.mM ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM)
  have hC : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hP : 0 ≤ P := by dsimp only [P, K, L]; positivity
  have hK : 0 ≤ K * L := by dsimp only [K, L]; positivity
  have hFD : KFD2 S C₁ ≤ 4 * (1 + L ^ 2 * (K * L)) := by
    change 4 * (1 + L ^ 2 * (K * L / L ^ S.mM)) ≤ _
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (div_le_self hK hM) (sq_nonneg _))) (by norm_num)
  calc
    _ = Csc S N * Real.exp (2 * δ) * Real.exp (δ * (L + 2)) * P * KFD2 S C₁ := by
      change Csc S N * Real.exp (2 * δ) * Real.exp (δ * (L + 2)) * (P / L ^ S.mM * KFD2 S C₁) *
        L ^ S.mM = _
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hFD (by positivity)

private noncomputable def scalarTerminalL2Numerator (L : ℕ) (N : ℕ) (C₁ C₂ : ℝ) : ℝ :=
  let K := 776 * max C₁ 3 * (L : ℝ) + 3
  let δ := 1 / (128 * (L : ℝ))
  let P := 96 * (L : ℝ) ^ 2 * K + 4 * (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (L : ℝ) ^ 4 + 4 * N * K * L
  (4 * N * (L : ℝ) ^ 4 + 72 * L) * Real.exp (2 * δ) * Real.exp (δ * (L + 2)) * P * (4 * (1 + (L : ℝ) ^ 2 * (K * L)))

set_option maxHeartbeats 2050000 in
-- Multiplying by the large-block size removes the size dependence of the step coefficients.
/-- A common, sequence-independent step coefficient for the scalar pointwise
and L² chains, with their distance-summation factors included. -/
theorem exists_scalar_walk_common_step_envelope (L N : ℕ) (A C₁ C₂ : ℝ) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : SeqDom, S.L = L → ∀ α ≤ A,
      let δ := dsf0 S
      let M := (S.L : ℝ) ^ S.mM
      let c := (S.toContSeq).c1 (3 / 8) δ
      let c' := (S.toContSeq).c1 (7 / 16) δ
      Cw S N δ α C₁ C₂ * c' ≤ C ∧ Cw S N δ α C₁ C₂ * c ≤ C ∧
      (bSE S S N δ C₁ C₂ * M) * c ≤ C ∧
      (scalarWalkInteriorL2Coeff S N δ C₁ C₂ * M) * c ≤ C ∧
      (scalarWalkLastL2Coeff S N δ C₁ C₂ * M) * c ≤ C := by
  by_cases hExists : ∃ S : SeqDom, S.L = L
  swap
  · exact ⟨1, zero_lt_one, fun S hSL => (hExists ⟨S, hSL⟩).elim⟩
  obtain ⟨T, hTL⟩ := hExists
  let δ := dsf0 T
  let M := (T.L : ℝ) ^ T.mM
  let c := (T.toContSeq).c1 (3 / 8) δ
  let c' := (T.toContSeq).c1 (7 / 16) δ
  let C₀ := max (Cw T N δ A C₁ C₂ * c') (Cw T N δ A C₁ C₂ * c)
  let C₁' := (bSE T T N δ C₁ C₂ * M) * c
  let C₂' := (scalarWalkInteriorL2Coeff T N δ C₁ C₂ * M) * c
  let C₃' := scalarTerminalL2Numerator L N C₁ C₂ * c
  let C := max 1 (max C₀ (max C₁' (max C₂' C₃')))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro S hSL α hα δ' M' cS cS'
  have hST := hSL.trans hTL.symm
  have hδ : δ' = δ := by dsimp only [δ', δ, dsf0]; rw [hST]
  have hc : cS = c := by dsimp only [cS, c]; rw [hδ, c1_congr hST]
  have hc' : 0 ≤ cS' := by dsimp only [cS', Summation.ContSeq.c1]; positivity
  have hmono := Cw_mono (N := N) S hα C₁ C₂ hC₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ Cw S N δ' A C₁ C₂ * cS' := mul_le_mul_of_nonneg_right hmono hc'
      _ = Cw T N δ A C₁ C₂ * c' := Cw_c1_congr S T hST A C₁ C₂
      _ ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hce : 0 ≤ cS := by dsimp only [cS, Summation.ContSeq.c1]; positivity
    have hCw : Cw S N δ' A C₁ C₂ = Cw T N δ A C₁ C₂ := by
      have he := Cw_c1_congr (N := N) S T hST A C₁ C₂
      change Cw S N δ' A C₁ C₂ * cS' = Cw T N δ A C₁ C₂ * c' at he
      have hcC : cS' = c' := by dsimp only [cS', c']; rw [hδ, c1_congr hST]
      have hcP : 0 < c' := by
        have hD := dsf0_pos T
        have hL0 : (0 : ℝ) < T.toContSeq.L := by change (0 : ℝ) < T.L; exact_mod_cast T.Lpos
        dsimp only [c', δ, Summation.ContSeq.c1]
        positivity
      rw [hcC] at he
      exact mul_right_cancel₀ hcP.ne' he
    calc
      _ ≤ Cw S N δ' A C₁ C₂ * cS := mul_le_mul_of_nonneg_right hmono hce
      _ = Cw T N δ A C₁ C₂ * c := by rw [hCw, hc]
      _ ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [hc]
    exact (congrArg (fun r : ℝ => r * c) (transposed_scalar_step_prefactor_congr S T hST N C₁ C₂)).le.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [hc]
    exact (congrArg (fun r : ℝ => r * c) (scalar_interior_l2_step_prefactor_congr S T hST N C₁ C₂)).le.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · rw [hc]
    have hcb : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
    have hh := (scalar_terminal_l2_step_prefactor_le S N C₁ C₂ hC₂)
    have hNUM : scalarWalkLastL2Coeff S N δ' C₁ C₂ * M' ≤ scalarTerminalL2Numerator L N C₁ C₂ := by
      refine hh.trans_eq ?_
      simp only [scalarTerminalL2Numerator, dsf0, Csc, hSL]
    exact (mul_le_mul_of_nonneg_right hNUM hcb).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

end CoreLean.WalkLocal
