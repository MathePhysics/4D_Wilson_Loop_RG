module

public import CoreLean.UnitInverseIV2

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the local operator of the parametrix and its inverse

BALABAN_CORE.tex, l. 10768. With `Γ_s = 1_SΓ_s1_S` (the terms of `Γ_S` are `1_S𝒦_ι1_S`) and `Σ_□𝒵^U_□ = 1 − π1_S`
(`zsumU_apply`, `Ω_D = 𝕋`), the local operator of the parametrix on a set `T` of bonds is block-diagonal:
`1_T(x + Γ_sπ + Σ𝒵^U)1_T = F'_{S ∩ T} + (x + 1)1_{T \ S}` (`FA_decomp`), the first summand being the operator of (i) on
`S_□ = S ∩ S'_□`. Its inverse on `T` is `Γ^U_□ + (x + 1)^{-1}1_{T \ S}` (`FA_inverse`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- `1_A1_B = 1_{A ∩ B}`. -/
lemma restr_comp (A B : Set (LBond S)) :
    (restrBonds (N := N) A).comp (restrBonds B) = restrBonds {c | c ∈ A ∧ c ∈ B} := by
  ext1 f
  funext c
  simp only [ContinuousLinearMap.comp_apply, restr_apply, Set.mem_setOf_eq]
  split_ifs <;> simp_all

/-- `1_A + 1_B = 1_{A ∪ B}` for disjoint `A`, `B`. -/
lemma restr_add_disj (A B : Set (LBond S)) (h : ∀ c, c ∈ A → c ∉ B) :
    restrBonds (N := N) A + restrBonds B = restrBonds (A ∪ B) := by
  ext1 f
  funext c
  simp only [ContinuousLinearMap.add_apply, Pi.add_apply, restr_apply, Set.mem_union]
  by_cases hA : c ∈ A
  · rw [if_pos hA, if_neg (h c hA), if_pos (Or.inl hA), add_zero]
  · by_cases hB : c ∈ B
    · rw [if_neg hA, if_pos hB, if_pos (Or.inr hB), zero_add]
    · rw [if_neg hA, if_neg hB, if_neg (by tauto), add_zero]

/-- **The local operator of the parametrix is block-diagonal**: `1_T(x + Γ_sπ + Σ𝒵^U)1_T = F'_{S ∩ T} +
(x + 1)1_{T \ S}` for `Γ_s = 1_SΓ_s1_S`. -/
theorem FA_decomp (Sbs T : Set (LBond S)) (hΩ : ∀ c ∈ T, S.ef (cm c) ∈ ΩD) (Γs : Dat)
    (hΓs : (restrBonds Sbs).comp Γs = Γs ∧ Γs.comp (restrBonds Sbs) = Γs) (x : ℝ) :
    (restrBonds T).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
        (Γs.comp (projD hG S) + zsumU hG hD Sbs)).comp (restrBonds T)) =
      FSqG hG {c | c ∈ Sbs ∧ c ∈ T} Γs x + (((x : ℝ) : ℂ) + 1) • restrBonds {c | c ∈ T ∧ c ∉ Sbs} := by
  ext1 g
  funext c
  have key : Γs (projD hG S (restrBonds T g)) = Γs (projD hG S (restrBonds {c | c ∈ Sbs ∧ c ∈ T} g)) := by
    conv_lhs => rw [← hΓs.2]
    rw [ContinuousLinearMap.comp_apply, ← projD_restr, ← ContinuousLinearMap.comp_apply (restrBonds Sbs)
      (restrBonds T), restr_comp]
  have hc0 : ∀ v, c ∉ Sbs → Γs v c = 0 := fun v hcS => by
    rw [← hΓs.1, ContinuousLinearMap.comp_apply, restr_apply, if_neg hcS]
  simp only [FSqG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply, key]
  by_cases hcT : c ∈ T
  · simp only [restr_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, zsumU_apply hG hD Sbs _ (hΩ c hcT), shiftU,
      projD_apply, Set.mem_setOf_eq]
    by_cases hcS : c ∈ Sbs
    · simp only [hcT, hcS, and_self, if_true, not_true_eq_false, and_false, if_false, smul_zero, add_zero]
      abel
    · simp only [hcT, hcS, and_false, if_false, not_false_eq_true, and_self, if_true, sub_zero, hc0 _ hcS,
        zero_add, false_and]
      rw [add_smul, one_smul]
  · simp only [restr_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, projD_apply, Set.mem_setOf_eq, hcT, and_false,
      false_and, if_false, smul_zero, add_zero]

/-- `1_A1_B = 0` for disjoint `A`, `B`. -/
lemma restr_comp_disj (A B : Set (LBond S)) (h : ∀ c, c ∈ A → c ∉ B) :
    (restrBonds (N := N) A).comp (restrBonds B) = 0 := by
  rw [restr_comp]
  exact restr_of_not_nonempty fun ⟨c, hc⟩ => h c hc.1 hc.2

/-- **The inverse of a block-diagonal operator**: if `Γ₀` inverts `F₁ = 1_AF₁1_A` on `A` and `s ≠ 0`, then
`Γ₀ + s^{-1}1_B` inverts `F₁ + s1_B` on `A ∪ B` for `B` disjoint from `A`. -/
theorem FA_inverse (A B : Set (LBond S)) (hAB : ∀ c, c ∈ A → c ∉ B) (F₁ Γ₀ : Dat)
    (hFl : (restrBonds A).comp F₁ = F₁) (hFr : F₁.comp (restrBonds A) = F₁) (hi1 : F₁.comp Γ₀ = restrBonds A)
    (hi2 : Γ₀.comp F₁ = restrBonds A) (hΓr : Γ₀.comp (restrBonds A) = Γ₀) (hΓl : (restrBonds A).comp Γ₀ = Γ₀)
    (s : ℂ) (hs : s ≠ 0) :
    (F₁ + s • restrBonds B).comp (Γ₀ + s⁻¹ • restrBonds B) = restrBonds (A ∪ B) ∧
      (Γ₀ + s⁻¹ • restrBonds B).comp (F₁ + s • restrBonds B) = restrBonds (A ∪ B) ∧
      (Γ₀ + s⁻¹ • restrBonds B).comp (restrBonds (A ∪ B)) = Γ₀ + s⁻¹ • restrBonds B ∧
      (restrBonds (A ∪ B)).comp (Γ₀ + s⁻¹ • restrBonds B) = Γ₀ + s⁻¹ • restrBonds B := by
  have hAB0 := restr_comp_disj (N := N) A B hAB
  have hBA0 := restr_comp_disj (N := N) B A fun c hB hA => hAB c hA hB
  have hFB : F₁.comp (restrBonds B) = 0 := by
    rw [← hFr, ContinuousLinearMap.comp_assoc, hAB0, ContinuousLinearMap.comp_zero]
  have hBF : (restrBonds B).comp F₁ = 0 := by
    rw [← hFl, ← ContinuousLinearMap.comp_assoc, hBA0, ContinuousLinearMap.zero_comp]
  have hΓB : Γ₀.comp (restrBonds B) = 0 := by
    rw [← hΓr, ContinuousLinearMap.comp_assoc, hAB0, ContinuousLinearMap.comp_zero]
  have hBΓ : (restrBonds B).comp Γ₀ = 0 := by
    rw [← hΓl, ← ContinuousLinearMap.comp_assoc, hBA0, ContinuousLinearMap.zero_comp]
  have hU := restr_add_disj (N := N) A B hAB
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hU]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, hi1, hFB, hBΓ, restr_idem, smul_smul, inv_mul_cancel₀ hs, one_smul]
    ext1 g
    simp [smul_smul, hs]
  · rw [← hU]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, hi2, hΓB, hBF, restr_idem, smul_smul, mul_inv_cancel₀ hs, one_smul]
    ext1 g
    simp [smul_smul, hs]
  · rw [← hU]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.smul_comp,
      hΓr, hΓB, hBA0, restr_idem]
    ext1 g
    simp
  · rw [← hU]
    simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      hΓl, hBΓ, hAB0, restr_idem, smul_zero, add_zero, zero_add]

/-- **The entries of `Γ₀ + s^{-1}1_B`**, for `Γ₀ = 1_AΓ₀`, `A ∩ B = ∅`, `‖s^{-1}‖ ≤ C`, are bounded by
`Ce^{-θd(c, c')}‖Z‖` when those of `Γ₀` are. -/
theorem FA_inverse_entry (A B : Set (LBond S)) (hAB : ∀ c, c ∈ A → c ∉ B) (Γ₀ : Dat)
    (hΓl : (restrBonds A).comp Γ₀ = Γ₀) (s : ℂ) {C θ : ℝ} (hsC : ‖s⁻¹‖ ≤ C)
    (hent : ∀ c c' Z, ‖entry Γ₀ c c' Z‖ ≤ C * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖) (c c' : LBond S)
    (Z : Mat) : ‖entry (Γ₀ + s⁻¹ • restrBonds B) c c' Z‖ ≤ C * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  rw [entry_add]
  by_cases hcB : c ∈ B
  · have h0 : entry Γ₀ c c' Z = 0 := by
      unfold entry
      rw [← hΓl, ContinuousLinearMap.comp_apply, restr_apply, if_neg fun hA => hAB c hA hcB]
    rw [h0, zero_add]
    unfold entry
    rw [ContinuousLinearMap.smul_apply, Pi.smul_apply, restr_apply, if_pos hcB]
    by_cases hcc : c = c'
    · subst hcc
      rw [Pi.single_eq_same, norm_smul, S.dF_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_right hsC (norm_nonneg _)
    · rw [Pi.single_eq_of_ne hcc, smul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg ((norm_nonneg _).trans hsC) (Real.exp_pos _).le) (norm_nonneg _)
  · have h0 : entry (s⁻¹ • restrBonds B) c c' Z = 0 := by
      unfold entry
      rw [ContinuousLinearMap.smul_apply, Pi.smul_apply, restr_apply, if_neg hcB, smul_zero]
    rw [h0, add_zero]
    exact hent c c' Z

end WalkFamilies
end CoreLean

end
