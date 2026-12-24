module

public import CoreLean.ParametrixEntries

@[expose] public section

/-! # `lem:parametrix-walks`, (P2b): the entries of the error terms

BALABAN_CORE.tex, l. 9868–9872. The multiplication `h̄` by a real function on the bonds (`hMul`, the statement's
`hOp`), and the entries of `𝒦h̄`, `h̄𝒦`, `[𝒦, h̄]`, `1_T𝒦1_T` (`entry_comp_hMul`, `entry_hMul_comp`, `entry_comm`,
`entry_restr`). With `|h̄(c) - h̄(c')| ≤ C_hLd(c₋, c'₋)/M_w`, `d ≤ d_ω`, and `se^{-δs/2} ≤ 2/(eδ) ≤ δ^{-1}`, the entries of
`[𝒦, h̄]` are at most `(C_hL/(δM_w))b a_{c₋}^p e^{-δd_ω/2}` (`comm_entry_le`). The entries of a term of a family vanish
unless `c₋` lies in the first and `c'₋` in the last enlarged cube of its walk (`entry_eq_zero_of_family_out`,
`entry_eq_zero_of_family_in`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The multiplication of the data by a real function on the bonds.** -/
def hMul (h : LBond S → ℝ) : (LBond S → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi fun c => ((h c : ℝ) : ℂ) • (LinearMap.proj c : (LBond S → Mat) →ₗ[ℂ] Mat))

lemma hMul_apply (h : LBond S → ℝ) (f : LBond S → Mat) (c : LBond S) :
    hMul h f c = ((h c : ℝ) : ℂ) • f c := by
  simp [hMul]

open Classical in
lemma entry_comp_hMul (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (c c' : LBond S) (Z : Mat) :
    entry (K.comp (hMul h)) c c' Z = ((h c' : ℝ) : ℂ) • entry K c c' Z := by
  unfold entry
  have e : hMul h (Pi.single c' Z) = ((h c' : ℝ) : ℂ) • Pi.single c' Z := by
    funext c''
    rw [hMul_apply, Pi.smul_apply]
    by_cases hc : c'' = c'
    · subst hc
      rfl
    · simp [Pi.single_apply, hc]
  rw [ContinuousLinearMap.comp_apply, e, map_smul, Pi.smul_apply]

open Classical in
lemma entry_hMul_comp (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (c c' : LBond S) (Z : Mat) :
    entry ((hMul h).comp K) c c' Z = ((h c : ℝ) : ℂ) • entry K c c' Z := by
  unfold entry
  rw [ContinuousLinearMap.comp_apply, hMul_apply]

lemma entry_sub (K K' : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (c c' : LBond S) (Z : Mat) :
    entry (K - K') c c' Z = entry K c c' Z - entry K' c c' Z := rfl

/-- The entries of the commutator `𝒦h̄ - h̄𝒦`. -/
lemma entry_comm (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) (c c' : LBond S) (Z : Mat) :
    entry (K.comp (hMul h) - (hMul h).comp K) c c' Z = ((h c' - h c : ℝ) : ℂ) • entry K c c' Z := by
  rw [entry_sub, entry_comp_hMul, entry_hMul_comp, Complex.ofReal_sub, sub_smul]

open Classical in
/-- The entries of `1_T𝒦1_T`. -/
lemma entry_restr (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (T : Set (LBond S)) (c c' : LBond S) (Z : Mat) :
    entry ((restrBonds T).comp (K.comp (restrBonds T))) c c' Z =
      if c ∈ T then (if c' ∈ T then entry K c c' Z else 0) else 0 := by
  unfold entry restrBonds
  have e : (LinearMap.toContinuousLinearMap (LinearMap.pi fun c => if c ∈ T then LinearMap.proj c else 0 :
      (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))) (Pi.single c' Z) = if c' ∈ T then Pi.single c' Z else 0 := by
    funext c''
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
    by_cases hc : c'' = c'
    · subst hc
      split_ifs <;> simp
    · split_ifs <;> simp [Pi.single_apply, hc]
  simp only [ContinuousLinearMap.comp_apply, e]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs <;> simp

/-- `se^{-δs} ≤ δ^{-1}e^{-δs/2}` for `s ≥ 0` (`se^{-δs/2} ≤ 2/(eδ)`). -/
lemma mul_exp_le_inv {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    s * Real.exp (-(δ * s)) ≤ δ⁻¹ * Real.exp (-(δ / 2 * s)) := by
  have h1 := CoreLean.mul_exp_neg_le (δ := 2 * δ) (by positivity) hs
  have he : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h2 : 4 / (Real.exp 1 * (2 * δ)) ≤ δ⁻¹ := by
    have e : δ⁻¹ * (Real.exp 1 * (2 * δ)) = 2 * Real.exp 1 := by field_simp
    rw [div_le_iff₀ (by positivity), e]
    linarith
  have e1 : Real.exp (-(δ * s)) = Real.exp (-(2 * δ / 4) * s) * Real.exp (-(δ / 2 * s)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le

/-- **The entries of the commutator `[𝒦, h̄]`**: at most `(C_hL/(δM_w))b a_{c₋}^p e^{-δd_ω(c₋, c'₋)/2}`. -/
lemma comm_entry_le (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (h : LBond S → ℝ) {Ch b δ : ℝ} {p : ℤ}
    (hCh : 0 ≤ Ch) (hb : 0 ≤ b) (hδ : 0 < δ) (dω : Fine → Fine → ℝ) (hdω : ∀ x x', S.dF x x' ≤ dω x x')
    (hLip : ∀ c c', |h c - h c'| ≤ Ch * S.L * S.dF (initialFine S c) (initialFine S c') / (S.L : ℝ) ^ S.mM)
    (hent : ∀ c c' Z, ‖entry K c c' Z‖ ≤ b * vectorBlockSpacing S (initialFine S c) ^ p *
      Real.exp (-(δ * dω (initialFine S c) (initialFine S c'))) * ‖Z‖) (c c' : LBond S) (Z : Mat) :
    ‖entry (K.comp (hMul h) - (hMul h).comp K) c c' Z‖ ≤
      (Ch * S.L / (δ * (S.L : ℝ) ^ S.mM) * b) * vectorBlockSpacing S (initialFine S c) ^ p *
        Real.exp (-(δ / 2 * dω (initialFine S c) (initialFine S c'))) * ‖Z‖ := by
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hLm : 0 < (S.L : ℝ) ^ S.mM := pow_pos hL _
  have ha : 0 ≤ vectorBlockSpacing S (initialFine S c) ^ p :=
    zpow_nonneg (vectorBlockSpacing_pos S (initialFine S c)).le p
  have hs : 0 ≤ dω (initialFine S c) (initialFine S c') := (S.dF_nonneg _ _).trans (hdω _ _)
  have hC : 0 ≤ Ch * S.L / (S.L : ℝ) ^ S.mM := by positivity
  have hlip : |h c' - h c| ≤ Ch * S.L / (S.L : ℝ) ^ S.mM * dω (initialFine S c) (initialFine S c') := by
    rw [abs_sub_comm]
    refine (hLip c c').trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (hdω _ _) hC
  rw [entry_comm, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |h c' - h c| * ‖entry K c c' Z‖
      ≤ (Ch * S.L / (S.L : ℝ) ^ S.mM * dω (initialFine S c) (initialFine S c')) *
          (b * vectorBlockSpacing S (initialFine S c) ^ p *
            Real.exp (-(δ * dω (initialFine S c) (initialFine S c'))) * ‖Z‖) :=
        mul_le_mul hlip (hent c c' Z) (norm_nonneg _) (mul_nonneg hC hs)
    _ = (Ch * S.L / (S.L : ℝ) ^ S.mM * b) * vectorBlockSpacing S (initialFine S c) ^ p *
          (dω (initialFine S c) (initialFine S c') * Real.exp (-(δ * dω (initialFine S c) (initialFine S c')))) *
            ‖Z‖ := by ring
    _ ≤ (Ch * S.L / (S.L : ℝ) ^ S.mM * b) * vectorBlockSpacing S (initialFine S c) ^ p *
          (δ⁻¹ * Real.exp (-(δ / 2 * dω (initialFine S c) (initialFine S c')))) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_exp_le_inv hδ hs)
          (mul_nonneg (mul_nonneg hC hb) ha)) (norm_nonneg _)
    _ = _ := by
        field_simp

open Classical in
/-- The entries of a term of a family from data to data vanish unless `c₋` lies in the first enlarged cube. -/
lemma entry_eq_zero_of_out (hRM : S.L ≤ S.R * S.L ^ S.mM) (U : Config N (SequenceAverages.N0 S))
    (K : (LBond S → Mat) →L[ℂ] (LBond S → Mat)) (X : Set Fine)
    (hK : ∀ f (y : Bp S), y.1 ∉ X → (dataKind (N := N) S).blk U (K f) y = 0) (c c' : LBond S)
    (hc : initialFine S c ∉ X) (Z : Mat) : entry K c c' Z = 0 := by
  have h := le_dataKind_blk S U (K (Pi.single c' Z)) (c := c) rfl
  rw [hK _ _ (by rw [layerInitialCenter_val S hRM c]; exact hc)] at h
  exact norm_le_zero_iff.mp h

end WalkFamilies
end CoreLean

end
