module

public import CoreLean.RetainedSupportedRegularityStatement
public import CoreLean.RetainedSupportRestrictionProof
public import CoreLean.RetainedVariationalSupportedKernel
public import CoreLean.CriticalRegularArith

@[expose] public section

/-! The current bounds and regularity iteration on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages LatticePaths BlockHolonomies PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

/-- The prescribed physical collar implies the collar needed by the
real linear constraint and the current test fields. -/
theorem retained_support_test_collar (S : SeqDom) (m R : ℕ)
    {W : Set (Tor (ellT S.L S.mT))} (hW : RetainedSupportWideCollar S m R W)
    (hR : 2 ≤ R) : SupportCollar S (S.ef ⁻¹' W) := by
  intro x y hy hxy
  change S.ef x ∈ W
  by_contra h
  have hM : 1 ≤ (S.L : ℝ)^m := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hSize : 2 ≤ (R : ℝ) * (S.L : ℝ)^m :=
    hR'.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hM)
  exact (hW _ h y hy).not_ge (hxy.trans (mul_le_mul_of_nonneg_right hSize
    (Lattices.sp_pos S.Lpos 1).le))

/-- Supported stationarity and the improved local plaquettes give the full-star current
bound of supported regularity with a coefficient uniform over supports. -/
theorem retained_supported_regularField_of_critical_plaquettes {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cb CJ : ℝ, 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), SupportCollar S W →
    ∀ (U : SupportedConfig S W N), (∀ b, U b ∈ G.carrier) → SupportedCriticalField S hG W U →
    ∀ β : ℝ, 0 ≤ β → β ≤ cb →
      (∀ j ≤ S.k, PlaqBoundHS (supportedConfigValue S W U) (W ∩ S.toDomSeq.Ω j)
        (β * (a0 S / sp S.L S.k j)^2)) →
      SupportedRegularField S hG W U ((1 + CJ) * β) := by
  obtain ⟨cb, CJ, hcb, _, hCJ, hCurrent⟩ := retained_critical_current hG hGc L hL
  refine ⟨cb, CJ, hcb, hCJ, ?_⟩
  intro S hSL hRM W hW U hU hCritical β hβ hSmall hP
  let F := supportedConfigValue S W U
  have hSupp := support_chart_test_support S hW (by omega : 2 * S.L ≤ S.R * S.L ^ S.mM) F
  have hGroup := supportedConfigValue_isGField S G W U hU
  have hC := hCurrent S hSL hRM W F hSupp (fun i x _ => hGroup i x) hβ hSmall hP hCritical
  have hPcoef : β ≤ (1 + CJ) * β := le_mul_of_one_le_left hβ (le_add_of_nonneg_right hCJ)
  have hJcoef : CJ * β ≤ (1 + CJ) * β := by nlinarith only [hβ]
  refine ⟨hU, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x hx
    exact (hP j hj i k x hx).trans (mul_le_mul_of_nonneg_right hPcoef (sq_nonneg _))
  · intro i x hx hy hStar
    change ‖current (aC S) hG F i x‖ ≤ (1 + CJ) * β / (sp S.L S.k j)^3
    rw [← supportCurrent_eq_at_star S hG W F i x hStar]
    exact (hC j hj i x ⟨hx, hy⟩).trans
      (div_le_div_of_nonneg_right hJcoef (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))

omit [NeZero N] in
/-- The supported bounds are monotone in their regularity coefficient. -/
theorem retained_supported_regularField_mono {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (W : Set (Site (SequenceAverages.N0 S))) (U : SupportedConfig S W N) {α β : ℝ}
    (h : α ≤ β) (hReg : SupportedRegularField S hG W U α) :
    SupportedRegularField S hG W U β := by
  refine ⟨hReg.1, fun j hj => ⟨?_, ?_⟩⟩
  · intro i k x hx
    exact ((hReg.2 j hj).1 i k x hx).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  · intro i x hx hy hStar
    exact ((hReg.2 j hj).2 i x hx hy hStar).trans
      (div_le_div_of_nonneg_right h (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))

omit [NeZero N] in
/-- Iterating the supported one-step estimate gives every positive target at or above the data bound. -/
theorem retained_supported_critical_regular_iteration {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (W : Set (Site (SequenceAverages.N0 S))) (U : SupportedConfig S W N) {cLC BLC ε₀ ε₁ : ℝ}
    (hBε : 0 ≤ BLC * ε₁) (hε₀ : 0 ≤ ε₀) (hCut : ε₀ ≤ cLC) (hCut₁ : BLC * ε₁ ≤ cLC)
    (hReg : SupportedRegularField S hG W U ε₀)
    (hStep : ∀ ε : ℝ, 0 ≤ ε → ε ≤ cLC → SupportedRegularField S hG W U ε →
      SupportedRegularField S hG W U (max (BLC * ε₁) (ε / 2))) :
    SupportedRegularField S hG W U (max (BLC * ε₁) (ε₀ / 2)) ∧
      ∀ ε : ℝ, 0 < ε → BLC * ε₁ ≤ ε → SupportedRegularField S hG W U ε := by
  refine ⟨hStep ε₀ hε₀ hCut hReg, ?_⟩
  have hNonneg (n : ℕ) : 0 ≤ CriticalRegularArith.iter BLC ε₁ ε₀ n := by
    cases n with
    | zero => exact hε₀
    | succ n => exact hBε.trans (le_max_left _ _)
  have hIter (n : ℕ) : SupportedRegularField S hG W U (CriticalRegularArith.iter BLC ε₁ ε₀ n) := by
    induction n with
    | zero => exact hReg
    | succ n ih =>
      exact hStep _ (hNonneg n) (CriticalRegularArith.iterate_small hε₀ hCut hCut₁ n) ih
  intro ε hε hb
  obtain ⟨n, hn⟩ := CriticalRegularArith.iterate_reaches hε₀ hε hb
  exact retained_supported_regularField_mono hG S W U hn (hIter n)

end

end CoreLean.RetainedVariational