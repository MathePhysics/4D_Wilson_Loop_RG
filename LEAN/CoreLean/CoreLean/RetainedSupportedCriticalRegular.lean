module

public import CoreLean.RetainedCriticalRegularUniform
public import CoreLean.RetainedSupportDataLocality

@[expose] public section

/-! Uniform critical regularity on the support of the physical variational problem. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge LatticePaths BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A support containing the observation collar admits the same critical
plaquette estimates as on the torus and the supported current estimate. -/
theorem retained_supported_critical_regular_at_least {G : GaugeGroup N}
    (R : SeqDom) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mMin : ℕ, ∀ m₁ R₁ : ℕ, mMin ≤ m₁ → RetainedSupportedCriticalRegularTheorem hG R.L m₁ R₁ := by
  obtain ⟨cb, CJ, hcb, hCJ, hCurrent⟩ :=
    retained_supported_regularField_of_critical_plaquettes hG hGc R.L R.three_le_L
  obtain ⟨mMin, h⟩ := retained_critical_plaquette_improvement_at_least R hG hGc hconn hcb hCJ
  refine ⟨mMin, ?_⟩
  intro m₁ R₁ hm
  obtain ⟨Ra, cLC, B', hRa, hRaL, hcLC, hLC, hB', hBLC, hP⟩ := h m₁ R₁ hm
  let BLC := 2 * (1 + CJ) * B'
  refine ⟨Ra, cLC, BLC, hRa, hcLC, hBLC, ?_⟩
  intro S hSL hSM hRaS W hW D U V ε₀ ε₁ hε₀ hε₀Cut hε₁ hε₁Cut hData hFibre hCritical hU
  let F := supportedConfigValue S D U
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (hSL.symm ▸ hRaL).trans (hRaS.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)))
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRa₅ : 5 ≤ Ra := by have := R.three_le_L; omega
  have hCollar : SupportCollar S D :=
    retained_support_test_collar S m₁ Ra hW (by omega)
  have hWide : S.IsWide W := by
    right
    rintro x ⟨y, hy, hxy⟩
    by_contra hx
    have hM : 1 ≤ (S.L : ℝ)^m₁ := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hR : (5 : ℝ) ≤ Ra := by exact_mod_cast hRa₅
    have hBudget : 5 ≤ (Ra : ℝ) * (S.L : ℝ)^m₁ :=
      hR.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hM)
    exact (hW x hx y hy).not_ge (hxy.trans
      (mul_le_mul_of_nonneg_right hBudget (Lattices.sp_pos S.Lpos _).le))
  have hCriticalF : CriticalField S hG F := by
    apply (retained_support_critical_iff S hG D hCollar hRM₂ F).2
    simpa only [F, support_config_restrict] using hCritical
  have hDataF := retained_support_layerData_regular_on_of_supported S W hWide hRM₂ V U hFibre hData
  have hStep (α : ℝ) (hα : 0 ≤ α) (hαCut : α ≤ cLC) (hUα : SupportedRegularField S hG D U α) :
      SupportedRegularField S hG D U (max (BLC * ε₁) (α / 2)) := by
    let p := max (2 * B' * ε₁) (α / (2 * (1 + CJ)))
    have hP₀ : 0 ≤ 2 * B' * ε₁ := mul_nonneg (by positivity) hε₁
    have hp : 0 ≤ p := hP₀.trans (le_max_left _ _)
    have hp₁ : 2 * B' * ε₁ ≤ BLC * ε₁ := by
      have h := le_mul_of_one_le_left hP₀ (le_add_of_nonneg_right hCJ)
      convert h using 1
      dsimp only [BLC]
      ring
    have hp₂ : α / (2 * (1 + CJ)) ≤ α := div_le_self hα (by linarith only [hCJ])
    have hpCut : p ≤ cb := (max_le (hp₁.trans hε₁Cut) (hp₂.trans hαCut)).trans hLC
    have hUF := supportedConfigValue_isGField S G D U hUα.1
    have hImproved := hP S hSL hSM hRaS W hW F hUF hCriticalF ε₁ hε₁ hε₁Cut hDataF
      (critical_regular_supported_prescribed_plaquette S D U V hFibre hData) α hα hαCut hUα.2
    have hReg := hCurrent S hSL hRM D hCollar U hUα.1 hCritical p hp hpCut hImproved
    have hCoeff : (1 + CJ) * p = max (BLC * ε₁) (α / 2) := by
      rw [show α / 2 = 1 / 2 * α by ring]
      exact (CriticalRegularArith.eps_p (B' := B') (ε₀ := α) (ε₁ := ε₁) hCJ).2
    rwa [hCoeff] at hReg
  exact retained_supported_critical_regular_iteration hG S D U
    (mul_nonneg (zero_le_one.trans hBLC) hε₁) hε₀ hε₀Cut hε₁Cut hU hStep

end

end CoreLean.RetainedVariational