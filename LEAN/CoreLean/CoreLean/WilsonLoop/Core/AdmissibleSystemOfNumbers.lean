module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.SmallSystems

/-!
# The system of parameters of admissible numbers

Core (`BALABAN_CORE.tex`), `def:parameters`, `def:admissible`: admissible numbers `StepNumbers` over a system of cubes are the numbers of an admissible system of parameters `ParameterSystem` with these cubes. So a statement for the admissible
systems with a small last coupling holds for the admissible numbers with a small `γ`.

* `StepNumbers.IsAdmissible.parameterSystem`, `StepNumbers.IsAdmissible.isAdmissible_parameterSystem`: the system.
* `forSmall_of_eventually`: the transfer of the statements for small couplings.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The constants of `def:admissible`, as `AdmissibleConstants`. -/
def ThresholdData.admissibleConstants (D : ThresholdData) : AdmissibleConstants where
  β₀ := D.β₀
  β₀_pos := D.β₀_pos
  β₀_le := D.β₀_le
  cg := D.cg
  cg_pos := D.cg_pos
  γ := D.γ
  γ_pos := D.γ_pos
  r := D.r
  two_le_r := D.two_le_r
  p₀ := D.p₀
  p₁ := D.p₁
  p₁_lt_p₀ := D.p₁_lt
  q₀ := D.q₀
  q₁ := D.q₁
  A₀ := D.A₀
  A₀_pos := D.A₀_pos
  A₁ := D.A₁
  A₁_pos := D.A₁_pos
  Cα₀ := D.Cα₀
  Cα₀_pos := D.Cα₀_pos
  Cα₁ := D.Cα₁
  Cα₁_pos := D.Cα₁_pos

@[simp]
theorem ThresholdData.thresholdData_admissibleConstants (D : ThresholdData) : D.admissibleConstants.thresholdData = D := rfl

namespace StepNumbers.IsAdmissible

variable {s : StepNumbers} {D : ThresholdData} {C : CubeSystem} (h : s.IsAdmissible D C) (hγ : D.γ < 1)

include h hγ in
theorem logInv_pos {j : ℕ} (hj : j ≤ C.k) : 0 < logInv (s.ĝ j) := by
  rw [logInv_eq]
  linarith only [Real.log_neg (h.ĝ_pos j hj) ((h.ĝ_le j hj).trans_lt hγ)]

/-- **The system of parameters of admissible numbers** (Core, `def:parameters`), for `γ < 1`. -/
def parameterSystem : ParameterSystem where
  toCubeSystem := C
  coupling := s.g
  ε := s.ε
  ϑ := s.ϑ
  α₀ := s.α₀
  α₁ := s.α₁
  κs := s.κs
  ε_pos j hj := by
    rw [h.ε_eq j hj]
    exact mul_pos (mul_pos D.A₀_pos (h.ĝ_pos j hj)) (Real.rpow_pos_of_pos (h.logInv_pos hγ hj) _)
  ϑ_pos j hj := by
    rw [h.ϑ_eq j hj, h.ε_eq j hj]
    exact mul_pos (div_pos D.A₁_pos D.A₀_pos) (mul_pos (mul_pos D.A₀_pos (h.ĝ_pos j hj)) (Real.rpow_pos_of_pos (h.logInv_pos hγ hj) _))
  α₀_pos j hj := by
    rw [h.α₀_eq j hj]
    exact mul_pos (mul_pos D.Cα₀_pos (h.ĝ_pos j hj)) (Real.rpow_pos_of_pos (h.logInv_pos hγ hj) _)
  α₁_pos j hj := by
    rw [h.α₁_eq j hj]
    exact mul_pos (mul_pos D.Cα₁_pos (h.ĝ_pos j hj)) (Real.rpow_pos_of_pos (h.logInv_pos hγ hj) _)
  κs_pos := h.κs_pos
  κs_le_one := h.κs_le

@[simp]
theorem toCubeSystem_parameterSystem : (h.parameterSystem hγ).toCubeSystem = C := rfl

@[simp]
theorem stepNumbers_parameterSystem : (h.parameterSystem hγ).stepNumbers s.ĝ = s := rfl

/-- **The system of admissible numbers is admissible** (Core, `def:admissible`). -/
theorem isAdmissible_parameterSystem : (h.parameterSystem hγ).IsAdmissible D.admissibleConstants s.ĝ where
  ref_zero_pos := h.ĝ_pos 0 C.k.zero_le
  ref_le_ref_succ := h.ĝ_mono
  ref_k_le_gamma := h.ĝ_le C.k le_rfl
  ref_le_coupling := h.ĝ_le_g
  coupling_le_ref := h.g_le_ĝ
  isCouplingSequence := ⟨h.g_growth, h.g_back⟩
  isCouplingSequence_ref := ⟨h.ĝ_growth, fun m n hmn hn ↦ (h.ĝ_le_of_le hmn.le hn).trans (le_mul_of_one_le_left (h.ĝ_pos n hn).le (le_add_of_nonneg_right D.β₀_pos.le))⟩
  isLeast_R j hj := by
    have hL : (1 : ℝ) < C.L := by exact_mod_cast C.one_lt_L
    obtain ⟨h₁, h₂⟩ := h.R_least j hj
    have hR : ((h.parameterSystem hγ).R j : ℝ) = (C.L : ℝ) ^ C.eR j := by
      change ((C.R j : ℕ) : ℝ) = _
      rw [CubeSystem.R, Nat.cast_pow]
    rw [← logInv_eq_log_zpow, hR]
    refine ⟨⟨⟨C.eR j, rfl⟩, h₁⟩, ?_⟩
    rintro R ⟨⟨e, rfl⟩, he⟩
    exact pow_le_pow_right₀ hL.le (h₂ he)
  ε_eq j hj := by
    rw [couplingThreshold, ← logInv_eq_log_zpow]
    exact h.ε_eq j hj
  ϑ_eq := h.ϑ_eq
  α₀_eq j hj := by
    rw [couplingThreshold, ← logInv_eq_log_zpow]
    exact h.α₀_eq j hj
  α₁_eq j hj := by
    rw [couplingThreshold, ← logInv_eq_log_zpow]
    exact h.α₁_eq j hj
  cg_le l hl := by
    have := h.gap l hl
    rwa [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow]

end StepNumbers.IsAdmissible

/-- **The transfer of the statements for small couplings**: a statement for all admissible systems with a small last coupling holds for all admissible numbers with a small `γ`. -/
theorem forSmall_of_eventually (D : ThresholdData) {P : StepNumbers → CubeSystem → Prop}
    (hP : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants ĝ → ĝ S.k ≤ γ → P (S.stepNumbers ĝ) S.toCubeSystem) :
    ForSmall D P := by
  obtain ⟨γ₁, h0, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hP
  refine ⟨min γ₁ (1 / 2), lt_min h0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun γ hγ h5 {s C} hs ↦ ?_⟩
  have h1 := hs.of_ref_le (γ := 1 / 2) (by norm_num) fun j hj ↦ (hs.ĝ_le j hj).trans (h5.trans (min_le_right _ _))
  exact H ⟨hγ, h5.trans (min_le_left _ _)⟩ (h1.isAdmissible_parameterSystem (show (1 / 2 : ℝ) < 1 by norm_num)) (hs.ĝ_le C.k le_rfl)

end CoreLean.WilsonLoop

end
