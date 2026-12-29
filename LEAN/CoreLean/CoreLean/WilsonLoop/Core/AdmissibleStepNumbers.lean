module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.AdmissibleSystem

/-!
# The numbers of an admissible system of parameters

The library has two forms of `def:admissible` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): `ParameterSystem.IsAdmissible`, for a system of
parameters with its cubes and the constants `AdmissibleConstants`, and `StepNumbers.IsAdmissible`,
for the bare sequences of numbers over a cube system and the constants `ThresholdData`.  The results
on the treated coupling, on the old region and on the sums over the stages are stated with the
second form.  This file reads an admissible system in the first form as one in the second.

## Main definitions

* `AdmissibleConstants.thresholdData`: the constants, as `ThresholdData`.
* `ParameterSystem.stepNumbers`: the numbers of a system with the reference couplings `ĝ`.

## Main statements

* `logInv_eq_log_zpow`: `log x⁻²` in the two forms of the library.
* `StepNumbers.IsAdmissible.of_ref_le`: admissible numbers are so for every bound `γ` of the
  reference couplings.
* `ParameterSystem.IsAdmissible.stepNumbers`: an admissible system has admissible numbers.

## References

* Core, `def:parameters`, `def:admissible`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- The constants of `def:admissible` (Core), as `ThresholdData`. -/
@[simps]
def AdmissibleConstants.thresholdData (a : AdmissibleConstants) : ThresholdData where
  β₀ := a.β₀
  β₀_pos := a.β₀_pos
  β₀_le := a.β₀_le
  cg := a.cg
  cg_pos := a.cg_pos
  γ := a.γ
  γ_pos := a.γ_pos
  r := a.r
  two_le_r := a.two_le_r
  p₀ := a.p₀
  p₁ := a.p₁
  p₁_lt := a.p₁_lt_p₀
  q₀ := a.q₀
  q₁ := a.q₁
  A₀ := a.A₀
  A₀_pos := a.A₀_pos
  A₁ := a.A₁
  A₁_pos := a.A₁_pos
  Cα₀ := a.Cα₀
  Cα₀_pos := a.Cα₀_pos
  Cα₁ := a.Cα₁
  Cα₁_pos := a.Cα₁_pos

/-- `log x⁻²` in its two forms. -/
theorem logInv_eq_log_zpow (x : ℝ) :
    logInv x = Real.log (x ^ (-2 : ℤ)) := by
  rw [logInv, inv_pow, zpow_neg]
  norm_cast

/-- **Admissible numbers for another bound of the reference couplings** (Core, `def:admissible`):
only `ĝ_j ≤ γ` contains `γ`. -/
theorem StepNumbers.IsAdmissible.of_ref_le {s : StepNumbers} {T : ThresholdData} {C : CubeSystem}
    (h : s.IsAdmissible T C) {γ : ℝ} (hγ : 0 < γ) (hle : ∀ j ≤ C.k, s.ĝ j ≤ γ) :
    s.IsAdmissible { T with γ := γ, γ_pos := hγ } C :=
  { h with ĝ_le := hle }

namespace ParameterSystem

/-- The numbers of a system of parameters (Core, `def:parameters`), with the reference couplings
`ĝ`. -/
@[simps]
def stepNumbers (S : ParameterSystem) (ĝ : ℕ → ℝ) : StepNumbers where
  g := S.coupling
  ĝ := ĝ
  ε := S.ε
  ϑ := S.ϑ
  α₀ := S.α₀
  α₁ := S.α₁
  κs := S.κs

/-- **An admissible system of parameters has admissible numbers** (Core, `def:admissible`). -/
theorem IsAdmissible.stepNumbers {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ}
    (h : S.IsAdmissible a ĝ) : (S.stepNumbers ĝ).IsAdmissible a.thresholdData S.toCubeSystem where
  κs_pos := S.κs_pos
  κs_le := S.κs_le_one
  ĝ_pos _ hj := h.ref_pos hj
  ĝ_mono := h.ref_le_ref_succ
  ĝ_le _ hj := h.ref_le_gamma hj
  ĝ_le_g := h.ref_le_coupling
  g_le_ĝ := h.coupling_le_ref
  g_growth := h.isCouplingSequence.le_mul_sqrt_mul
  g_back := h.isCouplingSequence.le_mul
  ĝ_growth := h.isCouplingSequence_ref.le_mul_sqrt_mul
  R_least j hj := by
    have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
    obtain ⟨⟨-, h₁⟩, h₂⟩ := h.isLeast_R j hj
    rw [CubeSystem.R, Nat.cast_pow] at h₁ h₂
    refine ⟨?_, fun e he ↦ (pow_le_pow_iff_right₀ hL).1 (h₂ ⟨⟨e, rfl⟩, ?_⟩)⟩
    · rw [Set.mem_ofPred_eq, stepNumbers_ĝ, logInv_eq_log_zpow]
      exact h₁
    · rw [Set.mem_ofPred_eq, stepNumbers_ĝ, logInv_eq_log_zpow] at he
      exact he
  ε_eq j hj := by
    rw [stepNumbers_ĝ, logInv_eq_log_zpow]
    exact h.ε_eq j hj
  ϑ_eq := h.ϑ_eq
  α₀_eq j hj := by
    rw [stepNumbers_ĝ, logInv_eq_log_zpow]
    exact h.α₀_eq j hj
  α₁_eq j hj := by
    rw [stepNumbers_ĝ, logInv_eq_log_zpow]
    exact h.α₁_eq j hj
  gap l hl := by
    have := h.cg_le l hl
    rwa [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow] at this

end ParameterSystem

end CoreLean.WilsonLoop
