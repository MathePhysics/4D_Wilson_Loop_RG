module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.KFunctional
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.PosPartSub
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two bounds on the same excess — Supplement `eq:excess-tests`

In the proof of Supplement `eq:excess-tests` (section `sec:two-run-density-operation`, the
integration on the excess), the excess `E = (P_B - P_A)⁺` of the tests of side B over those of
side A is below the failure function `F = 1 - P_A`.  After subtracting the gauge allowance `D F`,
the positive part `E₀ = (E - D F)⁺` satisfies two separate estimates:

* the failure estimate of Core, `lem:untreated-factor`, through `E₀ ≤ F`:
  `∫ F ≤ e^{-2A + B} M`, with `A = c_⋆ ℓ^p` and `B = C ℓ^{4r+1}(1 + log ℓ)`;
* the shell estimate, `∫ E₀ ≤ (η / δ_*) e^B M`, when `D` and `η / δ_*` are small.

Raising the first to `3/4` and the second to `1/4`, and absorbing `B ≤ A / 2`, gives
`∫ E ≤ (D + (η / δ_*)^{1/4}) e^{-A} M`.  The power loss acts only on the geometric error: the
allowance enters linearly.

The measure `μ` carries all the common positive weights (the relative factor `𝔗^rel`, the old
measure and the gauge densities), and `M` is the previous relative mass `𝔗_h^rel(Z)`.

## Main statements

* `CoreLean.WilsonLoop.integral_le_of_failure_and_shell`: the combination of the two bounds.

The threshold `B ≤ A / 2` for small coupling is `Real.eventually_mul_rpow_mul_one_add_log_le`.
-/

@[expose] public section

open MeasureTheory Real

namespace CoreLean.WilsonLoop

/-- The geometric mean of the failure bound `e^u M` and the shell bound `x e^v M`, with the
exponents `1 - θ` and `θ`, is `x^θ e^{(1-θ) u + θ v} M`: the mass `M` contributes one power. -/
theorem exp_mul_rpow_mul_mul_exp_mul_rpow {x M : ℝ} (hx : 0 ≤ x) (hM : 0 ≤ M) (u v θ : ℝ) :
    (exp u * M) ^ (1 - θ) * (x * exp v * M) ^ θ = x ^ θ * exp ((1 - θ) * u + θ * v) * M := by
  rw [mul_rpow (exp_pos u).le hM, mul_rpow (mul_nonneg hx (exp_pos v).le) hM,
    mul_rpow hx (exp_pos v).le, ← exp_mul, ← exp_mul]
  calc _ = x ^ θ * (exp (u * (1 - θ)) * exp (v * θ)) * (M ^ (1 - θ) * M ^ θ) := by ring
    _ = _ := by
      rw [← exp_add, ← rpow_add' hM (by simp), sub_add_cancel, rpow_one, mul_comm u, mul_comm v]

/-- **Two bounds on the same excess** (Supplement, the proof of `eq:excess-tests`).

Let `0 ≤ E ≤ F` almost everywhere, with `F` integrable (the excess `E = (P_B - P_A)⁺` of the tests
and the failure function `F = 1 - P_A`, with the common positive weights in `μ`).  Assume

* the failure estimate `∫ F ≤ e^{-2A + B} M` (Core, `lem:untreated-factor`, its first inequality);
* the shell estimate `∫ (E - D F)⁺ ≤ x e^B M`, needed only when `D < 1` and `x < 1`.

If `0 ≤ D`, `0 ≤ x`, `0 ≤ A`, `B ≤ A / 2` and `0 ≤ M`, then `∫ E ≤ (D + x^{1/4}) e^{-A} M`.  Here
`D` is the relative gauge allowance, `x = η / δ_*`, `A = c_⋆ ℓ^p`, `B = C ℓ^{4r+1}(1 + log ℓ)`
and `M = 𝔗_h^rel(Z)`; the constant `C` of `eq:excess-tests` is `1`.

For `D ≥ 1` or `x ≥ 1` the failure estimate alone suffices.  Otherwise `E ≤ D F + (E - D F)⁺`,
and the integral `I` of the positive part is at most both bounds, so
`I ≤ (e^{-2A + B} M)^{3/4} (x e^B M)^{1/4} = x^{1/4} e^{-3A/2 + B} M ≤ x^{1/4} e^{-A} M`. -/
theorem integral_le_of_failure_and_shell {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {E F : X → ℝ} {D x A B M : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (hA : 0 ≤ A) (hBA : B ≤ A / 2)
    (hM : 0 ≤ M) (hF : Integrable F μ) (hE : AEStronglyMeasurable E μ)
    (hEF : ∀ᵐ t ∂μ, 0 ≤ E t ∧ E t ≤ F t)
    (hfail : ∫ t, F t ∂μ ≤ exp (-2 * A + B) * M)
    (hshell : D < 1 → x < 1 → ∫ t, (E t - D * F t)⁺ ∂μ ≤ x * exp B * M) :
    ∫ t, E t ∂μ ≤ (D + x ^ (1 / 4 : ℝ)) * exp (-A) * M := by
  have hEi : Integrable E μ :=
    hF.mono' hE (hEF.mono fun t h ↦ by rw [norm_of_nonneg h.1]; exact h.2)
  have hDFi : Integrable (fun t ↦ D * F t) μ := hF.const_mul D
  have hFA : ∫ t, F t ∂μ ≤ exp (-A) * M :=
    hfail.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) hM)
  by_cases hsmall : D < 1 ∧ x < 1
  · -- The allowance `D F` and the positive part of the rest.
    have hR : ∫ t, (E t - D * F t)⁺ ∂μ ≤ x ^ (1 / 4 : ℝ) * exp (-A) * M := by
      have hRF : ∫ t, (E t - D * F t)⁺ ∂μ ≤ exp (-2 * A + B) * M := by
        refine (integral_mono_ae (integrable_posPart_sub hEi hDFi) hF ?_).trans hfail
        filter_upwards [hEF] with t ht
        rw [posPart_def]
        exact sup_le (by linarith [mul_nonneg hD (ht.1.trans ht.2)]) (ht.1.trans ht.2)
      calc _ ≤ (exp (-2 * A + B) * M) ^ (1 - 1 / 4 : ℝ) * (x * exp B * M) ^ (1 / 4 : ℝ) :=
            le_rpow_mul_rpow_of_le (by norm_num) (integral_nonneg fun _ ↦ posPart_nonneg _) hRF
              (hshell hsmall.1 hsmall.2)
        _ = x ^ (1 / 4 : ℝ) * exp ((1 - 1 / 4) * (-2 * A + B) + 1 / 4 * B) * M :=
            exp_mul_rpow_mul_mul_exp_mul_rpow hx hM _ _ _
        _ ≤ x ^ (1 / 4 : ℝ) * exp (-A) * M := by
            gcongr
            linarith
    calc ∫ t, E t ∂μ ≤ ∫ t, D * F t ∂μ + ∫ t, (E t - D * F t)⁺ ∂μ :=
          integral_le_integral_add_integral_posPart_sub hEi hDFi
      _ ≤ D * (exp (-A) * M) + x ^ (1 / 4 : ℝ) * exp (-A) * M := by
          rw [integral_const_mul]
          gcongr
      _ = _ := by ring
  · -- For `D ≥ 1` or `x ≥ 1` the failure estimate alone suffices.
    have h1 : 1 ≤ D + x ^ (1 / 4 : ℝ) := by
      rcases not_and_or.1 hsmall with h | h
      · linarith [rpow_nonneg hx (1 / 4 : ℝ), not_lt.1 h]
      · linarith [one_le_rpow (not_lt.1 h) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc ∫ t, E t ∂μ ≤ ∫ t, F t ∂μ := integral_mono_ae hEi hF (hEF.mono fun _ h ↦ h.2)
      _ ≤ exp (-A) * M := hFA
      _ ≤ (D + x ^ (1 / 4 : ℝ)) * (exp (-A) * M) :=
          le_mul_of_one_le_left (by positivity) h1
      _ = _ := by ring

end CoreLean.WilsonLoop
