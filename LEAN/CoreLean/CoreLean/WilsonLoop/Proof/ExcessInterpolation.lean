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

* `CoreLean.WilsonLoop.min_exp_mul_exp_le_rpow_mul_exp`: the interpolation of the two coefficients.
* `CoreLean.WilsonLoop.integral_le_of_failure_and_shell`: the combination of the two bounds, for
  Bochner integrals.
* `CoreLean.WilsonLoop.excess_le_of_failure_and_shell`: the same for a monotone, subadditive and
  homogeneous functional with values in `ℝ≥0∞`, for example the factor `𝔗_n(X; ·)` of a component
  (`CoreTerm.weightedMass`). It needs no measurability, and `M = ∞` is allowed.

The threshold `B ≤ A / 2` for small coupling is `Real.eventually_mul_rpow_mul_one_add_log_le`.
-/

@[expose] public section

open MeasureTheory Real

open scoped ENNReal NNReal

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

/-- **The interpolation of the two coefficients** (Supplement, the proof of `eq:excess-tests`:
"Raise the first estimate to `3/4` and this one to `1/4`").

If `B ≤ A / 2`, the smaller of the failure coefficient `e^{-2A + B}` and the shell coefficient
`x e^B` is at most `x^{1/4} e^{-3A/2 + B} ≤ x^{1/4} e^{-A}`. -/
theorem min_exp_mul_exp_le_rpow_mul_exp {x A B : ℝ} (hx : 0 ≤ x) (hBA : B ≤ A / 2) :
    min (exp (-2 * A + B)) (x * exp B) ≤ x ^ (1 / 4 : ℝ) * exp (-A) := by
  calc _ ≤ exp (-2 * A + B) ^ (1 - 1 / 4 : ℝ) * (x * exp B) ^ (1 / 4 : ℝ) :=
        le_rpow_mul_rpow_of_le (by norm_num) (by positivity) (min_le_left _ _) (min_le_right _ _)
    _ = x ^ (1 / 4 : ℝ) * exp ((1 - 1 / 4) * (-2 * A + B) + 1 / 4 * B) := by
        simpa only [mul_one] using
          exp_mul_rpow_mul_mul_exp_mul_rpow hx zero_le_one (-2 * A + B) B (1 / 4)
    _ ≤ x ^ (1 / 4 : ℝ) * exp (-A) := by
        gcongr
        linarith

/-- If the gauge allowance `D` or the geometric error `x` is not small, the coefficient
`D + x^{1/4}` of `eq:excess-tests` is at least one. -/
theorem one_le_add_rpow_of_not_lt {D x : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (h : ¬(D < 1 ∧ x < 1)) :
    1 ≤ D + x ^ (1 / 4 : ℝ) := by
  rcases not_and_or.1 h with h | h
  · linarith [rpow_nonneg hx (1 / 4 : ℝ), not_lt.1 h]
  · linarith [one_le_rpow (not_lt.1 h) (by norm_num : (0 : ℝ) ≤ 1 / 4)]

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
      calc _ ≤ min (exp (-2 * A + B)) (x * exp B) * M := by
            rw [min_mul_of_nonneg _ _ hM]
            exact le_min hRF (hshell hsmall.1 hsmall.2)
        _ ≤ x ^ (1 / 4 : ℝ) * exp (-A) * M :=
            mul_le_mul_of_nonneg_right (min_exp_mul_exp_le_rpow_mul_exp hx hBA) hM
    calc ∫ t, E t ∂μ ≤ ∫ t, D * F t ∂μ + ∫ t, (E t - D * F t)⁺ ∂μ :=
          integral_le_integral_add_integral_posPart_sub hEi hDFi
      _ ≤ D * (exp (-A) * M) + x ^ (1 / 4 : ℝ) * exp (-A) * M := by
          rw [integral_const_mul]
          gcongr
      _ = _ := by ring
  · -- For `D ≥ 1` or `x ≥ 1` the failure estimate alone suffices.
    calc ∫ t, E t ∂μ ≤ ∫ t, F t ∂μ := integral_mono_ae hEi hF (hEF.mono fun _ h ↦ h.2)
      _ ≤ exp (-A) * M := hFA
      _ ≤ (D + x ^ (1 / 4 : ℝ)) * (exp (-A) * M) :=
          le_mul_of_one_le_left (by positivity) (one_le_add_rpow_of_not_lt hD hx hsmall)
      _ = _ := by ring

/-- **Two bounds on the same excess, for a sublinear functional** (Supplement, the proof of
`eq:excess-tests`).

Let `T` be a functional on the functions `α → ℝ≥0∞` which is monotone, subadditive and homogeneous,
such as the factor of a component as a function of the weight. Let `p, q ≤ 1` (the products `P_A`,
`P_B` of the tests), `0 ≤ D`, `0 ≤ x`, `0 ≤ A` and `B ≤ A / 2`. Assume

* the failure estimate `T(1 - p) ≤ e^{-2A + B} M`;
* the shell estimate `T((q - p - D (1 - p))⁺) ≤ x e^B M`, needed only when `D < 1` and `x < 1`.

Then `T((q - p)⁺) ≤ (D + x^{1/4}) e^{-A} M`. The positive parts are taken by `ENNReal.ofReal`. The
functions are not assumed measurable, and `M = ∞` is allowed, with `0 * ∞ = 0`. -/
theorem excess_le_of_failure_and_shell {α : Type*} {T : (α → ℝ≥0∞) → ℝ≥0∞} (hmono : Monotone T)
    (hadd : ∀ u v, T (u + v) ≤ T u + T v)
    (hsmul : ∀ (r : ℝ≥0) (u : α → ℝ≥0∞), T (fun t ↦ r * u t) ≤ r * T u)
    {p q : α → ℝ} {D x A B : ℝ} {M : ℝ≥0∞} (hD : 0 ≤ D) (hx : 0 ≤ x) (hA : 0 ≤ A)
    (hBA : B ≤ A / 2) (hp : ∀ t, p t ≤ 1) (hq : ∀ t, q t ≤ 1)
    (hfail : T (fun t ↦ ENNReal.ofReal (1 - p t)) ≤ ENNReal.ofReal (exp (-2 * A + B)) * M)
    (hshell : D < 1 → x < 1 → T (fun t ↦ ENNReal.ofReal (q t - p t - D * (1 - p t))) ≤
      ENNReal.ofReal (x * exp B) * M) :
    T (fun t ↦ ENNReal.ofReal (q t - p t)) ≤
      ENNReal.ofReal ((D + x ^ (1 / 4 : ℝ)) * exp (-A)) * M := by
  have hfailA : T (fun t ↦ ENNReal.ofReal (1 - p t)) ≤ ENNReal.ofReal (exp (-A)) * M := by
    refine hfail.trans ?_
    gcongr
    linarith
  by_cases hsmall : D < 1 ∧ x < 1
  · -- The allowance `D (1 - p)` and the positive part of the rest.
    have hrest : T (fun t ↦ ENNReal.ofReal (q t - p t - D * (1 - p t))) ≤
        ENNReal.ofReal (x ^ (1 / 4 : ℝ) * exp (-A)) * M := by
      have hle : T (fun t ↦ ENNReal.ofReal (q t - p t - D * (1 - p t))) ≤
          ENNReal.ofReal (exp (-2 * A + B)) * M :=
        (hmono fun t ↦ ENNReal.ofReal_le_ofReal
          (by linarith [hq t, mul_nonneg hD (sub_nonneg.2 (hp t))])).trans hfail
      calc _ ≤ ENNReal.ofReal (min (exp (-2 * A + B)) (x * exp B)) * M := by
            rcases min_choice (exp (-2 * A + B)) (x * exp B) with h | h <;> rw [h]
            exacts [hle, hshell hsmall.1 hsmall.2]
        _ ≤ _ := by
            gcongr
            exact min_exp_mul_exp_le_rpow_mul_exp hx hBA
    calc _ ≤ T ((fun t ↦ D.toNNReal * ENNReal.ofReal (1 - p t)) +
            fun t ↦ ENNReal.ofReal (q t - p t - D * (1 - p t))) := by
          refine hmono fun t ↦ ?_
          calc ENNReal.ofReal (q t - p t)
              = ENNReal.ofReal (D * (1 - p t) + (q t - p t - D * (1 - p t))) := by
                rw [add_sub_cancel]
            _ ≤ ENNReal.ofReal (D * (1 - p t)) + _ := ENNReal.ofReal_add_le
            _ = _ := by rw [ENNReal.ofReal_mul hD]; rfl
      _ ≤ D.toNNReal * T (fun t ↦ ENNReal.ofReal (1 - p t)) +
            T (fun t ↦ ENNReal.ofReal (q t - p t - D * (1 - p t))) :=
          (hadd _ _).trans (add_le_add_left (hsmul _ _) _)
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal (exp (-A)) * M) +
            ENNReal.ofReal (x ^ (1 / 4 : ℝ) * exp (-A)) * M :=
          add_le_add (mul_le_mul_right hfailA _) hrest
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hD, ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  · -- For `D ≥ 1` or `x ≥ 1` the failure estimate alone suffices.
    calc _ ≤ T (fun t ↦ ENNReal.ofReal (1 - p t)) :=
          hmono fun t ↦ ENNReal.ofReal_le_ofReal (by linarith [hq t])
      _ ≤ ENNReal.ofReal (exp (-A)) * M := hfailA
      _ ≤ _ := by
          gcongr
          exact le_mul_of_one_le_left (exp_pos _).le (one_le_add_rpow_of_not_lt hD hx hsmall)

end CoreLean.WilsonLoop
