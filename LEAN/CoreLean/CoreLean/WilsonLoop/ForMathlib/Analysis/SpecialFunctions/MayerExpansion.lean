module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# The Mayer expansion of the exponential of a sum

The cluster expansions of statistical mechanics start by writing the exponential of a sum of
terms `z_i` as a sum over the subsets `t` of the index set of the products of the *Mayer
factors* `e^{z_i} − 1`; the factor of a subset is also the integral over the unit cube
`[0, 1]^t` of the derivative of `s ↦ exp(Σ_{i ∈ t} s_i z_i)` in all its variables.

## Main statements

* `NormedSpace.exp_sum_eq_sum_powerset_prod_exp_sub_one`: in a complete commutative normed
  algebra, `exp(Σ_{i ∈ s} z_i) = Σ_{t ⊆ s} Π_{i ∈ t} (e^{z_i} − 1)`;
  `Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one` is the case of `ℂ`.
* `Complex.integral_exp_ofReal_mul_mul`: `(∫₀¹ e^{t z} dt) z = e^z − 1`.
* `Complex.setIntegral_pi_Icc_exp_sum_mul_prod`:
  `(∫_{[0,1]^κ} exp(Σ_i t_i z_i) dt) Π_i z_i = Π_i (e^{z_i} − 1)` for a finite type `κ`.

## Implementation notes

The expansion is `exp(Σ z_i) = Π e^{z_i}` (`NormedSpace.exp_sum`, `Complex.exp_sum`) followed by
`Π (1 + x_i) = Σ_t Π_{i ∈ t} x_i` (`Finset.prod_add_one`) at `x_i = e^{z_i} − 1`; upstream's
`CoreLean.FluctuationIdentityAlg.chi_expansion` is the same algebra, `Π χ_b = Σ_P Π_P (χ_b − 1)`.
The one-variable integral is Mathlib's `integral_exp_mul_complex` (for `c ≠ 0`) in a form which
also holds at `z = 0`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:fluctuation-activities`(i),
  `eq:mayer-term`, and the proof of `lem:fluctuation-identity`.
-/

open MeasureTheory Finset

/-- **The Mayer expansion of the exponential of a sum** in a complete commutative normed algebra:
`exp(Σ_{i ∈ s} z_i) = Σ_{t ⊆ s} Π_{i ∈ t} (e^{z_i} − 1)`. -/
theorem NormedSpace.exp_sum_eq_sum_powerset_prod_exp_sub_one {ι 𝔸 : Type*} [NormedCommRing 𝔸]
    [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (s : Finset ι) (z : ι → 𝔸) :
    exp (∑ i ∈ s, z i) = ∑ t ∈ s.powerset, ∏ i ∈ t, (exp (z i) - 1) := by
  rw [exp_sum, ← prod_add_one]
  simp

namespace Complex

/-- **The Mayer expansion of the exponential of a sum**:
`exp(Σ_{i ∈ s} z_i) = Σ_{t ⊆ s} Π_{i ∈ t} (e^{z_i} − 1)`. -/
theorem exp_sum_eq_sum_powerset_prod_exp_sub_one {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    exp (∑ i ∈ s, z i) = ∑ t ∈ s.powerset, ∏ i ∈ t, (exp (z i) - 1) := by
  simpa only [← exp_eq_exp_ℂ] using NormedSpace.exp_sum_eq_sum_powerset_prod_exp_sub_one s z

/-- **The Mayer factor as an integral**: `(∫₀¹ e^{t z} dt) z = e^z − 1`.  For `z ≠ 0` this is
`integral_exp_mul_complex`; the form here also holds at `z = 0`. -/
theorem integral_exp_ofReal_mul_mul (z : ℂ) :
    (∫ t in (0 : ℝ)..1, exp (t * z)) * z = exp z - 1 := by
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub (𝕜 := ℂ) (f := exp) (f' := exp)
    (z₀ := 0) (z₁ := z) (continuous_exp.comp (by fun_prop)).continuousOn
    fun t _ ↦ hasDerivAt_exp _
  simp only [zero_add, exp_zero, smul_eq_mul, Complex.real_smul] at h
  rw [mul_comm, h]

/-- **The Mayer factors of a finite family as an integral over the unit cube**:
`(∫_{[0,1]^κ} exp(Σ_i t_i z_i) dt) Π_i z_i = Π_i (e^{z_i} − 1)`, the integral of the derivative
of `t ↦ exp(Σ_i t_i z_i)` in all the variables `t_i`. -/
theorem setIntegral_pi_Icc_exp_sum_mul_prod {κ : Type*} [Fintype κ] (z : κ → ℂ) :
    (∫ t in Set.univ.pi fun _ : κ ↦ Set.Icc (0 : ℝ) 1, exp (∑ i, t i * z i)) * ∏ i, z i =
      ∏ i, (exp (z i) - 1) := by
  have h1 : ∫ t in Set.univ.pi fun _ : κ ↦ Set.Icc (0 : ℝ) 1, exp (∑ i, t i * z i) =
      ∏ i, ∫ t in Set.Icc (0 : ℝ) 1, exp (t * z i) := by
    rw [volume_pi, Measure.restrict_pi_pi, ← integral_fintype_prod_eq_prod]
    simp only [exp_sum]
  rw [h1, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_ofReal_mul_mul]

end Complex
