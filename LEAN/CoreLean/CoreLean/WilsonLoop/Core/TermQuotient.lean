module

public import CoreLean.WilsonLoop.Core.TermExpansion

/-!
# The quotient of a function by the integrand of a term

An operation on the terms of an expansion (`Core/TermExpansion.lean`) which carries a factor `W`, as
the step of [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`prop:step-identity`, `eq:carried-step`), turns the term with the factor `W` into the new term times
a factor, the quotient of the two new integrands.  This file has this quotient for any function of
the fields of a term.  It is used by the step (`Density.stepFactor`, `Core/CarriedFactor.lean`) and
by the operation `𝐑` with the first class integrated out
(`DensityTerm.ComponentForm.ROperationData.rCarried`, `Core/RIntegratedTerm.lean`).

## Main definitions

* `ExpansionTerm.divIntegrand`: the quotient of a function of the fields of a term by its
  integrand.

## Main statements

* `ExpansionTerm.integrand_mul_divIntegrand_eq`: the integrand times the quotient is the function,
  if this vanishes where the integrand does.
* `ExpansionTerm.norm_divIntegrand_le`: a bound of the function by a multiple of the integrand
  bounds the quotient.

## References

* [WL] `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] (u : ExpansionTerm V) (F : u.Field → ℂ)

/-- **The quotient of a function of the fields of a term by its integrand** ([WL], the factor
`⟨F⟩` of `eq:carried-step`, the quotient of the inner integral with the carried factor by the inner
integral): `F/F_ℓ`, which is `0` where the integrand `F_ℓ` vanishes. -/
def divIntegrand (x : u.Field) : ℂ :=
  F x / u.integrand x

variable {u F}

theorem divIntegrand_of_integrand_eq_zero {x : u.Field} (h : u.integrand x = 0) :
    u.divIntegrand F x = 0 := by
  rw [divIntegrand, h, div_zero]

/-- On the support of the term, the integrand times the quotient is `F`. -/
theorem integrand_mul_divIntegrand {x : u.Field} (h : u.integrand x ≠ 0) :
    u.integrand x * u.divIntegrand F x = F x :=
  mul_div_cancel₀ _ h

/-- **The term multiplied by the quotient of `F` by its integrand has the integrand `F`**, if `F`
vanishes where the integrand does. -/
theorem integrand_mul_divIntegrand_eq (h : ∀ x, u.integrand x = 0 → F x = 0) (x : u.Field) :
    u.integrand x * u.divIntegrand F x = F x := by
  by_cases hx : u.integrand x = 0
  · rw [hx, zero_mul, h x hx]
  · exact integrand_mul_divIntegrand hx

/-- A bound of `F` by a multiple of the integrand bounds the quotient. -/
theorem norm_divIntegrand_le {x : u.Field} {B : ℝ} (hB : 0 ≤ B)
    (h : ‖F x‖ ≤ B * ‖u.integrand x‖) : ‖u.divIntegrand F x‖ ≤ B := by
  rw [divIntegrand, norm_div]
  exact div_le_of_le_mul₀ (norm_nonneg _) hB h

theorem measurable_divIntegrand (hF : Measurable F) : Measurable (u.divIntegrand F) :=
  hF.div u.measurable_integrand

end ExpansionTerm

end WilsonLoop

end CoreLean
