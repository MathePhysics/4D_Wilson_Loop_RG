module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.PosPart
public import CoreLean.WilsonLoop.Proof.PairSoftShells

/-!
# Soft and sharp excesses of a matched pair

In [WL] `eq:three-piece` the two tests can be positive on different sets. Write the tests
as `a * f` and `b * g`, with soft products `a`, `b` and sharp factors `f`, `g`. On side A
the soft difference keeps `f` and the sharp difference keeps `a`. Thus a failure seen only
by A still contributes to the bound. The same rule applies on side B.

## Main results

* `posPart_mul_sub_mul_le` separates the two differences for one run.
* `StoppingTerms.PairPresentation.integral_excess_le_of_mixed_tests` adds the two runs'
  bounds for one pair in [WL] `thm:lf-comparison`, before summing over histories.

## Implementation notes

For the soft part use `soft_shell_bound` from [WL] `lem:soft-shells`, or the cost and
support in `cascade_failure_shell` for a failed product. For the sharp part one may take
`eA` and `eB` equal to the sharp excess integrands. For instance, when `f = 1 - P_A`
and `g = 1 - P_B`, the sharp difference on side A is `(P_B - P_A)⁺`. The estimate in
Supplement `eq:excess-tests` concerns its integral with the appropriate prefix. Apply
an estimate such as `CoreTerm.relative_operation_excess_le` at that stage, as in
Supplement `prop:two-run-density-operation`.

As in `PairPresentation.integral_excess_le_of_majorants`, the integral bound alone does
not establish integrability of the excess. `PairPresentation.estimate_of_exponents` in
`PairExponents` also requires a.e. strong measurability to deduce integrability.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.StoppingTerms

open MeasureTheory

@[deprecated (since := "2027-01-01")]
alias posPart_mul_sub_mul_le := _root_.posPart_mul_sub_mul_le

variable {W W' : ℂ} {L k r : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L r}
  {i : A.expansion.Index} {j : B.expansion.Index}

/-- Bound the integral of both excesses in [WL] `thm:lf-comparison` for one pair.
The nonnegative factorizations `hA`, `hB` are assumed here (expected from [WL]
`eq:three-piece` and Supplement `lem:matched-terms`). The soft bounds `hsA`, `hsB`
are assumed here (expected from [WL] `lem:soft-shells`, `eq:soft-shell-bound`).
The sharp bounds `heA`, `heB` are assumed here (expected by choosing the actual
integrands for Supplement `eq:excess-tests`, giving equality). Integrability of
`sA`, `sB` is assumed here (expected from [WL] `eq:term-majorant`), as is that of
`eA`, `eB` (expected from Supplement `prop:two-run-density-operation`).

Only the soft terms carry the rate `d`, which needs no sign condition. Taking
`f = g = 1` permits zero sharp charges. Taking `a = b = 1` permits zero soft charges. -/
theorem PairPresentation.integral_excess_le_of_mixed_tests (p : A.PairPresentation B i j)
    (a b f g : p.Ω → ℝ) (sA sB eA eB : p.Ω → ℝ) {d : ℝ}
    (hA : ∀ᵐ x ∂p.μ, p.testA x = a x * f x ∧ 0 ≤ a x ∧ 0 ≤ f x)
    (hB : ∀ᵐ x ∂p.μ, p.testB x = b x * g x ∧ 0 ≤ b x ∧ 0 ≤ g x)
    (hsA : ∀ᵐ x ∂p.μ, (a x - b x)⁺ * f x * p.restA x ≤ d * sA x)
    (hsB : ∀ᵐ x ∂p.μ, (b x - a x)⁺ * g x * p.restB x ≤ d * sB x)
    (heA : ∀ᵐ x ∂p.μ, a x * (f x - g x)⁺ * p.restA x ≤ eA x)
    (heB : ∀ᵐ x ∂p.μ, b x * (g x - f x)⁺ * p.restB x ≤ eB x)
    (hi : Integrable sA p.μ) (hj : Integrable sB p.μ)
    (hi' : Integrable eA p.μ) (hj' : Integrable eB p.μ) :
    ∫ x, p.excess x ∂p.μ ≤
      d * ((∫ x, sA x ∂p.μ) + ∫ x, sB x ∂p.μ) +
        ((∫ x, eA x ∂p.μ) + ∫ x, eB x ∂p.μ) := by
  -- Apply the same pointwise estimate with the roles of the two runs exchanged.
  have side {u v α β φ ψ ρ s e : p.Ω → ℝ}
      (hu : ∀ᵐ x ∂p.μ, u x = α x * φ x ∧ 0 ≤ α x ∧ 0 ≤ φ x)
      (hv : ∀ᵐ x ∂p.μ, v x = β x * ψ x ∧ 0 ≤ β x ∧ 0 ≤ ψ x)
      (hρ : ∀ᵐ x ∂p.μ, 0 ≤ ρ x)
      (hs : ∀ᵐ x ∂p.μ, (α x - β x)⁺ * φ x * ρ x ≤ d * s x)
      (he : ∀ᵐ x ∂p.μ, α x * (φ x - ψ x)⁺ * ρ x ≤ e x) :
      ∀ᵐ x ∂p.μ, (u x - v x)⁺ * ρ x ≤ 1 * (d * s x + e x) := by
    filter_upwards [hu, hv, hρ, hs, he] with x hux hvx hρx hsx hex
    obtain ⟨hu', hα, hφ⟩ := hux
    obtain ⟨hv', hβ, hψ⟩ := hvx
    rw [hu', hv', one_mul]
    refine (mul_le_mul_of_nonneg_right (_root_.posPart_mul_sub_mul_le hα hβ hφ hψ) hρx).trans ?_
    rw [add_mul]
    exact add_le_add hsx hex
  -- Use unit rate for the sum so the sharp terms keep their own normalization.
  have h := p.integral_excess_le_of_majorants zero_le_one
    (fun x ↦ d * sA x + eA x) (fun x ↦ d * sB x + eB x)
    ((hi.const_mul d).add hi') ((hj.const_mul d).add hj')
    (side hA hB p.restA_nonneg hsA heA) (side hB hA p.restB_nonneg hsB heB)
  rw [one_mul, integral_add (hi.const_mul d) hi', integral_add (hj.const_mul d) hj',
    integral_const_mul, integral_const_mul] at h
  exact h.trans_eq (by ring)

end CoreLean.WilsonLoop.StoppingTerms
