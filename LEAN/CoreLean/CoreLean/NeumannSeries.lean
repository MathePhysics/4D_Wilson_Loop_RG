module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

/-! The Neumann series `Σ_n Rⁿ` of a continuous linear operator of norm less than one, on a general
complete space.

The walk expansions apply these facts to operators on concrete spaces of fields. Stated for a general
space, they need only the normed structure of the space itself; the instances of the operator algebra
(its normed ring, its summable geometric series, its topological semiring) are then found once, here,
and not again at each concrete space. -/

namespace CoreLean
namespace NeumannSeries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {R : X →L[ℂ] X}

/-- The powers of an operator of norm less than one are summable. -/
theorem summable (hR : ‖R‖ < 1) : Summable fun n : ℕ => R ^ n :=
  summable_geometric_of_norm_lt_one hR

/-- `Σ_n ARⁿ = A Σ_n Rⁿ`. -/
theorem hasSum_mul_left (hR : ‖R‖ < 1) (A : X →L[ℂ] X) :
    HasSum (fun n : ℕ => A * R ^ n) (A * ∑' n : ℕ, R ^ n) :=
  (summable hR).hasSum.mul_left A

/-- A continuous linear map `E` of the operators carries the series: `Σ_n E(Rⁿ) = E(Σ_n Rⁿ)`. -/
theorem hasSum_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (hR : ‖R‖ < 1)
    (E : (X →L[ℂ] X) →L[ℂ] Y) :
    HasSum (fun n : ℕ => E (R ^ n)) (E (∑' n : ℕ, R ^ n)) :=
  E.hasSum (summable hR).hasSum

end NeumannSeries
end CoreLean
