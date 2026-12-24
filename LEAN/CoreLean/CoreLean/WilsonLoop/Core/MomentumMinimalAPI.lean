module

public import CoreLean.MomentumMinimal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Lagrange

@[expose] public section

/-!
# Upstream's fibre energy through the wedge norms

Upstream's `MomentumMinimal` (Core `prop:momentum-space`(iv)) writes the curvature energy
`½ Σ_{μν} |∂_μ a_ν - ∂_ν a_μ|²` of an amplitude `a` with the difference symbol `∂` out in
coordinates (in `Fq`, `VF`, `lagrange`, `lagrange_w`, `MomentumSymbols.fibre_minimum`), with its
own squared norm `nsq` and inner product `ip` of `ℂ^4`.  This file reads them through `wedgeNormSq`
and `weightedWedgeNormSq`
(`ForMathlib/Analysis/InnerProductSpace/Lagrange.lean`), the general wedge norm with its API, so
that our statements use the one notion.

## Main statements

* `MomentumMinimal.wedgeNormSq_eq_nsq_mul_nsq_sub`: upstream's `lagrange`,
  `wedgeNormSq x y = nsq x * nsq y - ‖ip x y‖²`.
* `MomentumMinimal.wedgeNormSq_eq_nsq_mul_nsq`, `wedgeNormSq_le_nsq_mul_nsq`: the values on
  orthogonal vectors and the bound by `nsq x * nsq y`.
* `MomentumMinimal.Fq_eq_sum_wedgeNormSq`: `F(a) = Σ_l ‖∂(l) ∧ a(l)‖²`.
* `MomentumMinimal.weightedWedgeNormSq_eq_lagrange_w`: upstream's `lagrange_w`, the weighted
  Lagrange identity.
* `MomentumMinimal.VF_eq_inv_mul_weightedWedgeNormSq`: the value `V` of the fibre minimisation as
  `S⁻¹` times a weighted wedge norm.

## Implementation notes

Upstream candidates, for `CoreLean/MomentumMinimal.lean`, where `Fq`, `VF`, `lagrange` and
`lagrange_w` would be restated through the wedge norms; upstream's `SFOneLayer.fibre_energy` is
read in `Core/SFOneLayerFibreAPI.lean`.  Upstream's files are not edited here (`MomentumMinimal`
has about 1,900 modules downstream).
-/

open Finset

noncomputable section

namespace CoreLean.MomentumMinimal

/-- **Lagrange's identity** in upstream's notation (upstream's `lagrange`):
`‖x ∧ y‖² = nsq x * nsq y - ‖ip x y‖²`. -/
theorem wedgeNormSq_eq_nsq_mul_nsq_sub (x y : Fin 4 → ℂ) :
    wedgeNormSq x y = nsq x * nsq y - ‖ip x y‖ ^ 2 :=
  lagrange x y

/-- **For `ip x y = 0`**, `‖x ∧ y‖² = nsq x * nsq y`. -/
theorem wedgeNormSq_eq_nsq_mul_nsq {x y : Fin 4 → ℂ} (h : ip x y = 0) :
    wedgeNormSq x y = nsq x * nsq y :=
  wedgeNormSq_eq_of_inner_eq_zero h

/-- `‖x ∧ y‖² ≤ nsq x * nsq y`. -/
theorem wedgeNormSq_le_nsq_mul_nsq (x y : Fin 4 → ℂ) : wedgeNormSq x y ≤ nsq x * nsq y :=
  wedgeNormSq_le x y

/-- **Upstream's fibre energy is a sum of wedge norms**:
`F(a) = ½ Σ_l Σ_{μν} |∂_μ(l) a_ν(l) - ∂_ν(l) a_μ(l)|² = Σ_l ‖∂(l) ∧ a(l)‖²`. -/
theorem Fq_eq_sum_wedgeNormSq {ι : Type*} [Fintype ι] (D a : ι → Fin 4 → ℂ) :
    Fq D a = ∑ l, wedgeNormSq (D l) (a l) := by
  rw [Fq, mul_sum]
  rfl

/-- **The weighted Lagrange identity** in upstream's form (upstream's `lagrange_w`, the case
`ι = Fin 4`, `𝕜 = ℂ` of `weightedWedgeNormSq_mul_eq_sum`):
`½ Σ_{μν} ρ_μ ρ_ν |x_μ y_ν - x_ν y_μ|² = (Σ ρ_μ |x_μ|²)(Σ ρ_μ |y_μ|²) - |Σ ρ_μ x̄_μ y_μ|²`. -/
theorem weightedWedgeNormSq_eq_lagrange_w (ρ : Fin 4 → ℝ) (x y : Fin 4 → ℂ) :
    weightedWedgeNormSq (fun μ ν ↦ ρ μ * ρ ν) x y =
      (∑ μ, ρ μ * ‖x μ‖ ^ 2) * (∑ μ, ρ μ * ‖y μ‖ ^ 2) -
        ‖∑ μ, (ρ μ : ℂ) * (starRingEnd ℂ (x μ) * y μ)‖ ^ 2 :=
  lagrange_w ρ x y

/-- **Upstream's value of the fibre minimisation is a weighted wedge norm**:
`V = ½ Σ_{μν} |∂¹_μ b_ν - ∂¹_ν b_μ|² / (S φ_μ φ_ν)
  = S⁻¹ ½ Σ_{μν} φ_μ⁻¹ φ_ν⁻¹ |∂¹_μ b_ν - ∂¹_ν b_μ|²`, with the product weights `φ_μ⁻¹ φ_ν⁻¹`. -/
theorem VF_eq_inv_mul_weightedWedgeNormSq {ι : Type*} [Fintype ι] (D w : ι → Fin 4 → ℂ)
    (d b : Fin 4 → ℂ) :
    VF D w d b = (SF D w d)⁻¹ *
      weightedWedgeNormSq (fun μ ν ↦ (phiF D w μ)⁻¹ * (phiF D w ν)⁻¹) d b := by
  simp only [VF, weightedWedgeNormSq, mul_sum, div_eq_mul_inv, mul_inv]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  ring

end CoreLean.MomentumMinimal
