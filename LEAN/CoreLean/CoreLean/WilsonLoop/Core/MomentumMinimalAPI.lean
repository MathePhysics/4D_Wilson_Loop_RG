module

public import CoreLean.MomentumMinimal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Lagrange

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

* `MomentumMinimal.ip_eq_inner_toLp`, `MomentumMinimal.nsq_eq_norm_toLp_sq`,
  `MomentumMinimal.sqrt_nsq_eq_norm_toLp`: `ip` and `nsq` are the inner product and the squared norm
  of `EuclideanSpace ℂ (Fin 4)`, conjugate linear in the first argument.
* `MomentumMinimal.ip_self`, `ip_add_right`, `ip_smul_left`, `ip_smul_right`, `nsq_smul`,
  `nsq_pos`: the algebra of `ip` and `nsq`, read off from them.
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

@[expose] public section

open Finset
open scoped ComplexConjugate

noncomputable section

namespace CoreLean.MomentumMinimal

/-! ### The Euclidean space -/

/-- **`ip` is the inner product** of `EuclideanSpace ℂ (Fin 4)`. -/
theorem ip_eq_inner_toLp (x y : Fin 4 → ℂ) :
    ip x y = inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  simp only [ip, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- **`nsq` is the squared norm** of `EuclideanSpace ℂ (Fin 4)`. -/
theorem nsq_eq_norm_toLp_sq (x : Fin 4 → ℂ) : nsq x = ‖WithLp.toLp 2 x‖ ^ 2 :=
  (EuclideanSpace.norm_sq_eq _).symm

/-- **`√(nsq x)` is the Euclidean norm** of `x ∈ ℂ^4`, seen in `EuclideanSpace ℂ (Fin 4)`. -/
theorem sqrt_nsq_eq_norm_toLp (x : Fin 4 → ℂ) : √(nsq x) = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

/-- The pairing of a vector with itself is its squared norm. -/
theorem ip_self (x : Fin 4 → ℂ) : ip x x = nsq x := by
  rw [ip_eq_inner_toLp, nsq_eq_norm_toLp_sq, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The pairing is additive in the second argument. -/
theorem ip_add_right (x y z : Fin 4 → ℂ) : ip x (y + z) = ip x y + ip x z := by
  simp only [ip_eq_inner_toLp, WithLp.toLp_add, inner_add_right]

/-- The pairing is conjugate linear in the first argument. -/
theorem ip_smul_left (a : ℂ) (x y : Fin 4 → ℂ) : ip (a • x) y = conj a * ip x y := by
  simp only [ip_eq_inner_toLp, WithLp.toLp_smul, inner_smul_left]

/-- The pairing is linear in the second argument. -/
theorem ip_smul_right (a : ℂ) (x y : Fin 4 → ℂ) : ip x (a • y) = a * ip x y := by
  simp only [ip_eq_inner_toLp, WithLp.toLp_smul, inner_smul_right]

/-- The squared norm is homogeneous of degree two. -/
theorem nsq_smul (a : ℂ) (x : Fin 4 → ℂ) : nsq (a • x) = ‖a‖ ^ 2 * nsq x := by
  simp only [nsq_eq_norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow]

/-- The squared norm is positive exactly on the nonzero vectors. -/
@[simp]
theorem nsq_pos {x : Fin 4 → ℂ} : 0 < nsq x ↔ x ≠ 0 := by
  rw [nsq_eq_norm_toLp_sq, sq_pos_iff, norm_ne_zero_iff, ne_eq, WithLp.toLp_eq_zero]

/-! ### The wedge norms -/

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
