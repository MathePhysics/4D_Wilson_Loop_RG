module

public import CoreLean.WilsonLoop.Proof.ProductionConstant

/-!
# The production bound for every larger production constant

[WL] `cor:production-bound` takes `C_{S'}` equal to its value in `eq:size-constant`. The
constants of the class only satisfy `productionConstant ν β₀ A ≤ S`, and `S` then enters the old
total `E_o` of `eq:rooted-totals` as well. The bound holds for all such `S`, with a threshold
for `S ρ` that does not depend on `S` or on `A`.

## Main statements

* `mul_le_inv_productionConstant_one_mul`: `A ρ ≤ a (S ρ)`, where `productionConstant ν β₀ a = 1`.
* `oldRootedTotal_one_mul`: the constant `S` of the old total can be moved into the amplitude.
* `sizeBoundTotal_le_sizeBoundTotal`: the bracket is monotone in its first contribution.
* `eventually_sizeBoundTotal_le_of_productionConstant_le`: the production bound for `S`.

## Implementation notes

The amplitude `ρ` is replaced by `S ρ` and the constant of `eq:size-constant` by `1`, so that
`eventually_sizeBoundTotal_le` applies once, before `A` and `S` are given. The constant `CE`
bounds the old sum relative to `S ρ`. The case `S = 0` is allowed.

## References

[WL] `eq:rooted-totals`, `eq:size-bound-new`, `eq:size-constant`, `eq:rho-ratio`,
`cor:production-bound`.
-/

public section

open Filter Topology

namespace CoreLean.WilsonLoop

/-- The constant of [WL] `eq:size-constant` is linear in `C_α`. -/
theorem productionConstant_eq_mul (ν β₀ A : ℝ) :
    productionConstant ν β₀ A = productionConstant ν β₀ 1 * A := by
  simp only [productionConstant, mul_one]

/-- The factor of `C_α` in [WL] `eq:size-constant` is positive. -/
theorem productionConstant_one_pos {ν β₀ : ℝ} (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) :
    0 < productionConstant ν β₀ 1 := by
  unfold productionConstant
  positivity

/-- The amplitude constant whose production constant ([WL] `eq:size-constant`) is `1`. -/
theorem productionConstant_inv_productionConstant_one {ν β₀ : ℝ} (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) :
    productionConstant ν β₀ (productionConstant ν β₀ 1)⁻¹ = 1 := by
  rw [productionConstant_eq_mul, mul_inv_cancel₀ (productionConstant_one_pos hν hβ₀).ne']

/-- If `S` is at least the constant of [WL] `eq:size-constant` for `C_α = A`, then
`E_α = A ρ` is at most `S ρ` times the amplitude constant whose production constant is `1`. -/
theorem mul_le_inv_productionConstant_one_mul {ν β₀ A S ρ : ℝ} (hν : 0 < ν) (hβ₀ : 0 ≤ β₀)
    (hS : productionConstant ν β₀ A ≤ S) (hρ : 0 ≤ ρ) :
    A * ρ ≤ (productionConstant ν β₀ 1)⁻¹ * (S * ρ) := by
  rw [← mul_assoc]
  gcongr
  rwa [le_inv_mul_iff₀ (productionConstant_one_pos hν hβ₀), ← productionConstant_eq_mul]

/-- The production constant `S` enters the old total of [WL] `eq:rooted-totals` only through
`S ρ`. -/
theorem oldRootedTotal_one_mul (K S E ρ : ℝ) :
    oldRootedTotal K 1 E (S * ρ) = oldRootedTotal K S E ρ := by
  unfold oldRootedTotal
  ring

/-- The old total of [WL] `eq:rooted-totals` is nonnegative. -/
theorem oldRootedTotal_nonneg {K S E ρ : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hSρ : 0 ≤ S * ρ) :
    0 ≤ oldRootedTotal K S E ρ := by
  rw [← oldRootedTotal_one_mul]
  unfold oldRootedTotal
  positivity

/-- The bracket of [WL] `eq:size-bound-new` is monotone in the contribution `E_α` of the
polymers without members. -/
theorem sizeBoundTotal_le_sizeBoundTotal {ν A A' B O : ℝ} (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (hO : 0 ≤ O) (hA : A ≤ A') : sizeBoundTotal ν A B O ≤ sizeBoundTotal ν A' B O := by
  unfold sizeBoundTotal
  gcongr

/-- **[WL] `cor:production-bound` for every production constant `S` at least that of
`eq:size-constant`.** The right side of `eq:size-bound`, with `S` in the old total, is at most
`(3/2) S ρ_{k+1}`, which leaves `(1/2) S ρ_{k+1}` for the operation. The common upper bound `δ`
for `S ρ_k` and `ϖ_k` depends only on `ν`, `β₀`, `Cβ`, `K` and the constant `CE` of
`E ≤ CE (S ρ_k)`, not on `A` or `S`. -/
theorem eventually_sizeBoundTotal_le_of_productionConstant_le {ν β₀ Cβ CE K : ℝ}
    (hν : 0 < ν) (hβ₀ : 0 ≤ β₀) (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ A S ρ ρ' ϖ E : ℝ,
      0 ≤ A → productionConstant ν β₀ A ≤ S →
      0 ≤ ρ → S * ρ ≤ δ → 0 ≤ ϖ → ϖ ≤ δ → 0 ≤ E → E ≤ CE * (S * ρ) →
      ρ ≤ (1 + β₀) ^ 6 * ρ' →
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (A * ρ) (Cβ * ϖ * E)
        (oldRootedTotal K S E ρ) ≤ 3 / 2 * S * ρ' := by
  have ha := inv_pos.2 (productionConstant_one_pos hν hβ₀)
  filter_upwards [eventually_sizeBoundTotal_le β₀ hν ha hβ hCE hK]
    with δ hδ A S ρ ρ' ϖ E hA hS hρ hρδ hϖ hϖδ hE hEρ hratio
  have hS0 : 0 ≤ S := (productionConstant_nonneg β₀ hν.le hA).trans hS
  have hSρ : 0 ≤ S * ρ := mul_nonneg hS0 hρ
  have hratio' : S * ρ ≤ (1 + β₀) ^ 6 * (S * ρ') :=
    (mul_le_mul_of_nonneg_left hratio hS0).trans_eq (mul_left_comm _ _ _)
  have hunit := hδ (S * ρ) (S * ρ') ϖ E hSρ hρδ hϖ hϖδ hE hEρ hratio'
  rw [productionConstant_inv_productionConstant_one hν hβ₀, oldRootedTotal_one_mul] at hunit
  refine le_trans ?_ (hunit.trans_eq (by ring))
  gcongr
  exact sizeBoundTotal_le_sizeBoundTotal hν.le (by positivity) (oldRootedTotal_nonneg hK hE hSρ)
    (mul_le_inv_productionConstant_one_mul hν hβ₀ hS hρ)

end CoreLean.WilsonLoop
