module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.List.OfFn

/-!
# Telescoping products of conjugated factors in a monoid

In a monoid `M`, the product of the factors `g_i a_i g_{i+1}⁻¹`, `i < m`, for units
`g_0, …, g_m`, telescopes: it is `g_0 (a_0 ⋯ a_{m-1}) g_m⁻¹`.  Mathlib has the telescopes without
middle factors, `∏_k f_{k+1} / f_k = f_m / f_0` in a commutative group (`List.prod_range_div`) and
`∏_k f_k / f_{k+1} = f_0 / f_m` in any group (`List.prod_range_div'`); this is the version with a
factor `a_i` between consecutive units, in a monoid: the transformation law of a product of
transports under a gauge transformation.

## Main statements

* `List.prod_ofFn_units_mul_mul_inv`: `∏_i (g_i a_i g_{i+1}⁻¹) = g_0 (∏_i a_i) g_m⁻¹` for units
  `g_i` of a monoid.
* `List.prod_ofFn_mul_mul_inv`: the same in a group.
-/

@[expose] public section

namespace List

variable {M : Type*} [Monoid M]

/-- **Telescoping of conjugated factors**: for units `g_0, …, g_m` of a monoid and factors
`a_0, …, a_{m-1}`, `∏_{i < m} (g_i a_i g_{i+1}⁻¹) = g_0 (∏_{i < m} a_i) g_m⁻¹`, the products
taken in the order of the indices. -/
theorem prod_ofFn_units_mul_mul_inv {m : ℕ} (g : Fin (m + 1) → Mˣ) (a : Fin m → M) :
    (ofFn fun i ↦ (g i.castSucc : M) * a i * ↑(g i.succ)⁻¹).prod =
      g 0 * (ofFn a).prod * ↑(g (Fin.last m))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i ↦ g i.succ) fun i ↦ a i.succ
    simp only [Fin.succ_castSucc, Fin.succ_last] at h
    rw [ofFn_succ, prod_cons, h, ofFn_succ, prod_cons]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, mul_assoc, Units.inv_mul_cancel_left]

/-- **Telescoping of conjugated factors in a group**:
`∏_{i < m} (g_i a_i g_{i+1}⁻¹) = g_0 (∏_{i < m} a_i) g_m⁻¹`. -/
theorem prod_ofFn_mul_mul_inv {G : Type*} [Group G] {m : ℕ} (g : Fin (m + 1) → G)
    (a : Fin m → G) :
    (ofFn fun i ↦ g i.castSucc * a i * (g i.succ)⁻¹).prod =
      g 0 * (ofFn a).prod * (g (Fin.last m))⁻¹ :=
  prod_ofFn_units_mul_mul_inv (toUnits ∘ g) a

end List
