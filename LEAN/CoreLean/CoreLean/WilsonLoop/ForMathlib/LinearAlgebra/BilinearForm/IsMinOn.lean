module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Order.Filter.Extr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The minimisers of a positive semidefinite quadratic form on an affine subspace

Let `b` be a symmetric bilinear form on a module `M` over a linearly ordered field, let
`f : M → N` be linear, and let `b v v ≥ 0` for every `v` in the kernel of `f`.  On the affine
subspace `{x | f x = f x₀}` through `x₀`, the quadratic form `x ↦ b x x` is least at `x₀` exactly
when `x₀` is a critical point there: `b x₀ v = 0` for every `v` in the kernel of `f`.  Indeed
`b (x₀ + v) (x₀ + v) = b x₀ x₀ + 2 b x₀ v + b v v`.

## Main statements

* `LinearMap.BilinForm.IsSymm.apply_add_add`: `b (x + v) (x + v) = b x x + 2 b x v + b v v`.
* `LinearMap.BilinForm.isMinOn_iff_forall_apply_eq_zero`: `x₀` minimises `b x x` on
  `{x | f x = f x₀}` iff `b x₀ v = 0` for all `v ∈ ker f`.
-/

namespace LinearMap.BilinForm

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {b : LinearMap.BilinForm R M}

/-- The expansion of the quadratic form of a symmetric bilinear form:
`b (x + v) (x + v) = b x x + 2 b x v + b v v`. -/
theorem IsSymm.apply_add_add (hb : b.IsSymm) (x v : M) :
    b (x + v) (x + v) = b x x + 2 * b x v + b v v := by
  have h := hb.eq v x
  simp only [map_add, LinearMap.add_apply, h]
  ring

end CommRing

section Ordered

variable {R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {b : LinearMap.BilinForm R M}

/-- **The minimisers of a positive semidefinite quadratic form on an affine subspace are its
critical points**: for a symmetric bilinear form `b` and a linear map `f` with `b v v ≥ 0` on the
kernel of `f`, the quadratic form `x ↦ b x x` is least on `{x | f x = f x₀}` at `x₀` iff
`b x₀ v = 0` for every `v` with `f v = 0`. -/
theorem isMinOn_iff_forall_apply_eq_zero (hb : b.IsSymm) (f : M →ₗ[R] N)
    (hpos : ∀ v, f v = 0 → 0 ≤ b v v) (x₀ : M) :
    IsMinOn (fun x ↦ b x x) {x | f x = f x₀} x₀ ↔ ∀ v, f v = 0 → b x₀ v = 0 := by
  constructor
  · intro h v hv
    -- compare `x₀` with `x₀ + t v` for `t = -c / (b v v + 1)`, `c = b x₀ v`
    set c := b x₀ v
    set q := b v v
    have hq : 0 ≤ q := hpos v hv
    have hq1 : 0 < q + 1 := by linarith
    have ht := h (a := x₀ + (-c / (q + 1)) • v) (by simp [hv])
    simp only [Set.mem_ofPred_eq, hb.apply_add_add, map_smul, LinearMap.smul_apply,
      smul_eq_mul] at ht
    have key : c ^ 2 * (q + 2) ≤ 0 := by
      have e : -c / (q + 1) * (-c / (q + 1) * q) + 2 * (-c / (q + 1) * c) =
          -(c ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ -(c ^ 2 * (q + 2)) / (q + 1) ^ 2 := by
        rw [← e]
        change b x₀ x₀ ≤ _ at ht
        linarith
      rw [le_div_iff₀ (by positivity), zero_mul] at this
      linarith
    have : c ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg c]) (sq_nonneg c)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  · intro h x hx
    have hv : f (x - x₀) = 0 := by simp only [map_sub, sub_eq_zero]; exact hx
    have e := hb.apply_add_add x₀ (x - x₀)
    rw [add_sub_cancel, h _ hv, mul_zero, add_zero] at e
    change b x₀ x₀ ≤ b x x
    rw [e]
    exact le_add_of_nonneg_right (hpos _ hv)

end Ordered

end LinearMap.BilinForm
