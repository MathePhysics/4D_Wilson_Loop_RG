module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

/-!
# Affine one-forms on a lattice

A one-form on `ℤ^ι` with the values `A_ν(n) = g_ν + ∑_κ n_κ G_{κν}` at the bonds `⟨n, n + e_ν⟩` is
the sum of an exact form `dμ`, for a quadratic function `μ`, and of the linear form
`L^F_ν(n) = ½ ∑_κ n_κ F_{κν}` of its constant curvature `F = G - Gᵀ`: the symmetric part of `G` is
exact.

## Main definitions

* `AffineOneForm.eval g G ν n`: the value `g_ν + ∑_κ n_κ G_{κν}`.
* `AffineOneForm.potential g G n`: the function `μ`.
* `AffineOneForm.linearOfCurvature F ν n`: the form `L^F_ν(n)`.

## Main statements

* `AffineOneForm.potential_add_single_sub`: `dμ` is affine, with the symmetric part of `G`.
* `AffineOneForm.eval_eq_potential_add_linearOfCurvature`: the decomposition.

## Implementation notes

The points have coordinates in a commutative ring `R` in which `2` is invertible, and the forms
take values in an `R`-module; the lattice `ℤ^ι` is the case of integral coordinates in `R = ℝ`. The
bounds of the two parts are in `ForMathlib/Analysis/Normed/Module/AffineOneForm.lean`.

A Mathlib candidate, for a new file `Mathlib/Algebra/Module/AffineOneForm.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, Step 5, and its hypothesis (c′)
  for `L^F_y`.
-/

public section

open Finset

namespace AffineOneForm

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]

/-- The affine one-form `g_ν + ∑_κ n_κ G_{κν}`. -/
@[expose] def eval (g : ι → M) (G : ι → ι → M) (ν : ι) (n : ι → R) : M :=
  g ν + ∑ κ, n κ • G κ ν

variable [Invertible (2 : R)]

/-- The quadratic function `μ(n) = ∑_ν n_ν (g_ν - ½ G_{νν}) + ½ ∑_{κ,ν} n_κ n_ν S_{κν}`, with the
symmetric part `S = ½ (G + Gᵀ)` of `G`. -/
@[expose] def potential (g : ι → M) (G : ι → ι → M) (n : ι → R) : M :=
  ∑ ν, n ν • (g ν - (⅟2 : R) • G ν ν) +
    (⅟2 : R) • ∑ κ, ∑ ν, (n κ * n ν) • (⅟2 : R) • (G κ ν + G ν κ)

/-- The linear one-form `L^F_ν(n) = ½ ∑_κ n_κ F_{κν}`; its curvature is `F` if `F` is
antisymmetric. -/
@[expose] def linearOfCurvature (F : ι → ι → M) (ν : ι) (n : ι → R) : M :=
  (⅟2 : R) • ∑ κ, n κ • F κ ν

variable [DecidableEq ι]

omit [Invertible (2 : R)] in
/-- The difference of a quadratic form with symmetric coefficients along a coordinate. -/
private theorem sum_sum_add_single_sub {S : ι → ι → M} (hS : ∀ κ ν, S κ ν = S ν κ) (n : ι → R)
    (ν : ι) :
    ∑ κ, ∑ l, ((n + Pi.single ν 1 : ι → R) κ * (n + Pi.single ν 1 : ι → R) l) • S κ l -
      ∑ κ, ∑ l, (n κ * n l) • S κ l = (2 : R) • ∑ κ, n κ • S κ ν + S ν ν := by
  simp only [Pi.add_apply, add_mul, mul_add, add_smul, sum_add_distrib, Pi.single_apply, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_smul, zero_smul, sum_ite_eq', mem_univ,
    ite_true, one_smul]
  have hrow : ∑ κ, ∑ l, (if κ = ν then n l • S κ l else 0) = ∑ l, n l • S l ν := by
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact sum_congr rfl fun l _ ↦ by rw [hS ν l]
  rw [hrow]
  module

/-- **The differences of the potential** are `g_ν + ∑_κ n_κ S_{κν}`, with `S = ½ (G + Gᵀ)`. -/
theorem potential_add_single_sub (g : ι → M) (G : ι → ι → M) (ν : ι) (n : ι → R) :
    potential g G (n + Pi.single ν 1) - potential g G n =
      eval g (fun κ l ↦ (⅟2 : R) • (G κ l + G l κ)) ν n := by
  have hquad := sum_sum_add_single_sub (S := fun κ l ↦ (⅟2 : R) • (G κ l + G l κ))
    (fun κ l ↦ by rw [add_comm]) n ν
  have hlin : ∑ l, (n + Pi.single ν 1 : ι → R) l • (g l - (⅟2 : R) • G l l) =
      ∑ l, n l • (g l - (⅟2 : R) • G l l) + (g ν - (⅟2 : R) • G ν ν) := by
    simp [add_smul, sum_add_distrib, Pi.single_apply]
  have hdiag : (⅟2 : R) • (G ν ν + G ν ν) = G ν ν := by
    rw [← two_smul R, smul_smul, invOf_mul_self, one_smul]
  rw [potential, potential, hlin, add_sub_add_comm, ← smul_sub, hquad, smul_add, smul_smul,
    invOf_mul_self, one_smul, hdiag, eval]
  abel

/-- **An affine one-form is an exact form plus the linear form of its curvature**
(Supplement, `lem:cell-cancellation`, Step 5): `A = dμ + L^F` with `F = G - Gᵀ`. -/
theorem eval_eq_potential_add_linearOfCurvature (g : ι → M) (G : ι → ι → M) (ν : ι)
    (n : ι → R) :
    eval g G ν n = potential g G (n + Pi.single ν 1) - potential g G n +
      linearOfCurvature (fun κ l ↦ G κ l - G l κ) ν n := by
  rw [potential_add_single_sub, eval, eval, linearOfCurvature, smul_sum, add_assoc,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun κ _ ↦ ?_
  rw [smul_comm (⅟2 : R), ← smul_add, ← smul_add, add_add_sub_cancel, ← two_smul R (G κ ν),
    invOf_smul_smul]

end AffineOneForm
