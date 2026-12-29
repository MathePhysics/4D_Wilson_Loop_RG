module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.AffineOneForm
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Bounds of affine one-forms on a lattice

Bounds of the two parts of an affine one-form `A = dμ + L^F`
(`AffineOneForm.eval_eq_potential_add_linearOfCurvature`) with values in a normed space, in terms
of the `ℓ¹`-norm `|n|₁ = ∑_κ |n_κ|` of the point and of bounds `a` of `g` and `b` of `G`.

## Main statements

* `AffineOneForm.norm_eval_le`, `AffineOneForm.norm_linearOfCurvature_le`: the bounds of the form
  and of its linear part.
* `AffineOneForm.norm_potential_add_single_sub_le`: the bound of `dμ` at a unit bond.
* `AffineOneForm.norm_potential_le`: the bound of `μ`.
* `AffineOneForm.norm_potential_sub_le`: the bound of `dμ` at an edge with arbitrary ends.

## Implementation notes

The points have real coordinates, so that the edges need not be bonds of the lattice. The bound of
`dμ` at an arbitrary edge does not use its length.

A Mathlib candidate, for a new file `Mathlib/Analysis/Normed/Module/AffineOneForm.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, Step 5.
-/

public section

open Finset

namespace AffineOneForm

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- An affine form is at most `a + |n|₁ b`, for `‖g_ν‖ ≤ a` and `‖G_{κν}‖ ≤ b`. -/
theorem norm_eval_le {g : ι → E} {G : ι → ι → E} (ν : ι) (n : ι → ℝ) (hg : ‖g ν‖ ≤ a)
    (hG : ∀ κ, ‖G κ ν‖ ≤ b) : ‖eval g G ν n‖ ≤ a + (∑ κ, |n κ|) * b := by
  refine (norm_add_le _ _).trans (add_le_add hg ?_)
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun κ _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hG κ) (abs_nonneg _)

/-- The linear form of the curvature `F` is at most `½ |n|₁ b`, for `‖F_{κν}‖ ≤ b`. -/
theorem norm_linearOfCurvature_le {F : ι → ι → E} (ν : ι) (n : ι → ℝ)
    (hF : ∀ κ, ‖F κ ν‖ ≤ b) :
    ‖linearOfCurvature F ν n‖ ≤ 2⁻¹ * ((∑ κ, |n κ|) * b) := by
  have h := norm_eval_le (g := 0) (a := 0) ν n (by simp) hF
  rw [eval, Pi.zero_apply, zero_add, zero_add] at h
  rw [linearOfCurvature, norm_smul, invOf_eq_inv, Real.norm_of_nonneg (by norm_num)]
  gcongr

/-- The symmetric part of `G` has the bound of `G`. -/
private theorem norm_invOf_two_smul_add_le {x y : E} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b) :
    ‖(⅟2 : ℝ) • (x + y)‖ ≤ b := by
  rw [norm_smul, invOf_eq_inv, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le x y]

/-- At a unit bond the exact part of an affine form is at most `a + |n|₁ b`, for `‖g_ν‖ ≤ a` and
`‖G_{κλ}‖ ≤ b`. -/
theorem norm_potential_add_single_sub_le [DecidableEq ι] {g : ι → E} {G : ι → ι → E} (ν : ι)
    (n : ι → ℝ) (hg : ‖g ν‖ ≤ a) (hG : ∀ κ l, ‖G κ l‖ ≤ b) :
    ‖potential g G (n + Pi.single ν 1) - potential g G n‖ ≤ a + (∑ κ, |n κ|) * b := by
  rw [potential_add_single_sub]
  exact norm_eval_le ν n hg fun κ ↦ norm_invOf_two_smul_add_le (hG κ ν) (hG ν κ)

/-- **The bound of the potential**: `‖μ(n)‖ ≤ |n|₁ a + ½ (|n|₁ + |n|₁²) b`, for `‖g_ν‖ ≤ a` and
`‖G_{κν}‖ ≤ b`. The term linear in `n` comes from the diagonal of `G`. -/
theorem norm_potential_le {g : ι → E} {G : ι → ι → E} (n : ι → ℝ) (hg : ∀ ν, ‖g ν‖ ≤ a)
    (hG : ∀ κ ν, ‖G κ ν‖ ≤ b) :
    ‖potential g G n‖ ≤
      (∑ κ, |n κ|) * a + 2⁻¹ * ((∑ κ, |n κ|) + (∑ κ, |n κ|) ^ 2) * b := by
  have htwo : ‖(⅟2 : ℝ)‖ = 2⁻¹ := by rw [invOf_eq_inv, Real.norm_of_nonneg (by norm_num)]
  have hlin : ‖∑ ν, n ν • (g ν - (⅟2 : ℝ) • G ν ν)‖ ≤ (∑ κ, |n κ|) * (a + 2⁻¹ * b) := by
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun ν _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add (hg ν) ?_)
    rw [norm_smul, htwo]
    gcongr
    exact hG ν ν
  have hquad : ‖∑ κ, ∑ ν, (n κ * n ν) • (⅟2 : ℝ) • (G κ ν + G ν κ)‖ ≤ (∑ κ, |n κ|) ^ 2 * b := by
    rw [sq, sum_mul_sum, sum_mul]
    refine norm_sum_le_of_le _ fun κ _ ↦ ?_
    rw [sum_mul]
    refine norm_sum_le_of_le _ fun ν _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    gcongr
    exact norm_invOf_two_smul_add_le (hG κ ν) (hG ν κ)
  calc ‖potential g G n‖
      ≤ (∑ κ, |n κ|) * (a + 2⁻¹ * b) + 2⁻¹ * ((∑ κ, |n κ|) ^ 2 * b) := by
        refine (norm_add_le _ _).trans (add_le_add hlin ?_)
        rw [norm_smul, htwo]
        gcongr
    _ = _ := by ring

/-- **The bound of the exact part at an arbitrary edge** (Supplement, `lem:cell-cancellation`,
Step 5, at the edges other than the bonds of `Q`): `‖μ(m) - μ(n)‖ ≤ 2 (ρ a + ρ² b)` for points with
`|m|₁, |n|₁ ≤ ρ`, where `ρ ≥ 1`. -/
theorem norm_potential_sub_le {g : ι → E} {G : ι → ι → E} {m n : ι → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hm : ∑ κ, |m κ| ≤ ρ) (hn : ∑ κ, |n κ| ≤ ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ∀ ν, ‖g ν‖ ≤ a) (hG : ∀ κ ν, ‖G κ ν‖ ≤ b) :
    ‖potential g G m - potential g G n‖ ≤ 2 * (ρ * a + ρ ^ 2 * b) := by
  have key {k : ι → ℝ} (hk : ∑ κ, |k κ| ≤ ρ) : ‖potential g G k‖ ≤ ρ * a + ρ ^ 2 * b := by
    have hk₀ : 0 ≤ ∑ κ, |k κ| := sum_nonneg fun κ _ ↦ abs_nonneg (k κ)
    calc ‖potential g G k‖
        ≤ (∑ κ, |k κ|) * a + 2⁻¹ * ((∑ κ, |k κ|) + (∑ κ, |k κ|) ^ 2) * b :=
          norm_potential_le k hg hG
      _ ≤ ρ * a + 2⁻¹ * (ρ ^ 2 + ρ ^ 2) * b := by
          gcongr
          exact hk.trans (le_self_pow₀ hρ two_ne_zero)
      _ = _ := by ring
  linarith [norm_sub_le (potential g G m) (potential g G n), key hm, key hn]

end AffineOneForm
