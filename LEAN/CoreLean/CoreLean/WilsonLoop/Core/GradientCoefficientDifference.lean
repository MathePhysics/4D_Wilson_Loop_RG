module

public import CoreLean.WilsonLoop.Core.GradientProducts

/-!
# Gradient coefficients at two spacings

## Main statements

* `norm_gradientCoeff_sub_le` compares one coefficient at two bonds on independent lattices.
* `GradientIndex.norm_gradientCoeff_sub_apply_le` gives the coefficient comparison in
  `exists_localFormProduct_tensor` for the triples of `bondProduct_eq_localFormProduct`.

## Implementation notes

Subtract the spacing-independent commutators in the two expansions. The field differences
contribute at most `d` at the base and `2 * d` on the incoming bond. The transports enter
only through the two expansion errors.

## References

Supplement `prop:two-run-gradients`, `eq:gradient-products`, `eq:neighbouring-fields`,
`lem:two-lattice-products`, `eq:local-form-product` and `eq:two-run-gradient-triple`.
-/

public section

open scoped Matrix.Norms.L2Operator
open BakerCampbellHausdorff

namespace CoreLean.WilsonLoop

open LatticePaths RelativeAverage

variable {N n m : ℕ} {U : Config N n} {V : Config N m} {A : Form1 N n} {B : Form1 N m}
  {a t M ε d : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Leading operator in Supplement `eq:gradient-products`, with `Y` the incoming field. -/
private noncomputable def gradientLeading (X Y : Mat) (back : Bool) : Mat →L[ℂ] Mat :=
  if back then -((Complex.I / 2) • ad ℂ X + Complex.I • ad ℂ Y)
  else (Complex.I / 2) • ad ℂ X

/-- One of the two errors in the expansion in Supplement `prop:two-run-gradients`. -/
private theorem norm_gradientCoeff_sub_leading (ha : 0 < a) (μ ν : Fin 4) (x : Site n) (b : Bool)
    (hU : IsU (U ν (x - unit n ν)))
    (hx : IsSelfAdjoint (A μ x)) (hy : IsSelfAdjoint (A ν (x - unit n ν)))
    (mx : ‖A μ x‖ ≤ M) (my : ‖A ν (x - unit n ν)‖ ≤ M)
    (hu : ‖AdL (U ν (x - unit n ν)) - 1‖ ≤ ε) :
    ‖gradientCoeff a U A μ ν x b - gradientLeading (A μ x) (A ν (x - unit n ν)) b‖ ≤
      8 * (a * M ^ 2 + ε * M) := by
  have h := norm_gradientCoeff_expansion ha μ ν x hU hx hy mx my hu
  cases b
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  · rw [gradientLeading, ite_eq_left rfl, sub_neg_eq_add, ← add_assoc]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h

/-- Difference of the leading terms in Supplement `prop:two-run-gradients` for either
plaquette of `eq:gradient-products`. -/
private theorem norm_gradientLeading_sub_le {X Y X' Y' : Mat} (b : Bool) (hd : 0 ≤ d)
    (hx : ‖X' - X‖ ≤ d) (hy : ‖Y' - Y‖ ≤ d) :
    ‖gradientLeading X' Y' b - gradientLeading X Y b‖ ≤ 3 * d := by
  have had {P Q : Mat} (h : ‖P - Q‖ ≤ d) : ‖ad ℂ P - ad ℂ Q‖ ≤ 2 * d := by
    have e : ad ℂ P - ad ℂ Q = ad ℂ (P - Q) := by
      ext1 Z
      rw [sub_apply, ad_apply, ad_apply, ad_apply, sub_mul, mul_sub, sub_sub_sub_comm]
    rw [e]
    exact (norm_ad_le _).trans (mul_le_mul_of_nonneg_left h zero_le_two)
  have hbase : ‖(Complex.I / 2) • ad ℂ X' - (Complex.I / 2) • ad ℂ X‖ ≤ d := by
    rw [← smul_sub, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
    linarith only [had hx]
  unfold gradientLeading
  split
  · rw [neg_sub_neg, norm_sub_rev, add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    rw [← smul_sub Complex.I, norm_smul Complex.I, Complex.norm_I, one_mul]
    linarith only [hbase, had hy]
  · linarith only [hbase, hd]

/-- Local coefficient comparison for Supplement `eq:gradient-products` in the proof of
`prop:two-run-gradients`. Assume unitary incoming transports and Hermitian fields at the
indicated bonds. The flat gauge bounds, field bounds and two field differences are assumed
here (expected from the step on the fields in `prop:two-run-gradients`, using
`eq:neighbouring-fields`). The sites and spacings are independent. -/
theorem norm_gradientCoeff_sub_le (μ ν : Fin 4) (x : Site n) (z : Site m) (b : Bool)
    (ha : 0 < a) (ht : 0 < t) (hd : 0 ≤ d)
    (hU : IsU (U ν (x - unit n ν))) (hV : IsU (V ν (z - unit m ν)))
    (hAx : IsSelfAdjoint (A μ x)) (hAy : IsSelfAdjoint (A ν (x - unit n ν)))
    (hBz : IsSelfAdjoint (B μ z)) (hBw : IsSelfAdjoint (B ν (z - unit m ν)))
    (mAx : ‖A μ x‖ ≤ M) (mAy : ‖A ν (x - unit n ν)‖ ≤ M)
    (mBz : ‖B μ z‖ ≤ M) (mBw : ‖B ν (z - unit m ν)‖ ≤ M)
    (hu : ‖AdL (U ν (x - unit n ν)) - 1‖ ≤ ε) (hv : ‖AdL (V ν (z - unit m ν)) - 1‖ ≤ ε)
    (hx : ‖B μ z - A μ x‖ ≤ d) (hy : ‖B ν (z - unit m ν) - A ν (x - unit n ν)‖ ≤ d) :
    ‖gradientCoeff t V B μ ν z b - gradientCoeff a U A μ ν x b‖ ≤
      8 * (a * M ^ 2 + ε * M) + 8 * (t * M ^ 2 + ε * M) + 3 * d := by
  have hA := norm_gradientCoeff_sub_leading ha μ ν x b hU hAx hAy mAx mAy hu
  have hB := norm_gradientCoeff_sub_leading ht μ ν z b hV hBz hBw mBz mBw hv
  have h := dist_triangle4_right (gradientCoeff t V B μ ν z b) (gradientCoeff a U A μ ν x b)
    (gradientLeading (B μ z) (B ν (z - unit m ν)) b)
    (gradientLeading (A μ x) (A ν (x - unit n ν)) b)
  simp only [dist_eq_norm_sub] at h
  rw [add_comm (8 * (a * M ^ 2 + ε * M))]
  exact h.trans (add_le_add (add_le_add hB hA) (norm_gradientLeading_sub_le b hd hx hy))

section

variable (i : GradientIndex) (y : Site n) (z : Site m)

local notation "μ" => i.shift.μ
local notation "ν" => i.shift.ν
local notation "w" => ofs z (-i.shift.d)

/-- Pointwise coefficient hypothesis of Supplement `lem:two-lattice-products` after
`bondProduct_eq_localFormProduct`. For a coarse bond at `y` and a fine plaquette at `z`,
the fine bond starts at `ofs z (-i.shift.d)`. For the hypothesis `he` of
`exists_localFormProduct_tensor`, take `y ∈ S i.shift.μ` and `z` satisfying `PlaqIn` in the
box above `ofs y i.shift.d`.

The local gauge and field estimates at this pair and the numerical bound by `η * C` are
assumed here (expected from `prop:two-run-gradients`). The estimate applies to every
matrix, including when `C = 0`. -/
theorem GradientIndex.norm_gradientCoeff_sub_apply_le {η C : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hd : 0 ≤ d)
    (hU : IsU (U ν (y - unit n ν))) (hV : IsU (V ν (w - unit m ν)))
    (hAy : IsSelfAdjoint (A μ y) ∧ ‖A μ y‖ ≤ M)
    (hAν : IsSelfAdjoint (A ν (y - unit n ν)) ∧ ‖A ν (y - unit n ν)‖ ≤ M)
    (hBw : IsSelfAdjoint (B μ w) ∧ ‖B μ w‖ ≤ M)
    (hBν : IsSelfAdjoint (B ν (w - unit m ν)) ∧ ‖B ν (w - unit m ν)‖ ≤ M)
    (hu : ‖AdL (U ν (y - unit n ν)) - 1‖ ≤ ε) (hv : ‖AdL (V ν (w - unit m ν)) - 1‖ ≤ ε)
    (hx : ‖B μ w - A μ y‖ ≤ d) (hy : ‖B ν (w - unit m ν) - A ν (y - unit n ν)‖ ≤ d)
    (hη : 8 * (a * M ^ 2 + ε * M) + 8 * (t * M ^ 2 + ε * M) + 3 * d ≤ η * C) (Z : Mat) :
    ‖(gradientCoeff t V B μ ν w i.2.2).toLinearMap.restrictScalars ℝ Z -
      (gradientCoeff a U A μ ν y i.2.2).toLinearMap.restrictScalars ℝ Z‖ ≤ η * C * ‖Z‖ := by
  have h := norm_gradientCoeff_sub_le μ ν y w i.2.2 ha ht hd hU hV hAy.1 hAν.1 hBw.1 hBν.1
    hAy.2 hAν.2 hBw.2 hBν.2 hu hv hx hy
  let F := gradientCoeff t V B μ ν w i.2.2 - gradientCoeff a U A μ ν y i.2.2
  exact ((F.restrictScalars ℝ).le_opNorm Z).trans
    (mul_le_mul_of_nonneg_right (h.trans hη) (norm_nonneg Z))

end

end CoreLean.WilsonLoop
