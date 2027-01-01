module

import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Field.GeomSum
public import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.LoopRecursion

/-!
# The first family at the boundary — Supplement `lem:young-constants`

## Main statements

* `sum_pow_lag_mul_le` sums a sequence bounded by `A + B * r ^ (j - J)` against one
  geometric kernel. `sum_boundary_first_le` applies the estimate twice.
* `sum_boundary_first_le_of_comparisonWeight` bounds the first double sum in the
  boundary estimate for `F_n`, including the mesh error and the orders below `J`.

## Implementation notes

For the displayed sum in the proof of `lem:young-constants`, the kernel ratios are
`u = L^4 exp (-(1 - θ) 6 (1 + log L))` and `v = L^(-β')` in the
Supplement, with `a = 1/L` for the mesh. We allow arbitrary ratios below a common rate
`r ≤ 1` for the kernels, and rates at most `r` for the mesh and the comparison weight.
Natural subtraction makes the power equal to one before the cutoff, even when `n < J`.

## References

Supplement `eq:comparison-scales`, `lem:young-constants` and `prop:theorem-two-pullback`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop

open Finset

/-- One geometric sum in Supplement `lem:young-constants`. A constant plus a geometric
tail starting at `J` acquires a factor of at most `(1 - q / r)⁻¹` under convolution.
The two coefficients may vanish independently. -/
theorem sum_pow_lag_mul_le {n J : ℕ} {q r A B : ℝ} {f : ℕ → ℝ}
    (hq : 0 ≤ q) (hqr : q < r) (hr : r ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ j ≤ n, f j ≤ A + B * r ^ (j - J)) :
    ∑ j ∈ range (n + 1), q ^ (n - j) * f j ≤
      (1 - q / r)⁻¹ * (A + B * r ^ (n - J)) := by
  have hr₀ : 0 < r := hq.trans_lt hqr
  have hs : ∀ j ∈ range (n + 1), j ≤ n := fun j hj ↦ Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsum := sum_pow_sub_le_inv_one_sub hs (div_nonneg hq hr₀.le) ((div_lt_one hr₀).mpr hqr)
  calc
    _ ≤ ∑ j ∈ range (n + 1),
          ((q / r) ^ (n - j) * A + q ^ (n - j) * (B * r ^ (j - J))) := by
      refine sum_le_sum fun j hj ↦ ?_
      refine (mul_le_mul_of_nonneg_left (hf j (hs j hj)) (pow_nonneg hq _)).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hq (le_div_self hq hr₀ hr) _) hA) le_rfl
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right hsum hA) ?_
      simpa only [zero_add, div_eq_inv_mul] using
        sum_pow_sub_mul_le_of_le_add_pow (l := J) (x := fun j ↦ B * r ^ (j - J))
          hs hB (le_refl 0) hq hqr hr (fun _ _ ↦ by rw [zero_add])

/-- Supplement `lem:young-constants`. Summing first over the order `j` and then over
the largest layer `i` costs one geometric factor for each kernel. -/
theorem sum_boundary_first_le {n J : ℕ} {u v r A B : ℝ} {f : ℕ → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hur : u < r) (hvr : v < r) (hr : r ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∀ j ≤ n, f j ≤ A + B * r ^ (j - J)) :
    ∑ i ∈ range (n + 1), u ^ (n - i) *
      (∑ j ∈ range (i + 1), v ^ (i - j) * f j) ≤
      (1 - u / r)⁻¹ * (1 - v / r)⁻¹ * (A + B * r ^ (n - J)) := by
  have hv₀ : 0 ≤ (1 - v / r)⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one (hv.trans_lt hvr)).mpr hvr).le)
  rw [mul_assoc, mul_add (1 - v / r)⁻¹, ← mul_assoc (1 - v / r)⁻¹ B]
  refine sum_pow_lag_mul_le hu hur hr (mul_nonneg hv₀ hA) (mul_nonneg hv₀ hB) ?_
  intro i hi
  rw [mul_assoc, ← mul_add]
  exact sum_pow_lag_mul_le hv hvr hr hA hB fun j hj ↦ hf j (hj.trans hi)

/-- The first-family sum at the boundary in Supplement `lem:young-constants`, for any
order `n`. We assume the trial bound `e j ≤ U * comparisonWeight Λ t w G j` through `n`
for the weights of `eq:comparison-scales`, as in the maximum argument of `lem:young-constants`.
We also assume `G j ≤ 1` there, as holds for the reference couplings of [WL] `eq:tube-couplings`.
The reduction of the cell readings to this numerical sum using `prop:theorem-two-pullback`
is separate. -/
theorem sum_boundary_first_le_of_comparisonWeight
    {n J : ℕ} {u v r t a Λ w U : ℝ} {G e : ℕ → ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hur : u < r) (hvr : v < r) (hr : r ≤ 1)
    (ht : 0 ≤ t) (htr : t ≤ r) (ha : 0 ≤ a) (har : a ≤ r)
    (hΛ : 0 ≤ Λ) (hw : 0 ≤ w) (hU : 0 ≤ U)
    (hg : ∀ j ≤ n, G j ≤ 1)
    (he : ∀ j ≤ n, e j ≤ U * comparisonWeight Λ t w G j) :
    ∑ i ∈ range (n + 1), u ^ (n - i) *
      (∑ j ∈ range (i + 1), v ^ (i - j) * (e j + a ^ j + if j < J then 1 else 0)) ≤
      (1 - u / r)⁻¹ * (1 - v / r)⁻¹ *
        (U * w + (U * Λ * (n + 1) + 2) * r ^ (n - J)) := by
  refine sum_boundary_first_le hu hv hur hvr hr (mul_nonneg hU hw) (by positivity) ?_
  intro j hj
  have hr₀ := hu.trans hur.le
  have hpow {x : ℝ} (hx : 0 ≤ x) (hxr : x ≤ r) : x ^ j ≤ r ^ (j - J) :=
    (pow_le_pow_left₀ hx hxr j).trans (pow_le_pow_of_le_one hr₀ hr (Nat.sub_le j J))
  have hcut : (if j < J then (1 : ℝ) else 0) ≤ r ^ (j - J) := by
    split
    next h => rw [Nat.sub_eq_zero_of_le h.le, pow_zero]
    next => exact pow_nonneg hr₀ _
  have hm : comparisonWeight Λ t w G j ≤ Λ * (n + 1) * r ^ (j - J) + w := by
    unfold comparisonWeight
    refine add_le_add ?_ (mul_le_of_le_one_left hw (hg j hj))
    exact mul_le_mul (by gcongr) (hpow ht htr) (pow_nonneg ht j) (by positivity)
  calc
    _ ≤ U * (Λ * (n + 1) * r ^ (j - J) + w) + r ^ (j - J) + r ^ (j - J) :=
      add_le_add (add_le_add ((he j hj).trans (mul_le_mul_of_nonneg_left hm hU))
        (hpow ha har)) hcut
    _ = _ := by ring

end CoreLean.WilsonLoop
