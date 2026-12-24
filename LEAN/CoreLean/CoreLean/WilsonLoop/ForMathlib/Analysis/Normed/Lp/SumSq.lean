module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-!
# Two inequalities of finite `ℓ²` sums

* **The triangle inequality of `ℓ²`** for a finite family of vectors, in coordinates:
  `√(Σ_k ‖Σ_{i ∈ s} z_i(k)‖²) ≤ Σ_{i ∈ s} √(Σ_k ‖z_i(k)‖²)`.  It is `norm_sum_le` in `PiLp 2`.
* **A weighted orthogonal projection is a contraction**: for weights `w ≥ 0` and vectors
  `c, d ∈ ℂ^ι`, the residual `c - σ d` of the projection of `c` onto `ℂ d` for the weighted inner
  product `⟨x, y⟩_w = Σ_i w_i \overline{x_i} y_i`, `σ = ⟨d, c⟩_w / ⟨d, d⟩_w`, has
  `Σ_i w_i |c_i - σ d_i|² ≤ Σ_i w_i |c_i|²` (with `σ = 0` when `⟨d, d⟩_w = 0`).

Mathlib candidates, for `Mathlib/Analysis/Normed/Lp/PiLp.lean` and
`Mathlib/Analysis/Complex/Basic.lean`.

## Main statements

* `Finset.sqrt_sum_norm_sum_sq_le`: the triangle inequality of `ℓ²` in coordinates.
* `Complex.sum_mul_norm_sub_div_mul_sq_le`: the weighted projection is a contraction.
-/

open Finset

namespace Finset

/-- **The triangle inequality of `ℓ²`**, in coordinates: for a finite family `z i` of vectors of
`κ → E`, `√(Σ_k ‖Σ_{i ∈ s} z_i(k)‖²) ≤ Σ_{i ∈ s} √(Σ_k ‖z_i(k)‖²)`. -/
theorem sqrt_sum_norm_sum_sq_le {ι κ E : Type*} [Fintype κ] [SeminormedAddCommGroup E]
    (s : Finset ι) (z : ι → κ → E) :
    √(∑ k, ‖∑ i ∈ s, z i k‖ ^ 2) ≤ ∑ i ∈ s, √(∑ k, ‖z i k‖ ^ 2) := by
  have h (f : κ → E) : √(∑ k, ‖f k‖ ^ 2) = ‖WithLp.toLp 2 f‖ :=
    (PiLp.norm_eq_of_L2 (β := fun _ : κ ↦ E) _).symm
  have hsum : (fun k ↦ ∑ i ∈ s, z i k) = ∑ i ∈ s, z i := by
    ext k
    simp
  rw [h, hsum, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
  rw [h]

end Finset

namespace Complex

/-- **A weighted orthogonal projection is a contraction**: for weights `w ≥ 0` and `c, d ∈ ℂ^ι`,
with `T = Σ_j w_j \overline{d_j} c_j` and `S = Σ_j w_j |d_j|²`,
`Σ_i w_i |c_i - (T/S) d_i|² ≤ Σ_i w_i |c_i|²`; the difference is `|T|²/S`. -/
theorem sum_mul_norm_sub_div_mul_sq_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (c d : ι → ℂ) :
    ∑ i, w i * ‖c i - (∑ j, (w j : ℂ) * (starRingEnd ℂ (d j) * c j)) /
        ((∑ j, w j * ‖d j‖ ^ 2 : ℝ) : ℂ) * d i‖ ^ 2 ≤ ∑ i, w i * ‖c i‖ ^ 2 := by
  set T : ℂ := ∑ j, (w j : ℂ) * (starRingEnd ℂ (d j) * c j)
  set S : ℝ := ∑ j, w j * ‖d j‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sq_nonneg _)
  rcases hS.eq_or_lt with hS0 | hS0
  · simp [← hS0]
  set σ : ℂ := T / S
  -- `|c - σ d|² = |c|² - 2 Re(σ̄ d̄ c) + |σ|² |d|²`, summed with the weights
  have hterm (i : ι) : ‖c i - σ * d i‖ ^ 2 =
      ‖c i‖ ^ 2 - 2 * (starRingEnd ℂ σ * (starRingEnd ℂ (d i) * c i)).re +
        ‖σ‖ ^ 2 * ‖d i‖ ^ 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im]
    ring
  have hre : ∑ i, w i * (starRingEnd ℂ σ * (starRingEnd ℂ (d i) * c i)).re =
      (starRingEnd ℂ σ * T).re := by
    simp only [T, mul_sum, re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  have hσT : (starRingEnd ℂ σ * T).re = ‖T‖ ^ 2 / S := by
    rw [map_div₀, conj_ofReal, div_mul_eq_mul_div, ← normSq_eq_conj_mul_self, ← ofReal_div,
      ofReal_re, normSq_eq_norm_sq]
  have hσ : ‖σ‖ ^ 2 = ‖T‖ ^ 2 / S ^ 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hS, div_pow]
  calc ∑ i, w i * ‖c i - σ * d i‖ ^ 2
      = ∑ i, w i * ‖c i‖ ^ 2 - 2 * ∑ i, w i * (starRingEnd ℂ σ * (starRingEnd ℂ (d i) * c i)).re +
          ‖σ‖ ^ 2 * S := by
        simp only [hterm, S, mul_sum, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
        congr 1
        · congr 1
          exact sum_congr rfl fun i _ ↦ by ring
        · exact sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, w i * ‖c i‖ ^ 2 - ‖T‖ ^ 2 / S := by
        rw [hre, hσT, hσ]
        field_simp
        ring
    _ ≤ ∑ i, w i * ‖c i‖ ^ 2 := sub_le_self _ (by positivity)

end Complex
