module

public import CoreLean.TorusFourier

/-!
# The transform of a correlation on the torus `(ℤ/N)^4`

For functions `f`, `g`, `k` on upstream's torus `TorusFourier.Tor N = (ℤ/N)^4`, the transforms of
`f` and `g` against the series `Σ_x k(x) χ_s(x)` of `k` give the correlation
`N⁴ Σ_{y,x} \overline{f(y)} k(x) g(y + x)` (`TorusFourier.sum_star_hat_mul_mul_hat`): a
translation invariant (Toeplitz) form is diagonal in the transforms.  For `k = δ₀` and `f = g` it
is upstream's `TorusFourier.parseval`.  The statements are about upstream's
`CoreLean/TorusFourier.lean` and can be offered there.

## Main statements

* `TorusFourier.sum_ch_mul_hat`: `Σ_s χ_s(w) ĝ(s) = N⁴ g(w)`.
* `TorusFourier.sum_star_hat_mul_mul_hat`: the transform of a correlation.
-/

@[expose] public section

open Finset

namespace CoreLean.TorusFourier

variable {N : ℕ} [NeZero N]

/-- `Σ_s χ_s(w) ĝ(s) = N⁴ g(w)`, the inversion formula (`inv_hat`). -/
theorem sum_ch_mul_hat (g : Tor N → ℂ) (w : Tor N) : ∑ s, ch s w * hat g s = (N : ℂ) ^ 4 * g w := by
  have h := congrFun (inv_hat g) w
  rw [inv] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ N4_ne, one_mul]

/-- **The transform of a correlation**: `Σ_s \overline{f̂(s)} k̂(-s) ĝ(s) = N⁴ Σ_{y,x}
\overline{f(y)} k(x) g(y + x)`, with `k̂(-s) = Σ_x k(x) χ_s(x)`. -/
theorem sum_star_hat_mul_mul_hat (f g k : Tor N → ℂ) :
    ∑ s, star (hat f s) * (∑ x, k x * ch s x) * hat g s =
      (N : ℂ) ^ 4 * ∑ y, ∑ x, star (f y) * k x * g (y + x) := by
  have hstar (s : Tor N) : star (hat f s) = ∑ y, ch s y * star (f y) := by
    simp only [hat, star_sum, star_mul', Complex.star_def, conj_ch, neg_neg]
  have hs (s : Tor N) : star (hat f s) * (∑ x, k x * ch s x) * hat g s =
      ∑ y, ∑ x, star (f y) * k x * (ch s (y + x) * hat g s) := by
    rw [hstar, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [ch_add_right]
    ring
  simp only [hs]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, sum_ch_mul_hat]
  ring

end CoreLean.TorusFourier
