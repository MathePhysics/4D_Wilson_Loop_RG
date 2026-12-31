module

public import Mathlib.Analysis.RCLike.Basic

/-!
# Means in a normed space

The mean `c⁻¹ • ∑ i ∈ s, f i` over a finite set `s` of `c` elements, in a normed space over `ℝ` or
`ℂ`, is as close to a point as its terms are.

## Main statements

* `Finset.norm_inv_smul_sum_sub_le`: `‖c⁻¹ • ∑ i ∈ s, f i - v‖ ≤ K` if `‖f i - v‖ ≤ K` on `s`.
* `Finset.norm_inv_smul_sum_le`: the case `v = 0`.

For weights which need not be equal see `Finset.norm_sum_smul_sub_smul_le`.
-/

@[expose] public section

namespace Finset

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {s : Finset ι}
  {c : ℕ} {f : ι → E} {K : ℝ}

/-- The mean of the terms is as close to a point `v` as the terms are. -/
theorem norm_inv_smul_sum_sub_le (hc : 0 < c) (hs : #s = c) {v : E}
    (h : ∀ i ∈ s, ‖f i - v‖ ≤ K) : ‖(c : 𝕜)⁻¹ • ∑ i ∈ s, f i - v‖ ≤ K := by
  have hc' : (c : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have e : (c : 𝕜)⁻¹ • ∑ i ∈ s, f i - v = (c : 𝕜)⁻¹ • ∑ i ∈ s, (f i - v) := by
    rw [sum_sub_distrib, sum_const, hs, smul_sub, ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ hc']
  rw [e, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le_of_le _ h).trans_eq (by rw [sum_const, hs, nsmul_eq_mul])

/-- The mean of the terms is at most a bound of the terms. -/
theorem norm_inv_smul_sum_le (hc : 0 < c) (hs : #s = c) (h : ∀ i ∈ s, ‖f i‖ ≤ K) :
    ‖(c : 𝕜)⁻¹ • ∑ i ∈ s, f i‖ ≤ K := by
  rw [← sub_zero ((c : 𝕜)⁻¹ • _)]
  exact norm_inv_smul_sum_sub_le hc hs fun i hi ↦ by rw [sub_zero]; exact h i hi

end Finset
