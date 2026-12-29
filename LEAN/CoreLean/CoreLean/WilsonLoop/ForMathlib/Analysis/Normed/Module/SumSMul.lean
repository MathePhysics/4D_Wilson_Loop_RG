module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Weighted sums in a normed space

## Main statements

* `Finset.norm_sum_smul_sub_smul_le`: a sum with nonnegative weights `p` is as close to `(∑ p) • a`
  as its terms are to `a`.
-/

@[expose] public section

/-- A sum `∑ p_i • f_i` with nonnegative weights is within `(∑ p_i) δ` of `(∑ p_i) • a`, if every
`f_i` is within `δ` of `a`. -/
theorem Finset.norm_sum_smul_sub_smul_le {ι E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) {f : ι → E} {a : E} {δ : ℝ}
    (hf : ∀ i ∈ s, ‖f i - a‖ ≤ δ) :
    ‖∑ i ∈ s, p i • f i - (∑ i ∈ s, p i) • a‖ ≤ (∑ i ∈ s, p i) * δ := by
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hp i hi)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hp i hi)
