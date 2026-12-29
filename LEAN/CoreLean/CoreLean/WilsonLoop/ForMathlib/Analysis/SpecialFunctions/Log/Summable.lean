module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Group.Indicator

/-!
# Sums of products over the finite subsets and the exponential of a sum

For a summable family `f ≥ 0` of real numbers, the products `∏_{i ∈ s} f i` over the finite
subsets `s` of the index type are summable (Mathlib's `summable_finsetProd_of_summable_nonneg`),
with `∑_s ∏_{i ∈ s} f i = ∏_i (1 + f i)` (`tprod_one_add`).  This file adds the bound of the sum:
`∏_i (1 + f i) ≤ exp (∑_i f i)`.  It is the bound of a sum over the finite families of a set of
objects with multiplicative weights (a polymer expansion without constraints) by a product over
the objects.

## Main statements

* `Real.tprod_one_add_le_exp_tsum`: `∏' i, (1 + f i) ≤ exp (∑' i, f i)`.
* `Real.tsum_finsetProd_le_exp_tsum`: `∑' s, ∏ i ∈ s, f i ≤ exp (∑' i, f i)`; and
  `Real.tsum_nonempty_finsetProd_le`: over the nonempty subsets the sum is at most
  `exp (∑' i, f i) - 1`.
* `norm_tsum_le_tprod_one_add_of_norm_le_prod`: `‖∑' s, g s‖ ≤ ∏' i, (1 + f i)` for a family `g`
  of vectors indexed by the finite subsets with `‖g s‖ ≤ ∏_{i ∈ s} f i`.
* `norm_tsum_le_exp_tsum_of_norm_le_prod`, `norm_tsum_nonempty_le_of_norm_le_prod`: the bounds
  by `exp (∑' i, f i)` and, over the nonempty subsets, `exp (∑' i, f i) - 1` for such a family.
* `Complex.summable_norm_exp_sub_one`: `∑_i ‖exp a_i - 1‖` converges if `∑_i ‖a_i‖` does.
* `Complex.hasSum_prod_exp_sub_one`: for an absolutely summable complex family,
  `∑_s ∏_{i ∈ s} (exp a_i - 1) = exp (∑_i a_i)`, the sum over the finite subsets converging
  unconditionally; [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) expands
  the soft interactions of the marked polymers this way (`eq:link-expansion`,
  `eq:vacuum-occurrences`).

Mathlib candidates, for `Mathlib/Analysis/SpecialFunctions/Log/Summable.lean`.
-/

@[expose] public section

open Finset

variable {ι : Type*}

namespace Real

variable {f : ι → ℝ}

/-- **`∏_i (1 + f i) ≤ exp (∑_i f i)`** for a summable `f ≥ 0`: the infinite form of
`Real.prod_one_add_le_exp_sum`. -/
theorem tprod_one_add_le_exp_tsum (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    ∏' i, (1 + f i) ≤ exp (∑' i, f i) :=
  hasProd_le_of_prod_le (Real.multipliable_one_add_of_summable hf).hasProd fun s ↦
    (prod_one_add_le_exp_sum s hf0).trans (exp_le_exp.2 (hf.sum_le_tsum s fun i _ ↦ hf0 i))

/-- **`∑_s ∏_{i ∈ s} f i ≤ exp (∑_i f i)`**, the sum over the finite subsets, for a summable
`f ≥ 0`. -/
theorem tsum_finsetProd_le_exp_tsum (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    ∑' s : Finset ι, ∏ i ∈ s, f i ≤ exp (∑' i, f i) :=
  (tprod_one_add (summable_finsetProd_of_summable_nonneg hf0 hf)).symm.trans_le
    (tprod_one_add_le_exp_tsum hf0 hf)

/-- **`∑_{s ≠ ∅} ∏_{i ∈ s} f i ≤ exp (∑_i f i) - 1`**, the sum over the nonempty finite subsets,
for a summable `f ≥ 0`: the empty subset carries the term `1`. -/
theorem tsum_nonempty_finsetProd_le (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    ∑' s : Finset ι, {s | s.Nonempty}.indicator (fun s ↦ ∏ i ∈ s, f i) s ≤
      exp (∑' i, f i) - 1 := by
  classical
  have h := (summable_finsetProd_of_summable_nonneg hf0 hf).tsum_eq_add_tsum_ite ∅
  have e : (fun s : Finset ι ↦ if s = ∅ then 0 else ∏ i ∈ s, f i) =
      fun s ↦ {s : Finset ι | s.Nonempty}.indicator (fun s ↦ ∏ i ∈ s, f i) s := by
    funext s
    by_cases hs : s = ∅ <;> simp [Set.indicator, nonempty_iff_ne_empty, hs]
  rw [prod_empty, e] at h
  linarith [tsum_finsetProd_le_exp_tsum hf0 hf]

end Real

section Normed

variable {E : Type*} [SeminormedAddCommGroup E] {f : ι → ℝ} {g : Finset ι → E}

/-- **`‖∑_s g s‖ ≤ ∏_i (1 + f i)`** for a family of vectors indexed by the finite subsets with
`‖g s‖ ≤ ∏_{i ∈ s} f i`, for a summable `f ≥ 0`: the sum over the finite subsets of the products
is the product of the `1 + f i` (`tprod_one_add`). -/
theorem norm_tsum_le_tprod_one_add_of_norm_le_prod (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f)
    (hg : ∀ s, ‖g s‖ ≤ ∏ i ∈ s, f i) : ‖∑' s, g s‖ ≤ ∏' i, (1 + f i) :=
  (tsum_of_norm_bounded (summable_finsetProd_of_summable_nonneg hf0 hf).hasSum hg).trans_eq
    (tprod_one_add (summable_finsetProd_of_summable_nonneg hf0 hf)).symm

/-- **`‖∑_s g s‖ ≤ exp (∑_i f i)`** for a family of vectors indexed by the finite subsets with
`‖g s‖ ≤ ∏_{i ∈ s} f i`, for a summable `f ≥ 0`. -/
theorem norm_tsum_le_exp_tsum_of_norm_le_prod (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f)
    (hg : ∀ s, ‖g s‖ ≤ ∏ i ∈ s, f i) : ‖∑' s, g s‖ ≤ Real.exp (∑' i, f i) :=
  (norm_tsum_le_tprod_one_add_of_norm_le_prod hf0 hf hg).trans
    (Real.tprod_one_add_le_exp_tsum hf0 hf)

/-- **`‖∑_{s ≠ ∅} g s‖ ≤ exp (∑_i f i) - 1`** for a family of vectors indexed by the finite
subsets with `‖g s‖ ≤ ∏_{i ∈ s} f i`, for a summable `f ≥ 0`. -/
theorem norm_tsum_nonempty_le_of_norm_le_prod (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f)
    (hg : ∀ s, ‖g s‖ ≤ ∏ i ∈ s, f i) :
    ‖∑' s, {s : Finset ι | s.Nonempty}.indicator g s‖ ≤ Real.exp (∑' i, f i) - 1 := by
  refine (tsum_of_norm_bounded
    ((summable_finsetProd_of_summable_nonneg hf0 hf).indicator {s | s.Nonempty}).hasSum
    fun s ↦ ?_).trans (Real.tsum_nonempty_finsetProd_le hf0 hf)
  rw [norm_indicator_eq_indicator_norm]
  exact Set.indicator_le_indicator (hg s)

end Normed

namespace Complex

variable {f : ι → ℂ}

/-- **`∑_i ‖exp a_i - 1‖` converges if `∑_i ‖a_i‖` does**: `‖exp a - 1‖ ≤ 2 ‖a‖` for `‖a‖ ≤ 1`,
which holds for all but finitely many `i`. -/
theorem summable_norm_exp_sub_one (hf : Summable fun i ↦ ‖f i‖) :
    Summable fun i ↦ ‖cexp (f i) - 1‖ := by
  refine Summable.of_norm_bounded_eventually (hf.mul_left 2) ?_
  filter_upwards [hf.tendsto_cofinite_zero.eventually (ge_mem_nhds one_pos)] with i hi
  rw [norm_norm]
  exact norm_exp_sub_one_le hi

/-- **The exponential of an absolutely convergent series as a sum over the finite subsets**:
`∑_s ∏_{i ∈ s} (exp a_i - 1) = exp (∑_i a_i)`, the sum converging unconditionally
(`exp (∑_i a_i) = ∏_i (1 + (exp a_i - 1))`, expanded by `hasProd_one_add_of_hasSum_prod`). -/
theorem hasSum_prod_exp_sub_one (hf : Summable fun i ↦ ‖f i‖) :
    HasSum (fun s : Finset ι ↦ ∏ i ∈ s, (cexp (f i) - 1)) (cexp (∑' i, f i)) := by
  have hs := summable_finsetProd_of_summable_norm (summable_norm_exp_sub_one hf)
  have h₁ := hasProd_one_add_of_hasSum_prod hs.hasSum
  have h₂ : HasProd (fun i ↦ 1 + (cexp (f i) - 1)) (cexp (∑' i, f i)) := by
    simpa [Function.comp_def] using hf.of_norm.hasSum.cexp
  rw [← h₁.unique h₂]
  exact hs.hasSum

end Complex
