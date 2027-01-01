module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Group.Indicator
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSeriesTail

/-!
# Sums of products over the finite subsets and the exponential of a sum

For a summable family `f ≥ 0` of real numbers, the products `∏_{i ∈ s} f i` over the finite
subsets `s` of the index type are summable (Mathlib's `summable_finsetProd_of_summable_nonneg`),
with `∑_s ∏_{i ∈ s} f i = ∏_i (1 + f i)` (`tprod_one_add`).  This file adds the bound of the sum:
`∏_i (1 + f i) ≤ exp (∑_i f i)`.  It is the bound of a sum over the finite families of a set of
objects with multiplicative weights (a polymer expansion without constraints) by a product over
the objects.

## Main statements

* `Real.sum_nonempty_finsetProd_le` and `ENNReal.sum_nonempty_finsetProd_le_mul_exp` bound
  the sum of products over the nonempty subsets of a finite set.
* `Real.tprod_one_add_le_exp_tsum`: `∏' i, (1 + f i) ≤ exp (∑' i, f i)`.
* `Real.sum_finsetProd_le_exp` bounds the finite subfamilies on a set of permitted indices.
* `Real.tsum_finsetProd_le_exp_tsum`: `∑' s, ∏ i ∈ s, f i ≤ exp (∑' i, f i)`; and
  `Real.tsum_nonempty_finsetProd_le`: over the nonempty subsets the sum is at most
  `exp (∑' i, f i) - 1`.
* `ENNReal.tsum_finsetProd_le_ofReal_exp_tsum`: the same bound of the sum over the finite subsets
  for extended nonnegative weights of finite sum.
* `norm_tsum_le_tprod_one_add_of_norm_le_prod`: `‖∑' s, g s‖ ≤ ∏' i, (1 + f i)` for a family `g`
  of vectors indexed by the finite subsets with `‖g s‖ ≤ ∏_{i ∈ s} f i`.
* `norm_tsum_le_exp_tsum_of_norm_le_prod`, `norm_tsum_nonempty_le_of_norm_le_prod`: the bounds
  by `exp (∑' i, f i)` and, over the nonempty subsets, `exp (∑' i, f i) - 1` for such a family.
* `summable_and_norm_tsum_le_exp_tsum_mul_tsum`: `‖∑' S, g S‖ ≤ exp (∑' i, f i) · ∑' T, h T` if
  `‖g S‖ ≤ (∏_{i ∈ S \ s} f i) · h (S ∩ s)`: the parts of the subsets in a set `s` are summed with
  a weight `h` of their own.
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

/-- For a finite family of subsets of the permitted indices, bound the sum of products
by the exponential of a uniform bound on the permitted finite subsums. -/
theorem sum_finsetProd_le_exp {p : ι → Prop} {f : ι → ℝ} {A : ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ t : Finset ι, (∀ i ∈ t, p i) → ∑ i ∈ t, f i ≤ A)
    (s : Finset (Finset ι)) (hs : ∀ t ∈ s, ∀ i ∈ t, p i) :
    ∑ t ∈ s, ∏ i ∈ t, f i ≤ exp A := by
  classical
  let u := s.biUnion id
  have hu : ∀ i ∈ u, p i := by
    intro i hi
    obtain ⟨t, ht, hit⟩ := mem_biUnion.mp hi
    exact hs t ht i hit
  refine le_trans ?_ ((prod_one_add_le_exp_sum u hf).trans (exp_le_exp.mpr (h u hu)))
  rw [prod_one_add]
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ ht ↦ mem_powerset.mpr (subset_biUnion_of_mem id ht))
    fun _ _ _ ↦ prod_nonneg fun i _ ↦ hf i

/-- **`∑_s ∏_{i ∈ s} f i ≤ exp (∑_i f i)`**, the sum over the finite subsets, for a summable
`f ≥ 0`. -/
theorem tsum_finsetProd_le_exp_tsum (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    ∑' s : Finset ι, ∏ i ∈ s, f i ≤ exp (∑' i, f i) :=
  (tprod_one_add (summable_finsetProd_of_summable_nonneg hf0 hf)).symm.trans_le
    (tprod_one_add_le_exp_tsum hf0 hf)

/-- The sum of products over the nonempty subsets of `s` is at most
`exp (∑ i ∈ s, f i) - 1` for nonnegative weights. -/
theorem sum_nonempty_finsetProd_le [DecidableEq ι] (s : Finset ι) (hf : ∀ i, 0 ≤ f i) :
    ∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, f i ≤ exp (∑ i ∈ s, f i) - 1 := by
  rw [sum_erase_eq_sub (empty_mem_powerset _), prod_empty, ← prod_one_add]
  exact sub_le_sub_right (prod_one_add_le_exp_sum s hf) 1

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

open scoped ENNReal in
/-- For extended nonnegative weights with real majorants of sum at most `x`,
the sum of products over nonempty subsets is at most `x exp x`
([WL] `lem:group-weight`, the clusters). -/
theorem ENNReal.sum_nonempty_finsetProd_le_mul_exp [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ≥0∞) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, f i ≤ ENNReal.ofReal (w i)) {x : ℝ} (hx : ∑ i ∈ s, w i ≤ x) :
    ∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, f i ≤ ENNReal.ofReal (x * Real.exp x) := by
  calc
    _ ≤ ENNReal.ofReal (∑ t ∈ s.powerset.erase ∅, ∏ i ∈ t, w i) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hw i]
      refine sum_le_sum fun t _ ↦ ?_
      rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hw i]
      exact prod_le_prod fun i _ ↦ hf i
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ((Real.sum_nonempty_finsetProd_le s hw).trans ?_)
      exact (sub_le_sub_right (Real.exp_le_exp.2 hx) 1).trans (Real.exp_sub_one_le_mul_exp x)

open scoped ENNReal in
/-- **`∑_s ∏_{i ∈ s} w i ≤ exp (∑_i w i)`**, the sum over the finite subsets, for extended
nonnegative weights of finite sum. -/
theorem ENNReal.tsum_finsetProd_le_ofReal_exp_tsum (w : ι → ℝ≥0∞) (h : ∑' i, w i ≠ ∞) :
    ∑' s : Finset ι, ∏ i ∈ s, w i ≤ ENNReal.ofReal (Real.exp (∑' i, w i).toReal) := by
  have hw := ne_top_of_tsum_ne_top h
  have hw₀ (i) := ENNReal.toReal_nonneg (a := w i)
  have hs := ENNReal.summable_toReal h
  have e (s : Finset ι) : ∏ i ∈ s, w i = ENNReal.ofReal (∏ i ∈ s, (w i).toReal) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hw₀ i]
    exact prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (hw i)).symm
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ prod_nonneg fun i _ ↦ hw₀ i)
    (summable_finsetProd_of_summable_nonneg hw₀ hs), ENNReal.tsum_toReal_eq hw]
  exact ENNReal.ofReal_le_ofReal (Real.tsum_finsetProd_le_exp_tsum hw₀ hs)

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

/-- **`‖∑_S g S‖ ≤ exp (∑_i f i) · ∑_T h T`, splitting the subsets along a set `s`**: for a family
of vectors indexed by the finite subsets with `‖g S‖ ≤ (∏_{i ∈ S \ s} f i) · h (S ∩ s)`, for a
summable `f ≥ 0` and a summable `h ≥ 0` on the finite subsets, the norms of `g` are summable and
the sum is at most the product of `exp (∑_i f i)` and `∑_T h T`.  The parts of `S` outside `s` are
summed freely, those in `s` with the weight `h`; a subset is determined by its two parts. -/
theorem summable_and_norm_tsum_le_exp_tsum_mul_tsum (s : Set ι) [DecidablePred (· ∈ s)]
    {h : Finset ι → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (hh0 : ∀ T, 0 ≤ h T)
    (hh : Summable h)
    (hg : ∀ S, ‖g S‖ ≤ (∏ i ∈ S.filter (· ∉ s), f i) * h (S.filter (· ∈ s))) :
    Summable (fun S ↦ ‖g S‖) ∧ ‖∑' S, g S‖ ≤ Real.exp (∑' i, f i) * ∑' T, h T := by
  set φ : Finset ι → Finset ι × Finset ι := fun S ↦ (S.filter (· ∉ s), S.filter (· ∈ s))
  have hφ : Function.Injective φ := fun S S' e ↦ by
    classical
    have e₁ : S.filter (· ∉ s) = S'.filter (· ∉ s) := (Prod.ext_iff.1 e).1
    have e₂ : S.filter (· ∈ s) = S'.filter (· ∈ s) := (Prod.ext_iff.1 e).2
    rw [← filter_union_filter_not_eq (· ∈ s) S, ← filter_union_filter_not_eq (· ∈ s) S', e₂]
    exact congrArg _ e₁
  have hp0 : ∀ S : Finset ι, 0 ≤ ∏ i ∈ S, f i := fun S ↦ prod_nonneg fun i _ ↦ hf0 i
  have hp := summable_finsetProd_of_summable_nonneg hf0 hf
  set F : Finset ι × Finset ι → ℝ := fun p ↦ (∏ i ∈ p.1, f i) * h p.2
  have hF : Summable F := hp.mul_of_nonneg hh (fun S ↦ hp0 S) hh0
  have hF0 : ∀ p, 0 ≤ F p := fun p ↦ mul_nonneg (hp0 _) (hh0 _)
  have hn : Summable fun S ↦ ‖g S‖ :=
    (hF.comp_injective hφ).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc ∑' S, ‖g S‖ ≤ ∑' p, F p := hn.tsum_le_tsum_of_inj φ hφ (fun p _ ↦ hF0 p) hg hF
    _ = (∑' S : Finset ι, ∏ i ∈ S, f i) * ∑' T, h T :=
        (tsum_mul_tsum_of_summable_norm (f := fun S : Finset ι ↦ ∏ i ∈ S, f i)
          (hp.congr fun S ↦ (Real.norm_of_nonneg (hp0 S)).symm)
          (hh.congr fun T ↦ (Real.norm_of_nonneg (hh0 T)).symm)).symm
    _ ≤ Real.exp (∑' i, f i) * ∑' T, h T :=
        mul_le_mul_of_nonneg_right (Real.tsum_finsetProd_le_exp_tsum hf0 hf) (tsum_nonneg hh0)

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
