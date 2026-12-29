module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
public import CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff
public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Soft test functions

The domains of a term of the density are produced by decompositions of unity: the lattice is
divided into cubes `□`, a function `f_□ ∈ [0, ∞]` of the fields near `□` is compared with a
threshold `t`, and the integrand is multiplied by

`1 = ∑_P ∏_{□ ⊄ P} χ({f_□ < t}) ∏_{□ ⊂ P} χ({f_□ ≥ t})`

([WL] `eq:sharp-decomposition`).  For the comparison of two runs of the construction [WL]
replaces the characteristic functions by the continuous function
`χ̄(x) = min (1, max (0, (1 + κ_s - x) / κ_s))` of `x = f_□ / t`
([WL] `def:soft-test-function`, `eq:soft-function`).  This file defines `χ̄` and the terms of
the two decompositions, and proves [WL] `lem:soft-decomposition`.

## Main definitions

* `CoreLean.WilsonLoop.softChiReal`: the function `χ̄` on `ℝ`.
* `CoreLean.WilsonLoop.softChi`: the function `χ̄` on `[0, ∞]`, with `χ̄(∞) = 0`.
* `CoreLean.WilsonLoop.softTerm`, `CoreLean.WilsonLoop.sharpTerm`: the term `P` of the soft and
  of the sharp decomposition, for a family of cubes indexed by a `Finset`.  For `P ⊆ s` they are
  the terms `Finset.powersetWeight` of the partitions of unity of the weights `χ̄(f_□ / t)` and
  `1_{f_□ < t}` (`softTerm_eq_powersetWeight`, `sharpTerm_eq_powersetWeight`).
* `CoreLean.WilsonLoop.softProduct`: the product `χ(D; f, t) = ∏_{□ ⊂ D} χ̄(f_□ / t)` of the
  soft test functions (Core, `def:soft-test`), the term `P = ∅` of the soft decomposition.
* `CoreLean.WilsonLoop.sharpProduct`, `CoreLean.WilsonLoop.sharpFailProduct`: the two factors
  `∏ 1_{f_□ < t}` and `∏ 1_{f_□ ≥ t}` of the sharp term (`sharpTerm_eq_sharpProduct_mul`).

## Main results

* `CoreLean.WilsonLoop.softChi_eq_one_iff`, `CoreLean.WilsonLoop.softChi_eq_zero_iff`:
  `χ̄(x) = 1` exactly for `x ≤ 1`, and `χ̄(x) = 0` exactly for `x ≥ 1 + κ_s`.
* `CoreLean.WilsonLoop.softChi_antitone`, `CoreLean.WilsonLoop.continuous_softChi`,
  `CoreLean.WilsonLoop.lipschitzWith_softChi_coe`: `χ̄` is nonincreasing and continuous, and it
  is Lipschitz continuous with the constant `1 / κ_s` on the finite arguments.
* `CoreLean.WilsonLoop.measurable_softChi`: `χ̄` is Borel measurable for every `κ`, with no
  positivity hypothesis.
* `CoreLean.WilsonLoop.softChi_sup_div_eq_of_forall`: `χ̄(sup f / t) = χ̄(sup g / t)` when at
  each index `f` and `g` agree or are both at most `t`.
* `CoreLean.WilsonLoop.sum_powerset_sharpTerm`: the sharp decomposition of unity
  [WL] `eq:sharp-decomposition`.
* `CoreLean.WilsonLoop.sum_powerset_softTerm`, `CoreLean.WilsonLoop.softTerm_mem_Icc`:
  [WL] `lem:soft-decomposition`(i), the identity `eq:soft-decomposition` and the values of its
  terms.
* `CoreLean.WilsonLoop.softProduct_ne_zero_iff`: a product of passed tests is nonzero exactly
  when each value lies strictly below `(1 + κ_s) t`.
* `CoreLean.WilsonLoop.softTerm_ne_zero_iff`, `CoreLean.WilsonLoop.softTerm_le_sharp`:
  [WL] `lem:soft-decomposition`(ii).
* `CoreLean.WilsonLoop.abs_softChi_sub_le`, `CoreLean.WilsonLoop.ofReal_abs_softTerm_sub_le`:
  [WL] `lem:soft-decomposition`(iii), the bound `eq:soft-difference`.

## Implementation notes

* The values `f_□ ∈ [0, ∞]` are elements of `ℝ≥0∞`, for three reasons.  The functions `f_□` of
  [WL] are suprema of nonnegative numbers, with the value `∞` where a field is not regular.
  The quotient `f_□ / t` and the products `(1 + κ_s) t` are those of `ℝ≥0∞`.  And the truncated
  subtraction of `ℝ≥0∞` gives the convention of [WL] for `|f_□ - f'_□|` with no case
  distinction: `(a - b) + (b - a)` is `0` if both numbers are infinite, since `∞ - ∞ = 0`, and
  `∞` if exactly one is.  The values of `χ̄` and the terms of the decompositions are real
  numbers, since they multiply integrands.
* The threshold `t` is an element of `ℝ≥0∞` as well, with the hypotheses `t ≠ 0` and `t ≠ ∞`
  where [WL] uses `0 < t < ∞`.  The identity `eq:soft-decomposition` holds for every `t`.
* The unions `P` of cubes are the subsets `P` of a finite set `s` of indices.
* The general half of [WL] `lem:soft-decomposition` holds for any weights in `[0, 1]`, and is
  `CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight` (the partition of unity
  of a powerset) and `CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition` (the
  decomposition of a measure).  The differences `|f_□ - f'_□|` in `[0, ∞]` are `absDiff`
  (`CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff`).
* The terms `softTerm κ t f s P` and `sharpTerm t f s P` are defined for every `P`, as in [WL],
  by products over `s \ P` and over `P`; for `P ⊄ s` the soft term is the term `P` of the
  partition of unity of `s ∪ P` (`softTerm_eq_powersetWeight_union`).
* [WL] states (ii) as an implication.  The converse holds as well, and
  `softTerm_ne_zero_iff` is the equivalence.
-/

@[expose] public section

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The soft test function on the real line -/

section Real

variable {κ x y : ℝ}

/-- The soft test function `χ̄(y) = min (1, max (0, (1 + κ_s - y) / κ_s))` of a real argument
([WL] `eq:soft-function`). -/
def softChiReal (κ y : ℝ) : ℝ := min 1 (max 0 ((1 + κ - y) / κ))

theorem softChiReal_nonneg (κ y : ℝ) : 0 ≤ softChiReal κ y :=
  le_min zero_le_one (le_max_left _ _)

theorem softChiReal_le_one (κ y : ℝ) : softChiReal κ y ≤ 1 := min_le_left _ _

/-- `χ̄(y) = 1` for `y ≤ 1`. -/
theorem softChiReal_eq_one (hκ : 0 < κ) (hy : y ≤ 1) : softChiReal κ y = 1 := by
  have h : 1 ≤ (1 + κ - y) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  rw [softChiReal, max_eq_right (zero_le_one.trans h), min_eq_left h]

/-- `χ̄(y) = 0` for `y ≥ 1 + κ_s`. -/
theorem softChiReal_eq_zero (hκ : 0 < κ) (hy : 1 + κ ≤ y) : softChiReal κ y = 0 := by
  have h : (1 + κ - y) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
  rw [softChiReal, max_eq_left h, min_eq_right zero_le_one]

/-- `χ̄` is affine between `1` and `1 + κ_s`. -/
theorem softChiReal_of_mem_Icc (hκ : 0 < κ) (hy : y ∈ Set.Icc 1 (1 + κ)) :
    softChiReal κ y = (1 + κ - y) / κ := by
  have h0 : 0 ≤ (1 + κ - y) / κ := div_nonneg (by linarith [hy.2]) hκ.le
  have h1 : (1 + κ - y) / κ ≤ 1 := by
    rw [div_le_one hκ]
    linarith [hy.1]
  rw [softChiReal, max_eq_right h0, min_eq_right h1]

theorem softChiReal_pos (hκ : 0 < κ) (hy : y < 1 + κ) : 0 < softChiReal κ y :=
  lt_min zero_lt_one (lt_max_of_lt_right (div_pos (by linarith) hκ))

theorem softChiReal_lt_one (hκ : 0 < κ) (hy : 1 < y) : softChiReal κ y < 1 := by
  refine min_lt_of_right_lt (max_lt zero_lt_one ?_)
  rw [div_lt_one hκ]
  linarith

theorem softChiReal_eq_zero_iff (hκ : 0 < κ) : softChiReal κ y = 0 ↔ 1 + κ ≤ y :=
  ⟨fun h ↦ not_lt.1 fun hy ↦ (softChiReal_pos hκ hy).ne' h, softChiReal_eq_zero hκ⟩

theorem softChiReal_eq_one_iff (hκ : 0 < κ) : softChiReal κ y = 1 ↔ y ≤ 1 :=
  ⟨fun h ↦ not_lt.1 fun hy ↦ (softChiReal_lt_one hκ hy).ne h, softChiReal_eq_one hκ⟩

/-- `χ̄` is nonincreasing. -/
theorem softChiReal_antitone (hκ : 0 ≤ κ) : Antitone (softChiReal κ) := fun x y hxy ↦
  min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hκ))

/-- **[WL] `lem:soft-decomposition`(iii)**, the first assertion:
`|χ̄(x) - χ̄(y)| ≤ |x - y| / κ_s`. -/
theorem abs_softChiReal_sub_le (hκ : 0 < κ) (x y : ℝ) :
    |softChiReal κ x - softChiReal κ y| ≤ |x - y| / κ := by
  have h : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := fun a b ↦
    (abs_min_sub_min_le_max 1 (max 0 a) 1 (max 0 b)).trans <| by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      exact abs_max_sub_max_le_abs _ _ _ |>.trans_eq' (by rw [max_comm, max_comm 0 b])
  refine (h _ _).trans_eq ?_
  rw [← sub_div, abs_div, abs_of_pos hκ, show 1 + κ - x - (1 + κ - y) = -(x - y) by ring,
    abs_neg]

/-- `χ̄` is Lipschitz continuous with the constant `1 / κ_s`. -/
theorem lipschitzWith_softChiReal (hκ : 0 < κ) :
    LipschitzWith (Real.toNNReal κ⁻¹) (softChiReal κ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.2 hκ).le, inv_mul_eq_div]
    exact abs_softChiReal_sub_le hκ x y

theorem continuous_softChiReal (κ : ℝ) : Continuous (softChiReal κ) := by
  unfold softChiReal
  fun_prop

end Real

/-! ### The soft test function on `[0, ∞]` -/

section ENNReal

variable {κ : ℝ} {x y : ℝ≥0∞}

/-- The soft test function `χ̄(x) = min (1, max (0, (1 + κ_s - x) / κ_s))` of `x ∈ [0, ∞]`,
with `χ̄(∞) = 0` ([WL] `def:soft-test-function`, `eq:soft-function`). -/
def softChi (κ : ℝ) (x : ℝ≥0∞) : ℝ := if x = ∞ then 0 else softChiReal κ x.toReal

@[simp]
theorem softChi_top (κ : ℝ) : softChi κ ∞ = 0 := by simp [softChi]

theorem softChi_of_ne_top (κ : ℝ) (hx : x ≠ ∞) : softChi κ x = softChiReal κ x.toReal := by
  simp [softChi, hx]

@[simp]
theorem softChi_coe (κ : ℝ) (x : ℝ≥0) : softChi κ x = softChiReal κ x :=
  softChi_of_ne_top κ ENNReal.coe_ne_top

theorem softChi_ofReal (κ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    softChi κ (ENNReal.ofReal y) = softChiReal κ y := by
  rw [softChi_of_ne_top κ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hy]

theorem softChi_nonneg (κ : ℝ) (x : ℝ≥0∞) : 0 ≤ softChi κ x := by
  unfold softChi
  split_ifs
  exacts [le_rfl, softChiReal_nonneg _ _]

theorem softChi_le_one (κ : ℝ) (x : ℝ≥0∞) : softChi κ x ≤ 1 := by
  unfold softChi
  split_ifs
  exacts [zero_le_one, softChiReal_le_one _ _]

/-- The values of `χ̄` lie in `[0, 1]`. -/
theorem softChi_mem_Icc (κ : ℝ) (x : ℝ≥0∞) : softChi κ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨softChi_nonneg κ x, softChi_le_one κ x⟩

theorem one_sub_softChi_nonneg (κ : ℝ) (x : ℝ≥0∞) : 0 ≤ 1 - softChi κ x :=
  sub_nonneg.2 (softChi_le_one κ x)

theorem one_sub_softChi_le_one (κ : ℝ) (x : ℝ≥0∞) : 1 - softChi κ x ≤ 1 :=
  sub_le_self _ (softChi_nonneg κ x)

@[simp]
theorem abs_softChi (κ : ℝ) (x : ℝ≥0∞) : |softChi κ x| = softChi κ x :=
  abs_of_nonneg (softChi_nonneg κ x)

private theorem one_add_ofReal_le_iff (hκ : 0 ≤ κ) (hx : x ≠ ∞) :
    1 + ENNReal.ofReal κ ≤ x ↔ 1 + κ ≤ x.toReal := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hκ,
    ENNReal.ofReal_le_iff_le_toReal hx]

private theorem le_one_iff_toReal_le (hx : x ≠ ∞) : x ≤ 1 ↔ x.toReal ≤ 1 := by
  rw [← ENNReal.toReal_le_toReal hx ENNReal.one_ne_top, ENNReal.toReal_one]

/-- `χ̄(x) = 0` exactly for `x ≥ 1 + κ_s` ([WL] `def:soft-test-function`). -/
theorem softChi_eq_zero_iff (hκ : 0 < κ) : softChi κ x = 0 ↔ 1 + ENNReal.ofReal κ ≤ x := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  · rw [softChi_of_ne_top κ hx, softChiReal_eq_zero_iff hκ, one_add_ofReal_le_iff hκ.le hx]

/-- `χ̄(x) = 1` exactly for `x ≤ 1` ([WL] `def:soft-test-function`). -/
theorem softChi_eq_one_iff (hκ : 0 < κ) : softChi κ x = 1 ↔ x ≤ 1 := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  · rw [softChi_of_ne_top κ hx, softChiReal_eq_one_iff hκ, le_one_iff_toReal_le hx]

/-- `χ̄(x) = 1` for `x ≤ 1`. -/
theorem softChi_eq_one (hκ : 0 < κ) (hx : x ≤ 1) : softChi κ x = 1 :=
  (softChi_eq_one_iff hκ).2 hx

/-- `χ̄(x) = 0` for `x ≥ 1 + κ_s`. -/
theorem softChi_eq_zero (hκ : 0 < κ) (hx : 1 + ENNReal.ofReal κ ≤ x) : softChi κ x = 0 :=
  (softChi_eq_zero_iff hκ).2 hx

@[simp]
theorem softChi_zero (hκ : 0 < κ) : softChi κ 0 = 1 := softChi_eq_one hκ zero_le_one

theorem softChi_pos_iff (hκ : 0 < κ) : 0 < softChi κ x ↔ x < 1 + ENNReal.ofReal κ := by
  rw [(softChi_nonneg κ x).lt_iff_ne', Ne, softChi_eq_zero_iff hκ, not_le]

theorem softChi_lt_one_iff (hκ : 0 < κ) : softChi κ x < 1 ↔ 1 < x := by
  rw [(softChi_le_one κ x).lt_iff_ne, Ne, softChi_eq_one_iff hκ, not_le]

/-- `χ̄` is affine between `1` and `1 + κ_s` ([WL] `def:soft-test-function`). -/
theorem softChi_of_mem_Icc (hκ : 0 < κ) (hx : x ∈ Set.Icc 1 (1 + ENNReal.ofReal κ)) :
    softChi κ x = (1 + κ - x.toReal) / κ := by
  have hx' : x ≠ ∞ := ne_top_of_le_ne_top (by simp) hx.2
  rw [softChi_of_ne_top κ hx']
  refine softChiReal_of_mem_Icc hκ ⟨?_, ?_⟩
  · have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hx').2 hx.1
    rwa [ENNReal.toReal_one] at this
  · have := (ENNReal.toReal_le_toReal hx' (by simp)).2 hx.2
    rwa [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hκ.le] at this

/-- `χ̄` is nonincreasing on `[0, ∞]`. -/
theorem softChi_antitone (hκ : 0 ≤ κ) : Antitone (softChi κ) := fun x y hxy ↦ by
  rcases eq_or_ne y ∞ with rfl | hy
  · simpa using softChi_nonneg κ x
  · have hx : x ≠ ∞ := ne_top_of_le_ne_top hy hxy
    rw [softChi_of_ne_top κ hx, softChi_of_ne_top κ hy]
    exact softChiReal_antitone hκ ((ENNReal.toReal_le_toReal hx hy).2 hxy)

/-- **[WL] `lem:soft-decomposition`(iii)**, the first assertion:
`|χ̄(x) - χ̄(y)| ≤ |x - y| / κ_s` for `x, y ∈ [0, ∞)`. -/
theorem abs_softChi_sub_le (hκ : 0 < κ) (hx : x ≠ ∞) (hy : y ≠ ∞) :
    |softChi κ x - softChi κ y| ≤ |x.toReal - y.toReal| / κ := by
  rw [softChi_of_ne_top κ hx, softChi_of_ne_top κ hy]
  exact abs_softChiReal_sub_le hκ _ _

/-- `χ̄` is Lipschitz continuous with the constant `1 / κ_s` on the finite arguments. -/
theorem lipschitzWith_softChi_coe (hκ : 0 < κ) :
    LipschitzWith (Real.toNNReal κ⁻¹) fun x : ℝ≥0 ↦ softChi κ x :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [softChi_coe, softChi_coe, NNReal.dist_eq, ← Real.dist_eq]
    exact (lipschitzWith_softChiReal hκ).dist_le_mul _ _

/-- `χ̄` is continuous on `[0, ∞]`: it vanishes in a neighbourhood of `∞`. -/
theorem continuous_softChi (hκ : 0 < κ) : Continuous (softChi κ) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x ∞ with rfl | hx
  · have h : softChi κ =ᶠ[nhds ∞] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show 1 + ENNReal.ofReal κ < ∞ by simp)] with y hy
      exact softChi_eq_zero hκ (le_of_lt hy)
    exact (continuousAt_const.congr h.symm)
  · have h : softChi κ =ᶠ[nhds x] fun y ↦ softChiReal κ y.toReal := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact softChi_of_ne_top κ hy
    exact ((continuous_softChiReal κ).continuousAt.comp (ENNReal.continuousAt_toReal hx)).congr
      h.symm

/-- `χ̄` is Borel measurable on `[0, ∞]` for every `κ` ([WL] `def:soft-test-function`, which
takes `κ_s > 0`; for `κ ≤ 0` the formula of `softChiReal` still defines a function, and the
statement holds for it too): it is `0` at `∞` and the continuous function `softChiReal κ` of
`x.toReal` elsewhere.  Unlike `continuous_softChi`, this needs no hypothesis on `κ`. -/
@[fun_prop]
theorem measurable_softChi (κ : ℝ) : Measurable (softChi κ) :=
  Measurable.ite (measurableSet_singleton ∞) measurable_const
    ((continuous_softChiReal κ).measurable.comp ENNReal.measurable_toReal)

/-- **`χ̄(x/t)` depends only on `max x t`**: two values which agree above the threshold have the
same soft test value, `χ̄` being one on `[0, 1]` (Core, the proof of
`prop:boundary-change`(iii)). -/
theorem softChi_div_eq_of_max_eq (hκ : 0 < κ) {t : ℝ≥0∞} (h : max x t = max y t) :
    softChi κ (x / t) = softChi κ (y / t) := by
  have hle : ∀ {z : ℝ≥0∞}, z ≤ t → softChi κ (z / t) = 1 := fun hz ↦
    softChi_eq_one hκ (ENNReal.div_le_of_le_mul (by rwa [one_mul]))
  rcases le_total x t with hx | hx
  · rw [max_eq_right hx, eq_comm, max_eq_right_iff] at h
    rw [hle hx, hle h]
  · rcases le_total y t with hy | hy
    · rw [max_eq_right hy, max_eq_right_iff] at h
      rw [hle h, hle hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

/-- **The soft test values of two suprema which agree above the threshold**: if at every index
the two quantities are equal or both at most `t`, then `χ̄(sup f / t) = χ̄(sup g / t)` (Core, the
proof of `prop:boundary-change`(iii): "if the largest of the equal ones exceeds `2ϑ_n`, both
suprema equal it; otherwise both are at most `2ϑ_n`, where `χ̄` equals one"). -/
theorem softChi_sup_div_eq_of_forall {ι : Type*} (hκ : 0 < κ) {s : Finset ι}
    {f g : ι → ℝ≥0∞} {t : ℝ≥0∞} (h : ∀ i ∈ s, f i = g i ∨ f i ≤ t ∧ g i ≤ t) :
    softChi κ (s.sup f / t) = softChi κ (s.sup g / t) :=
  softChi_div_eq_of_max_eq hκ (Finset.sup_sup_eq_sup_sup_of_forall_eq_or_le h)

end ENNReal

/-! ### The soft test function and the absolute difference in `[0, ∞]` -/

section AbsDiff

/-- **[WL] `lem:soft-decomposition`(iii)**, the first assertion, on `[0, ∞]`:
`|χ̄(x) - χ̄(y)| ≤ |x - y| / κ_s`, with the convention of `absDiff` on the right. -/
theorem ofReal_abs_softChi_sub_le {κ : ℝ} (hκ : 0 < κ) (x y : ℝ≥0∞) :
    ENNReal.ofReal |softChi κ x - softChi κ y| ≤ absDiff x y / ENNReal.ofReal κ := by
  have hκ' : ENNReal.ofReal κ ≠ ∞ := ENNReal.ofReal_ne_top
  rcases eq_or_ne x ∞ with rfl | hx <;> rcases eq_or_ne y ∞ with rfl | hy
  · simp
  · rw [ENNReal.absDiff_top_left hy, ENNReal.top_div_of_ne_top hκ']
    exact le_top
  · rw [ENNReal.absDiff_top_right hx, ENNReal.top_div_of_ne_top hκ']
    exact le_top
  · rw [ENNReal.absDiff_of_ne_top hx hy, ← ENNReal.ofReal_div_of_pos hκ]
    exact ENNReal.ofReal_le_ofReal (abs_softChi_sub_le hκ hx hy)

end AbsDiff

/-! ### The decompositions of unity -/

section Decomposition

variable {ι : Type*} [DecidableEq ι] {κ : ℝ} {t : ℝ≥0∞} {f f' : ι → ℝ≥0∞} {s P : Finset ι}

/-- The term `P` of the sharp decomposition [WL] `eq:sharp-decomposition` for the cubes of `s`:
the product of the characteristic functions of `{f_□ < t}` over the cubes outside `P`, whose
test functions have passed, and of `{f_□ ≥ t}` over the cubes of `P`, whose test functions have
failed. -/
def sharpTerm (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) : ℝ :=
  (∏ i ∈ s \ P, if f i < t then 1 else 0) * ∏ i ∈ P, if t ≤ f i then 1 else 0

/-- The term `P` of the soft decomposition [WL] `eq:soft-decomposition` for the cubes of `s`:
the product of `χ̄(f_□ / t)` over the cubes outside `P` and of `1 - χ̄(f_□ / t)` over the cubes
of `P`. -/
def softTerm (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) : ℝ :=
  (∏ i ∈ s \ P, softChi κ (f i / t)) * ∏ i ∈ P, (1 - softChi κ (f i / t))

omit [DecidableEq ι] in
/-- **The product of the soft test functions** `χ(D; f, t) = ∏_{□ ⊂ D} χ̄(f_□ / t)` of the cubes
of `s` (Core, `def:soft-test`, `eq:soft-term`).  With the plaquette tests of the cubes of `𝗌_j`
in `X` and `t = ε_j` it is the test function `χ_j(X)` of the step `j`
([WL] `eq:test-function`; `CoreLean.WilsonLoop.cubeTestProduct`). -/
def softProduct (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, softChi κ (f i / t)

omit [DecidableEq ι] in
/-- **The product of the sharp test functions** `∏_{□ ∈ s} 1_{f_□ < t}` of the cubes of `s`: the
first factor of the sharp term ([WL] `eq:sharp-decomposition`; Core `def:step-weights`(ii), the
function `χ^{(n)}`). -/
def sharpProduct (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, if f i < t then 1 else 0

omit [DecidableEq ι] in
/-- **The product of the complementary sharp test functions** `∏_{□ ∈ s} 1_{f_□ ≥ t}` of the cubes
of `s`: the second factor of the sharp term (Core `def:step-weights`(ii), the function
`χ^{(n)c}`). -/
def sharpFailProduct (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) : ℝ :=
  ∏ i ∈ s, if t ≤ f i then 1 else 0

/-- The sharp term is the product of the sharp test functions of the cubes outside `P` and of
the complementary ones of the cubes of `P`. -/
theorem sharpTerm_eq_sharpProduct_mul (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) :
    sharpTerm t f s P = sharpProduct t f (s \ P) * sharpFailProduct t f P :=
  rfl

omit [DecidableEq ι] in
theorem sharpProduct_mem_Icc (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) :
    sharpProduct t f s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
    Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num) fun _ _ ↦ by split_ifs <;> norm_num⟩

omit [DecidableEq ι] in
theorem sharpFailProduct_mem_Icc (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) :
    sharpFailProduct t f s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num,
    Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num) fun _ _ ↦ by split_ifs <;> norm_num⟩

/-- The term `P = ∅` of the soft decomposition is the product of the soft test functions. -/
@[simp]
theorem softTerm_empty (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) :
    softTerm κ t f s ∅ = softProduct κ t f s := by
  simp [softTerm, softProduct]

/-- A term of the soft decomposition is the product of the soft test functions of the cubes
outside `P` times the product of the complementary factors of the cubes of `P`. -/
theorem softTerm_eq_softProduct_mul (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) :
    softTerm κ t f s P = softProduct κ t f (s \ P) * ∏ i ∈ P, (1 - softChi κ (f i / t)) :=
  rfl

omit [DecidableEq ι] in
@[simp]
theorem softProduct_empty (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) : softProduct κ t f ∅ = 1 :=
  Finset.prod_empty

/-- The product of the soft test functions over a disjoint union is the product of the
products. -/
theorem softProduct_union (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) {s s' : Finset ι}
    (h : Disjoint s s') :
    softProduct κ t f (s ∪ s') = softProduct κ t f s * softProduct κ t f s' :=
  Finset.prod_union h

omit [DecidableEq ι] in
/-- The product of the soft test functions takes values in `[0, 1]`. -/
theorem softProduct_mem_Icc (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) :
    softProduct κ t f s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ ↦ softChi_nonneg κ _,
    Finset.prod_le_one₀ (fun _ _ ↦ softChi_nonneg κ _) fun _ _ ↦ softChi_le_one κ _⟩

/-- The term `P ⊆ s` of the sharp decomposition is the term `P` of the partition of unity of the
powerset of `s` with the weights `1_{f_□ < t}`. -/
theorem sharpTerm_eq_powersetWeight (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (hP : P ⊆ s) :
    sharpTerm t f s P = s.powersetWeight (fun i ↦ if f i < t then 1 else 0) P := by
  rw [Finset.powersetWeight_eq_prod_mul_prod_sdiff _ hP, sharpTerm, mul_comm]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases h : f i < t
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

/-- The term `P` of the soft decomposition is the term `P` of the partition of unity of the
powerset of `s ∪ P` with the weights `χ̄(f_□ / t)`. -/
theorem softTerm_eq_powersetWeight_union (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) :
    softTerm κ t f s P = (s ∪ P).powersetWeight (fun i ↦ softChi κ (f i / t)) P := by
  rw [Finset.powersetWeight_eq_prod_mul_prod_sdiff _ Finset.subset_union_right,
    Finset.union_sdiff_right, softTerm, mul_comm]

/-- The term `P ⊆ s` of the soft decomposition is the term `P` of the partition of unity of the
powerset of `s` with the weights `χ̄(f_□ / t)`. -/
theorem softTerm_eq_powersetWeight (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (hP : P ⊆ s) :
    softTerm κ t f s P = s.powersetWeight (fun i ↦ softChi κ (f i / t)) P := by
  rw [softTerm_eq_powersetWeight_union, Finset.union_eq_left.2 hP]

/-- The sharp decomposition of unity [WL] `eq:sharp-decomposition`. -/
theorem sum_powerset_sharpTerm (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) :
    ∑ P ∈ s.powerset, sharpTerm t f s P = 1 := by
  rw [← s.sum_powersetWeight fun i ↦ if f i < t then 1 else 0]
  exact Finset.sum_congr rfl fun P hP ↦ sharpTerm_eq_powersetWeight t f (Finset.mem_powerset.1 hP)

/-- **[WL] `lem:soft-decomposition`(i)**: the soft decomposition of unity
`eq:soft-decomposition`. -/
theorem sum_powerset_softTerm (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s : Finset ι) :
    ∑ P ∈ s.powerset, softTerm κ t f s P = 1 := by
  rw [← s.sum_powersetWeight fun i ↦ softChi κ (f i / t)]
  exact Finset.sum_congr rfl fun P hP ↦ softTerm_eq_powersetWeight κ t f (Finset.mem_powerset.1 hP)

/-- **[WL] `lem:soft-decomposition`(i)** for the family of all cubes of a finite type. -/
theorem sum_softTerm_univ [Fintype ι] (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    ∑ P : Finset ι, softTerm κ t f Finset.univ P = 1 := by
  rw [← Finset.powerset_univ]
  exact sum_powerset_softTerm κ t f Finset.univ

theorem softTerm_nonneg (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) :
    0 ≤ softTerm κ t f s P := by
  rw [softTerm_eq_powersetWeight_union]
  exact Finset.powersetWeight_nonneg (fun _ _ ↦ softChi_nonneg _ _) fun _ _ ↦ softChi_le_one _ _

theorem softTerm_le_one (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) :
    softTerm κ t f s P ≤ 1 := by
  rw [softTerm_eq_powersetWeight_union]
  exact Finset.powersetWeight_le_one (fun _ _ ↦ softChi_nonneg _ _) fun _ _ ↦ softChi_le_one _ _

/-- **[WL] `lem:soft-decomposition`(i)**: each term of the soft decomposition has values in
`[0, 1]`. -/
theorem softTerm_mem_Icc (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (s P : Finset ι) :
    softTerm κ t f s P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨softTerm_nonneg κ t f s P, softTerm_le_one κ t f s P⟩

/-- The term `P ⊆ s` of the soft decomposition as one product over the cubes of `s`. -/
theorem softTerm_eq_prod_ite (κ : ℝ) (t : ℝ≥0∞) (f : ι → ℝ≥0∞) (hP : P ⊆ s) :
    softTerm κ t f s P =
      ∏ i ∈ s, if i ∈ P then 1 - softChi κ (f i / t) else softChi κ (f i / t) :=
  softTerm_eq_powersetWeight κ t f hP

/-- The factor of a passed test function is positive exactly for `f_□ < (1 + κ_s) t`. -/
theorem softChi_div_pos_iff (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) {a : ℝ≥0∞} :
    0 < softChi κ (a / t) ↔ a < (1 + ENNReal.ofReal κ) * t := by
  rw [softChi_pos_iff hκ, ENNReal.div_lt_iff (Or.inl ht0) (Or.inl htop)]

/-- The cutoff `(1 + κ_s) t` of Core `def:soft-test` in `ℝ` and in `ℝ≥0∞`, for finite `t`. -/
theorem ofReal_softThreshold (hκ : 0 ≤ κ) (htop : t ≠ ∞) :
    ENNReal.ofReal ((1 + κ) * t.toReal) = (1 + ENNReal.ofReal κ) * t := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop,
    ENNReal.ofReal_add zero_le_one hκ, ENNReal.ofReal_one]

/-- A single factor in Core `eq:soft-term` is nonzero exactly below the cutoff. -/
theorem softChi_div_ne_zero_iff (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) {a : ℝ≥0∞} :
    softChi κ (a / t) ≠ 0 ↔ a < (1 + ENNReal.ofReal κ) * t := by
  rw [← softChi_div_pos_iff hκ ht0 htop, (softChi_nonneg κ _).lt_iff_ne']

omit [DecidableEq ι] in
/-- **Nonvanishing of a product of soft tests** (Core, `def:soft-test`, [WL],
`lem:soft-decomposition`(ii)). Each tested value must lie strictly below the cutoff. -/
theorem softProduct_ne_zero_iff (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) :
    softProduct κ t f s ≠ 0 ↔ ∀ i ∈ s, f i < (1 + ENNReal.ofReal κ) * t := by
  simp only [softProduct, Finset.prod_ne_zero_iff, softChi_div_ne_zero_iff hκ ht0 htop]

/-- The factor of a failed test function is positive exactly for `f_□ > t`. -/
theorem one_sub_softChi_div_pos_iff (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) {a : ℝ≥0∞} :
    0 < 1 - softChi κ (a / t) ↔ t < a := by
  rw [sub_pos, softChi_lt_one_iff hκ, ENNReal.lt_div_iff_mul_lt (Or.inl ht0) (Or.inl htop),
    one_mul]

/-- **[WL] `lem:soft-decomposition`(ii)**: the term `P` of the soft decomposition vanishes
unless `f_□ < (1 + κ_s) t` for every cube outside `P` and `f_□ > t` for every cube of `P`.
The converse holds as well. -/
theorem softTerm_ne_zero_iff (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) :
    softTerm κ t f s P ≠ 0 ↔
      (∀ i ∈ s \ P, f i < (1 + ENNReal.ofReal κ) * t) ∧ ∀ i ∈ P, t < f i := by
  rw [softTerm_eq_powersetWeight_union, Finset.powersetWeight_ne_zero_iff, Finset.union_sdiff_right,
    Finset.union_inter_cancel_right]
  refine and_congr (forall₂_congr fun i _ ↦ ?_) (forall₂_congr fun i _ ↦ ?_)
  · exact softChi_div_ne_zero_iff hκ ht0 htop
  · rw [← one_sub_softChi_div_pos_iff hκ ht0 htop, (one_sub_softChi_nonneg κ _).lt_iff_ne',
      Ne, Ne, sub_eq_zero, eq_comm]

/-- **[WL] `lem:soft-decomposition`(ii)**, as it is used: a term of the soft decomposition
which does not vanish has `f_□ < (1 + κ_s) t` for the cubes whose test functions have
passed. -/
theorem lt_of_softTerm_ne_zero (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : softTerm κ t f s P ≠ 0) {i : ι} (hi : i ∈ s) (hiP : i ∉ P) :
    f i < (1 + ENNReal.ofReal κ) * t :=
  ((softTerm_ne_zero_iff hκ ht0 htop).1 h).1 i (Finset.mem_sdiff.2 ⟨hi, hiP⟩)

/-- **[WL] `lem:soft-decomposition`(ii)**, as it is used: a term of the soft decomposition
which does not vanish has `f_□ > t` for the cubes whose test functions have failed. -/
theorem lt_of_softTerm_ne_zero' (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : softTerm κ t f s P ≠ 0) {i : ι} (hiP : i ∈ P) : t < f i :=
  ((softTerm_ne_zero_iff hκ ht0 htop).1 h).2 i hiP

/-- **[WL] `lem:soft-decomposition`(ii)**: the term `P` of the soft decomposition is bounded
by the term `P` of the sharp decomposition in which the passed test functions are taken at the
threshold `(1 + κ_s) t` and the failed ones at the threshold `t`, with strict inequality. -/
theorem softTerm_le_sharp (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞) (f : ι → ℝ≥0∞)
    (s P : Finset ι) :
    softTerm κ t f s P ≤
      (∏ i ∈ s \ P, if f i < (1 + ENNReal.ofReal κ) * t then 1 else 0) *
        ∏ i ∈ P, if t < f i then 1 else 0 := by
  refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ softChi_nonneg _ _) fun i _ ↦ ?_)
    (Finset.prod_le_prod₀ (fun _ _ ↦ one_sub_softChi_nonneg _ _) fun i _ ↦ ?_)
    (Finset.prod_nonneg fun _ _ ↦ one_sub_softChi_nonneg _ _)
    (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · split_ifs with h
    · exact softChi_le_one _ _
    · exact (not_lt.1 (mt (softChi_div_pos_iff hκ ht0 htop).1 h))
  · split_ifs with h
    · exact one_sub_softChi_le_one _ _
    · exact (not_lt.1 (mt (one_sub_softChi_div_pos_iff hκ ht0 htop).1 h))

/-- The difference of the terms `P` of the soft decompositions of two families is at most the
sum of the differences of the values of `χ̄`. -/
theorem abs_softTerm_sub_le_sum (κ : ℝ) (t : ℝ≥0∞) (f f' : ι → ℝ≥0∞) (hP : P ⊆ s) :
    |softTerm κ t f s P - softTerm κ t f' s P| ≤
      ∑ i ∈ s, |softChi κ (f i / t) - softChi κ (f' i / t)| := by
  rw [softTerm_eq_powersetWeight κ t f hP, softTerm_eq_powersetWeight κ t f' hP]
  exact Finset.abs_powersetWeight_sub_le (fun _ _ ↦ softChi_mem_Icc _ _)
    fun _ _ ↦ softChi_mem_Icc _ _

/-- **[WL] `lem:soft-decomposition`(iii)**, the bound `eq:soft-difference`: for two families
`(f_□)`, `(f'_□)` with values in `[0, ∞]`, the terms `P` of their soft decompositions satisfy

`|Π_P - Π'_P| ≤ (κ_s t)⁻¹ ∑_□ |f_□ - f'_□|`,

where `|f_□ - f'_□|` is `0` where both are infinite and `∞` where exactly one is
(`absDiff`). -/
theorem ofReal_abs_softTerm_sub_le (hκ : 0 < κ) (ht0 : t ≠ 0) (f f' : ι → ℝ≥0∞)
    (hP : P ⊆ s) :
    ENNReal.ofReal |softTerm κ t f s P - softTerm κ t f' s P| ≤
      (∑ i ∈ s, absDiff (f i) (f' i)) / (ENNReal.ofReal κ * t) := by
  have hκ0 : ENNReal.ofReal κ ≠ 0 := (ENNReal.ofReal_pos.2 hκ).ne'
  calc ENNReal.ofReal |softTerm κ t f s P - softTerm κ t f' s P|
      ≤ ENNReal.ofReal (∑ i ∈ s, |softChi κ (f i / t) - softChi κ (f' i / t)|) :=
        ENNReal.ofReal_le_ofReal (abs_softTerm_sub_le_sum κ t f f' hP)
    _ = ∑ i ∈ s, ENNReal.ofReal |softChi κ (f i / t) - softChi κ (f' i / t)| :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    _ ≤ ∑ i ∈ s, absDiff (f i) (f' i) / (ENNReal.ofReal κ * t) :=
        Finset.sum_le_sum fun i _ ↦ by
          refine (ofReal_abs_softChi_sub_le hκ _ _).trans_eq ?_
          rw [ENNReal.absDiff_div ht0, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
            ENNReal.mul_inv (Or.inl hκ0) (Or.inr ht0), mul_comm t⁻¹]
    _ = (∑ i ∈ s, absDiff (f i) (f' i)) / (ENNReal.ofReal κ * t) := by
        simp only [div_eq_mul_inv, Finset.sum_mul]

/-- **[WL] `lem:soft-decomposition`(iii)**, the bound `eq:soft-difference` for two families of
finite numbers and a threshold `t ∈ (0, ∞)`. -/
theorem abs_softTerm_sub_le (hκ : 0 < κ) {t : ℝ≥0} (ht : 0 < t) (g g' : ι → ℝ≥0)
    (hP : P ⊆ s) :
    |softTerm κ t (fun i ↦ g i) s P - softTerm κ t (fun i ↦ g' i) s P| ≤
      1 / (κ * t) * ∑ i ∈ s, |(g i : ℝ) - g' i| := by
  have ht' : (0 : ℝ) < t := ht
  have h := ofReal_abs_softTerm_sub_le hκ (ENNReal.coe_ne_zero.2 ht.ne')
    (fun i ↦ (g i : ℝ≥0∞)) (fun i ↦ g' i) hP
  have hsum : ∑ i ∈ s, absDiff (g i : ℝ≥0∞) (g' i) =
      ENNReal.ofReal (∑ i ∈ s, |(g i : ℝ) - g' i|) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ENNReal.absDiff_coe, ← edist_nndist, edist_dist, NNReal.dist_eq]
  have ht2 : (t : ℝ≥0∞) = ENNReal.ofReal t := (ENNReal.ofReal_coe_nnreal).symm
  rw [hsum, ht2, ← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_div_of_pos (mul_pos hκ ht'),
    ENNReal.ofReal_le_ofReal_iff (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_pos hκ ht').le)] at h
  rw [one_div, inv_mul_eq_div]
  rwa [ht2]

end Decomposition

end WilsonLoop

end CoreLean
