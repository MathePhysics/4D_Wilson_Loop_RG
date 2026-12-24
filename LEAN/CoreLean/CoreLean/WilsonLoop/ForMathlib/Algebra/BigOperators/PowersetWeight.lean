module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# The partition of unity of a powerset

For a finite set `s` and weights `a i`, expanding `1 = ∏_{i ∈ s} ((1 - a i) + a i)` writes `1` as
a sum over the subsets `P ⊆ s` of the products

`s.powersetWeight a P = ∏_{i ∈ s} (if i ∈ P then 1 - a i else a i)
  = ∏_{i ∈ P} (1 - a i) * ∏_{i ∈ s \ P} a i`.

When the weights lie in `[0, 1]` the terms lie in `[0, 1]`: they are the probabilities that
exactly the indices of `P` fail when every `i ∈ s` passes, independently, with the probability
`a i`.  With `a i = 1_{f_i < t}` this is the sharp decomposition of unity by the thresholds of a
family of functions `f_i`, and with continuous weights `a i = χ(f_i / t)` it is the soft
decomposition ([WL] `eq:sharp-decomposition`, `eq:soft-decomposition`,
`lem:soft-decomposition`), which the lattice construction of [WL] and of the Balaban Core uses
to split a measure according to the tests of the cubes
(`MeasureTheory.Measure.sum_withDensity_powersetWeight` in
`CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition`).

The terms depend continuously on the weights: for weights in `[0, 1]` the term `P` is
`1`-Lipschitz for the `ℓ¹`-distance of the weights.

## Main definitions

* `Finset.powersetWeight s a P`: the term `∏_{i ∈ s} (if i ∈ P then 1 - a i else a i)`.

## Main results

* `Finset.powersetWeight_eq_prod_inter_mul_prod_sdiff`,
  `Finset.powersetWeight_eq_prod_mul_prod_sdiff`: the term `P` as the product of the factors
  `1 - a i` over `s ∩ P` (over `P`, if `P ⊆ s`) and of the factors `a i` over `s \ P`.
* `Finset.sum_powersetWeight`, `Finset.sum_powersetWeight_univ`:
  `∑_{P ⊆ s} s.powersetWeight a P = 1`.
* `Finset.powersetWeight_ne_zero_iff`: the term `P` vanishes unless `a i ≠ 0` on `s \ P` and
  `a i ≠ 1` on `s ∩ P` ([WL] `lem:soft-decomposition`(ii)).
* `Finset.powersetWeight_nonneg`, `Finset.powersetWeight_le_one`,
  `Finset.powersetWeight_mem_Icc`: the terms of weights in `[0, 1]` lie in `[0, 1]`
  ([WL] `lem:soft-decomposition`(i)).
* `Finset.abs_powersetWeight_sub_le`: `|w_P(a) - w_P(b)| ≤ ∑_{i ∈ s} |a i - b i|` for weights in
  `[0, 1]` (the proof of [WL] `lem:soft-decomposition`(iii)).

## Implementation notes

* The term is one product over `s`, so that every hypothesis on the weights is a hypothesis on
  `s` only, and it depends on `P` only through `s ∩ P` (`Finset.powersetWeight_inter`).
* The index `P` of a term is the set of the factors `1 - a i`, the "failures": this is the
  convention of [WL], where `P` is the union of the cubes whose tests have failed.  It is also
  the convention of `Finset.prod_add` with `f = 1 - a` and `g = a`, whose term `t` is
  `(∏_{i ∈ t} f i) * ∏_{i ∈ s \ t} g i`, so that `Finset.sum_powersetWeight` is `Finset.prod_add`
  read backwards.
* A Mathlib candidate, for `Mathlib/Algebra/BigOperators/Ring/Finset.lean`, next to
  `Finset.prod_add` (its name to be settled there).
-/

namespace Finset

variable {ι R : Type*} [DecidableEq ι]

section CommRing

variable [CommRing R] (s : Finset ι) (a : ι → R) (P : Finset ι)

/-- The term `P` of the expansion of `1 = ∏_{i ∈ s} ((1 - a i) + a i)`: the product over `s` of
the complementary weights `1 - a i` for `i ∈ P` and of the weights `a i` for `i ∉ P`.  For
weights in `[0, 1]` and `P ⊆ s` it is the probability that exactly the indices of `P` fail when
every `i ∈ s` passes, independently, with the probability `a i` ([WL] `eq:sharp-decomposition`,
`eq:soft-decomposition`). -/
def powersetWeight : R :=
  ∏ i ∈ s, if i ∈ P then 1 - a i else a i

theorem powersetWeight_eq_prod_piecewise :
    s.powersetWeight a P = ∏ i ∈ s, P.piecewise (fun i ↦ 1 - a i) a i :=
  rfl

/-- The term `P` as the product of the factors `1 - a i` over `s ∩ P` and of the factors `a i`
over `s \ P`. -/
theorem powersetWeight_eq_prod_inter_mul_prod_sdiff :
    s.powersetWeight a P = (∏ i ∈ s ∩ P, (1 - a i)) * ∏ i ∈ s \ P, a i := by
  rw [powersetWeight_eq_prod_piecewise, prod_piecewise]

variable {s P} in
/-- The term `P ⊆ s` as the product of the factors `1 - a i` over `P` and of the factors `a i`
over `s \ P`. -/
theorem powersetWeight_eq_prod_mul_prod_sdiff (hP : P ⊆ s) :
    s.powersetWeight a P = (∏ i ∈ P, (1 - a i)) * ∏ i ∈ s \ P, a i := by
  rw [powersetWeight_eq_prod_inter_mul_prod_sdiff, inter_eq_right.2 hP]

/-- The term `P` depends on `P` only through `s ∩ P`. -/
@[simp]
theorem powersetWeight_inter : s.powersetWeight a (s ∩ P) = s.powersetWeight a P :=
  prod_congr rfl fun i hi ↦ by simp [hi]

@[simp]
theorem powersetWeight_empty : s.powersetWeight a ∅ = ∏ i ∈ s, a i := by
  simp [powersetWeight]

@[simp]
theorem powersetWeight_self : s.powersetWeight a s = ∏ i ∈ s, (1 - a i) :=
  prod_congr rfl fun _ hi ↦ by simp [hi]

@[simp]
theorem empty_powersetWeight : (∅ : Finset ι).powersetWeight a P = 1 :=
  prod_empty

/-- **The partition of unity of the powerset**: `∑_{P ⊆ s} s.powersetWeight a P = 1`
([WL] `eq:sharp-decomposition`, `lem:soft-decomposition`(i)). -/
theorem sum_powersetWeight : ∑ P ∈ s.powerset, s.powersetWeight a P = 1 := by
  have h : ∀ i ∈ s, (1 - a i) + a i = 1 := fun i _ ↦ sub_add_cancel _ _
  rw [← prod_const_one (s := s), ← prod_congr rfl h, prod_add]
  exact sum_congr rfl fun P hP ↦ powersetWeight_eq_prod_mul_prod_sdiff a (mem_powerset.1 hP)

/-- **The partition of unity of the subsets of a finite type**:
`∑_P univ.powersetWeight a P = 1`. -/
theorem sum_powersetWeight_univ [Fintype ι] : ∑ P, (univ : Finset ι).powersetWeight a P = 1 := by
  rw [← powerset_univ]
  exact sum_powersetWeight univ a

variable {s a P} in
/-- The term `P` vanishes exactly when a weight `a i` vanishes on `s \ P` or a weight `a i` is
`1` on `s ∩ P` ([WL] `lem:soft-decomposition`(ii)). -/
theorem powersetWeight_ne_zero_iff [NoZeroDivisors R] [Nontrivial R] :
    s.powersetWeight a P ≠ 0 ↔ (∀ i ∈ s \ P, a i ≠ 0) ∧ ∀ i ∈ s ∩ P, a i ≠ 1 := by
  rw [powersetWeight_eq_prod_inter_mul_prod_sdiff, and_comm]
  simp only [ne_eq, mul_eq_zero, not_or, prod_eq_zero_iff, not_exists, not_and, sub_eq_zero,
    eq_comm (a := (1 : R))]

end CommRing

section Order

variable [CommRing R] {s P : Finset ι} {a b : ι → R}

/-- The terms of weights in `[0, 1]` are nonnegative ([WL] `lem:soft-decomposition`(i)). -/
theorem powersetWeight_nonneg [PartialOrder R] [IsOrderedRing R] (h₀ : ∀ i ∈ s, 0 ≤ a i)
    (h₁ : ∀ i ∈ s, a i ≤ 1) : 0 ≤ s.powersetWeight a P :=
  prod_nonneg fun i hi ↦ by
    split_ifs
    exacts [sub_nonneg.2 (h₁ i hi), h₀ i hi]

/-- The terms of weights in `[0, 1]` are at most `1` ([WL] `lem:soft-decomposition`(i)). -/
theorem powersetWeight_le_one [PartialOrder R] [IsOrderedRing R] (h₀ : ∀ i ∈ s, 0 ≤ a i)
    (h₁ : ∀ i ∈ s, a i ≤ 1) : s.powersetWeight a P ≤ 1 :=
  prod_le_one₀
    (fun i hi ↦ by
      split_ifs
      exacts [sub_nonneg.2 (h₁ i hi), h₀ i hi])
    fun i hi ↦ by
      split_ifs
      exacts [sub_le_self _ (h₀ i hi), h₁ i hi]

/-- The terms of weights in `[0, 1]` lie in `[0, 1]` ([WL] `lem:soft-decomposition`(i)). -/
theorem powersetWeight_mem_Icc [PartialOrder R] [IsOrderedRing R]
    (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1) : s.powersetWeight a P ∈ Set.Icc 0 1 :=
  ⟨powersetWeight_nonneg (fun i hi ↦ (ha i hi).1) fun i hi ↦ (ha i hi).2,
    powersetWeight_le_one (fun i hi ↦ (ha i hi).1) fun i hi ↦ (ha i hi).2⟩

/-- The term `P` depends on weights in `[0, 1]` in a `1`-Lipschitz way for the `ℓ¹`-distance
of the weights: `|w_P(a) - w_P(b)| ≤ ∑_{i ∈ s} |a i - b i|` (the proof of
[WL] `lem:soft-decomposition`(iii)). -/
theorem abs_powersetWeight_sub_le [LinearOrder R] [IsStrictOrderedRing R]
    (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1) (hb : ∀ i ∈ s, b i ∈ Set.Icc 0 1) :
    |s.powersetWeight a P - s.powersetWeight b P| ≤ ∑ i ∈ s, |a i - b i| := by
  have hbound : ∀ c : ι → R, (∀ i ∈ s, c i ∈ Set.Icc 0 1) →
      ∀ i ∈ s, |if i ∈ P then 1 - c i else c i| ≤ 1 := fun c hc i hi ↦ by
    have h := hc i hi
    split_ifs
    exacts [(abs_of_nonneg (sub_nonneg.2 h.2)).trans_le (sub_le_self _ h.1),
      (abs_of_nonneg h.1).trans_le h.2]
  refine (abs_prod_sub_prod_le s (hbound a ha) (hbound b hb)).trans_eq
    (sum_congr rfl fun i _ ↦ ?_)
  split_ifs
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
  · rfl

end Order

end Finset
