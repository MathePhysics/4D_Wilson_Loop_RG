module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Geometric sums over distinct exponents

* `Finset.sum_pow_le_inv_one_sub_of_injOn`: for `0 ≤ x < 1`, a sum of powers `x ^ f i` with
  pairwise distinct exponents is at most the geometric series `(1 - x)⁻¹`.
* `Finset.sum_sum_pow_sub_mul_le`: a double sum `∑_j ∑_{i : a_j ≤ b_i} x ^ (b_i - a_j) g_i` with
  distinct `a_j` is at most `(1 - x)⁻¹ ∑_i g_i`, over the `i` which some `a_j` does not exceed.
* `Finset.sum_pow_sub_le_inv_one_sub`: for indices `j ≤ n` in a finite set, the sum of the lags
  `x ^ (n - j)` is at most `(1 - x)⁻¹` (the form used in Supplement `lem:loop-recursion`).

A Mathlib candidate, for `Mathlib/Algebra/Order/Field/GeomSum.lean`, next to
`geom_sum_Ico_le_of_lt_one`.
-/

@[expose] public section

namespace Finset

/-- **A sum of powers with distinct exponents is at most the geometric series**: for `0 ≤ x < 1`
and `f` injective on `s`, `∑_{i ∈ s} x ^ f i ≤ (1 - x)⁻¹`. -/
theorem sum_pow_le_inv_one_sub_of_injOn {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K} (hx : 0 ≤ x) (h'x : x < 1) {s : Finset ι} {f : ι → ℕ}
    (hf : Set.InjOn f s) : ∑ i ∈ s, x ^ f i ≤ (1 - x)⁻¹ := by
  classical
  rw [← sum_image hf]
  calc ∑ m ∈ s.image f, x ^ m ≤ ∑ m ∈ Ico 0 ((s.image f).sup id + 1), x ^ m :=
        sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ mem_Ico.2 ⟨m.zero_le, Nat.lt_succ_of_le (le_sup (f := id) hm)⟩)
          fun _ _ _ ↦ pow_nonneg hx _
    _ ≤ x ^ 0 / (1 - x) := geom_sum_Ico_le_of_lt_one hx h'x
    _ = (1 - x)⁻¹ := by rw [pow_zero, one_div]

/-- **A double sum with geometric weights in the gaps**: for `0 ≤ x < 1`, `a` injective on `s` and
`g ≥ 0`, `∑_{j ∈ s} ∑_{i ∈ t, a_j ≤ b_i} x ^ (b_i - a_j) g_i ≤ (1 - x)⁻¹ ∑ g_i`, the last sum over
the `i ∈ t` with `a_j ≤ b_i` for some `j ∈ s`. -/
theorem sum_sum_pow_sub_mul_le {K ι κ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K} (hx : 0 ≤ x) (h'x : x < 1) {s : Finset ι} {t : Finset κ}
    {a : ι → ℕ} (ha : Set.InjOn a s) (b : κ → ℕ) {g : κ → K} (hg : ∀ i ∈ t, 0 ≤ g i)
    [DecidablePred fun i ↦ ∃ j ∈ s, a j ≤ b i] :
    ∑ j ∈ s, ∑ i ∈ t with a j ≤ b i, x ^ (b i - a j) * g i ≤
      (1 - x)⁻¹ * ∑ i ∈ t with ∃ j ∈ s, a j ≤ b i, g i := by
  rw [sum_comm' (s' := fun i ↦ {j ∈ s | a j ≤ b i}) (t' := {i ∈ t | ∃ j ∈ s, a j ≤ b i})
    (fun j i ↦ by simp only [mem_filter]; exact ⟨fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1, j, h.1, h.2.2⟩,
      fun h ↦ ⟨h.1.1, h.2.1, h.1.2⟩⟩), mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (sum_pow_le_inv_one_sub_of_injOn hx h'x fun j hj j' hj' h ↦ ?_)
    (hg i (mem_filter.1 hi).1)
  obtain ⟨hjs, hjb⟩ : j ∈ s ∧ a j ≤ b i := by simpa using hj
  obtain ⟨hjs', hjb'⟩ : j' ∈ s ∧ a j' ≤ b i := by simpa using hj'
  exact ha hjs hjs' (by omega)

/-- The geometric sum over the lags `n - j` of a finite set of indices `j ≤ n` is at most
`(1 - x)⁻¹`, for `0 ≤ x < 1`. -/
theorem sum_pow_sub_le_inv_one_sub {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : Finset ℕ} {n : ℕ} {x : K} (hs : ∀ j ∈ s, j ≤ n) (hx : 0 ≤ x) (hx₁ : x < 1) :
    ∑ j ∈ s, x ^ (n - j) ≤ (1 - x)⁻¹ := by
  refine sum_pow_le_inv_one_sub_of_injOn hx hx₁ ?_
  intro i hi j hj hij
  have hi' := hs i hi
  have hj' := hs j hj
  omega

end Finset
