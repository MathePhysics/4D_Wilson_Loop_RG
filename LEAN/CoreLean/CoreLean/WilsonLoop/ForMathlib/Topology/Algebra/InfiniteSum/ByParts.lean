module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summation by parts against the tails

For a nondecreasing sequence `m` with `m 0 = 0`, write `m (τ i) = Σ_{s < τ i} (m (s + 1) - m s)` and
exchange the sums: if for every `t ≥ 1` the weights `a i` of the indices with `τ i ≥ t` sum to at
most `A` times the tail `Σ_{u ≥ t} w u` of a second sequence, then `Σ_i a i m(τ i) ≤ A Σ_u w u m u`.
This is the summation by parts of the proof of [WL] `lem:tail-to-sum`
(`Proof/TailToSum.lean`).  Mathlib has Abel's summation for finite sums
(`Finset.sum_range_by_parts`) and against integrals, not this form for infinite sums.

A Mathlib candidate, for `Mathlib/Topology/Algebra/InfiniteSum/`.

## Main statements

* `ENNReal.sum_range_tsub`: the increments of a nondecreasing sequence in `ℝ≥0∞` telescope.
* `ENNReal.tsum_mul_le_of_tail_le`, `tsum_mul_le_of_tail_le`: the summation by parts, in `ℝ≥0∞`
  and for real weights.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

/-- **The increments of a nondecreasing sequence telescope**: `Σ_{i < n} (m (i + 1) - m i) =
m n - m 0` in `ℝ≥0∞` (Mathlib's `Finset.sum_range_tsub` needs `AddLeftReflectLE`, which `ℝ≥0∞`
lacks). -/
theorem ENNReal.sum_range_tsub {m : ℕ → ℝ≥0∞} (hm : Monotone m) (n : ℕ) :
    ∑ i ∈ range n, (m (i + 1) - m i) = m n - m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, add_comm, tsub_add_tsub_cancel (hm n.le_succ) (hm (Nat.zero_le n))]

/-- A nondecreasing sequence with `m 0 = 0` is the sum of its increments `m (s + 1) - m s` over
`s < t`. -/
theorem ENNReal.tsum_indicator_lt_tsub {m : ℕ → ℝ≥0∞} (hm : Monotone m) (hm0 : m 0 = 0)
    (t : ℕ) : ∑' s, {s | s < t}.indicator (fun s ↦ m (s + 1) - m s) s = m t := by
  rw [tsum_eq_sum (s := range t) fun s hs ↦ by simp_all,
    sum_congr rfl fun s hs ↦ Set.indicator_of_mem (by simpa using hs) _,
    ENNReal.sum_range_tsub hm, hm0, tsub_zero]

/-- **Summation by parts against the tails**: for a
nondecreasing `m` with `m 0 = 0`, if for every `t ≥ 1` the weights `a i` of the indices with
`τ i ≥ t` sum to at most `A Σ_{u ≥ t} w u`, then `Σ_i a i m(τ i) ≤ A Σ_u w u m u`. -/
theorem ENNReal.tsum_mul_le_of_tail_le {ι : Type*} {a : ι → ℝ≥0∞} {τ : ι → ℕ} {m w : ℕ → ℝ≥0∞}
    {A : ℝ≥0∞} (hm : Monotone m) (hm0 : m 0 = 0)
    (h : ∀ t, 1 ≤ t → ∑' i, {i | t ≤ τ i}.indicator a i ≤ A * ∑' u, {u | t ≤ u}.indicator w u) :
    ∑' i, a i * m (τ i) ≤ A * ∑' u, w u * m u := by
  calc ∑' i, a i * m (τ i)
      = ∑' s, (m (s + 1) - m s) * ∑' i, {i | s + 1 ≤ τ i}.indicator a i := by
        simp_rw [← ENNReal.tsum_indicator_lt_tsub hm hm0 (τ _), ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun s ↦ tsum_congr fun i ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> first | omega | simp [mul_comm]
    _ ≤ ∑' s, (m (s + 1) - m s) * (A * ∑' u, {u | s + 1 ≤ u}.indicator w u) :=
        tsum_le_tsum fun s ↦ by gcongr; exact h _ le_add_self
    _ = A * ∑' u, w u * m u := by
        rw [← ENNReal.tsum_mul_left]
        conv_rhs => enter [1, u]; rw [← ENNReal.tsum_indicator_lt_tsub hm hm0 u,
          ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun s ↦ ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun u ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> first | omega | ring

/-- **Summation by parts against the tails**, for real weights (see
`ENNReal.tsum_mul_le_of_tail_le`): for summable nonnegative `a` and `w`, a nondecreasing `m`
with `m 0 = 0` such that `w m` is summable, and `A ≥ 0`, if for every `t ≥ 1` the weights `a i`
of the indices with `τ i ≥ t` sum to at most `A Σ_{u ≥ t} w u`, then
`Σ_i a i m(τ i) ≤ A Σ_u w u m u`. -/
theorem tsum_mul_le_of_tail_le {ι : Type*} {a : ι → ℝ} {τ : ι → ℕ} {m w : ℕ → ℝ} {A : ℝ}
    (ha : 0 ≤ a) (hsa : Summable a) (hw : 0 ≤ w) (hsw : Summable w) (hm : Monotone m)
    (hm0 : m 0 = 0) (hs : Summable fun u ↦ w u * m u) (hA : 0 ≤ A)
    (h : ∀ t, 1 ≤ t → ∑' i, {i | t ≤ τ i}.indicator a i ≤ A * ∑' u, {u | t ≤ u}.indicator w u) :
    ∑' i, a i * m (τ i) ≤ A * ∑' u, w u * m u := by
  have hm' : ∀ t, 0 ≤ m t := fun t ↦ by simpa [hm0] using hm (Nat.zero_le t)
  have hia (t : ℕ) (i : ι) : ENNReal.ofReal ({i | t ≤ τ i}.indicator a i) =
      {i | t ≤ τ i}.indicator (fun i ↦ ENNReal.ofReal (a i)) i := by
    by_cases hx : t ≤ τ i <;> simp [hx]
  have hiw (t u : ℕ) : ENNReal.ofReal ({u | t ≤ u}.indicator w u) =
      {u | t ≤ u}.indicator (fun u ↦ ENNReal.ofReal (w u)) u := by
    by_cases hx : t ≤ u <;> simp [hx]
  by_cases hs' : Summable fun i ↦ a i * m (τ i)
  swap
  · rw [tsum_eq_zero_of_not_summable hs']
    exact mul_nonneg hA (tsum_nonneg fun u ↦ mul_nonneg (hw u) (hm' u))
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA (tsum_nonneg fun u ↦
    mul_nonneg (hw u) (hm' u))), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (ha i) (hm' _)) hs',
    ENNReal.ofReal_tsum_of_nonneg (fun u ↦ mul_nonneg (hw u) (hm' u)) hs]
  simp_rw [ENNReal.ofReal_mul (ha _), ENNReal.ofReal_mul (hw _)]
  refine ENNReal.tsum_mul_le_of_tail_le (fun s t hst ↦ ENNReal.ofReal_le_ofReal (hm hst))
    (by simp [hm0]) fun t ht ↦ ?_
  have := ENNReal.ofReal_le_ofReal (h t ht)
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_tsum_of_nonneg
      (fun u ↦ Set.indicator_nonneg (fun u _ ↦ hw u) u) (hsw.indicator _),
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Set.indicator_nonneg (fun i _ ↦ ha i) i)
      (hsa.indicator _)] at this
  simpa only [hia, hiw] using this
