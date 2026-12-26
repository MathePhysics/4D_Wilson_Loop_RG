module

public import CoreLean.StepPlaquettesArith
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import Mathlib.Analysis.PSeries

/-!
# The sums of the induction of `prop:history-regular`(ii) — `eq:history-induction`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:history-regular`) bounds the
plaquettes of the background of data with a history layer by layer, by an induction on the
formation of the label (`eq:history-induction`):

`A_j(U) ≤ B₃ ε̄_j + C₃₄ ∑_{n=j}^{m-1} L^{-16 max {n-j-2, 0}} ε_n
  + ∑'_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) ε_j / (2 N(n)²)`,

the second sum over the orders `n` of the operations of the formation with `h(n) = n - N(n) > j`.
It then bounds the two sums by `5 ε_j` each.  This file defines the two sums, the second over all
the orders up to a given one, and proves the two bounds.

## Main definitions

* `CoreLean.WilsonLoop.historyStepSum`: `∑_{n=j}^{k-1} L^{-16 max {n-j-2, 0}} ε_n`, the sum over the
  steps.
* `CoreLean.WilsonLoop.historyJoinSum`: the sum over the operations without the factor `ε_j`,
  `∑_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) / (2 N(n)²)` over the orders `n < k` with
  `h(n) = n - N(n) > j`.

## Main statements

* `CoreLean.WilsonLoop.historyStepSum_le`: the sum over the steps is at most `5 ε_j` if
  `ε_n ≤ c (n - j)^{1/2} ε_j` with `1 ≤ c ≤ √2` (`lem:cascade-factor`(i), `1 + β₀ ≤ √2`).
* `CoreLean.WilsonLoop.historyJoinSum_le`: the sum over the operations is at most `5`.
* `CoreLean.WilsonLoop.historyJoinSum_succ`: an operation of the order `k` adds its term to the
  sum over the operations; `CoreLean.WilsonLoop.mul_mul_sqrt_div_le_mul_one_add_sqrt_div`: the
  increment of `lem:join-plaquettes` is at most that term.
* `CoreLean.WilsonLoop.historyStepSum_mono`, `CoreLean.WilsonLoop.historyJoinSum_mono`: the sums
  grow with the last order, which the induction on the formation of a label uses.

## Implementation notes

* **The operations.**  The Core sums over the operations of the formation, at most one of each
  order, and bounds the sum by grouping the orders with one value `h₀` of `h(n)`: their depths
  `N(n) = n - h₀` are distinct, so that `∑ 1/(2 N(n)²) ≤ 1`.  `historyJoinSum` sums over all the
  orders `n < k` with `h(n) > j`, whether an operation of the order `n` occurs or not; the same
  grouping bounds it (`n ↦ (h(n) - j, N(n))` is injective).  A depth `N(n) = 0` gives the term `0`
  (division by zero); the depths of the operations are at least `1`
  (`OperationParams.one_le_depth`).
* **The steps.**  `historyStepSum_le` is upstream's `StepPlaquettesArith.step_sum` read on a finite
  sum; the first factors are `oldLayerDecay` of `lem:treated-coupling`.

## References

* Core, `prop:history-regular` and its proof, `eq:history-induction`, `lem:cascade-factor`(i),
  `lem:step-plaquettes` (the summation after it).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The sum over the steps -/

/-- **The sum over the steps in `eq:history-induction`** (Core, the proof of
`prop:history-regular`): `∑_{n=j}^{k-1} L^{-16 max {n-j-2, 0}} ε_n`, the steps from the orders
`j ≤ n < k`. -/
def historyStepSum (L : ℕ) (ε : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ n ∈ Ico j k, oldLayerDecay L n j * ε n

/-- **The sum over the steps is at most `5 ε_j`** (Core, the proof of `prop:history-regular` and the
summation after `lem:step-plaquettes`): if `ε_n ≤ c (n - j)^{1/2} ε_j` for `j < n < k`
(`lem:cascade-factor`(i), with `c = 1 + β₀`) and `1 ≤ c ≤ √2`, then
`∑_{n=j}^{k-1} L^{-16 max {n-j-2, 0}} ε_n ≤ ∑_{s ≥ 0} L^{-16 max {s-2, 0}} c max {1, s^{1/2}} ε_j
≤ 5 ε_j` for `L ≥ 3`. -/
theorem historyStepSum_le {L : ℕ} (hL : 3 ≤ L) {ε : ℕ → ℝ} {j k : ℕ} (hεj : 0 ≤ ε j) {c : ℝ}
    (hc₁ : 1 ≤ c) (hc : c ≤ √2) (hε : ∀ n, j < n → n < k → ε n ≤ c * √((n - j : ℕ) : ℝ) * ε j) :
    historyStepSum L ε j k ≤ 5 * ε j := by
  have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hsum, hle⟩ := StepPlaquettesArith.step_sum hL' (zero_le_one.trans hc₁) hc
  have hterm (s : ℕ) : 0 ≤ StepPlaquettesArith.term L c s := by
    unfold StepPlaquettesArith.term
    have := zero_le_one.trans hc₁
    positivity
  calc historyStepSum L ε j k
      ≤ ∑ n ∈ Ico j k, StepPlaquettesArith.term L c (n - j) * ε j := by
        refine sum_le_sum fun n hn ↦ ?_
        obtain ⟨hjn, hnk⟩ := mem_Ico.1 hn
        rw [StepPlaquettesArith.term, mul_assoc, oldLayerDecay, Nat.sub_sub]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases hjn.eq_or_lt with rfl | hjn
        · simpa using le_mul_of_one_le_left hεj hc₁
        · refine (hε n hjn hnk).trans (mul_le_mul_of_nonneg_right ?_ hεj)
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hc₁)
    _ = (∑ s ∈ range (k - j), StepPlaquettesArith.term L c s) * ε j := by
        rw [← sum_mul, sum_Ico_eq_sum_range]
        simp
    _ ≤ (∑' s, StepPlaquettesArith.term L c s) * ε j :=
        mul_le_mul_of_nonneg_right (hsum.sum_le_tsum _ fun s _ ↦ hterm s) hεj
    _ ≤ 5 * ε j := mul_le_mul_of_nonneg_right hle hεj

/-- The sum over the steps grows with the last order, for nonnegative thresholds. -/
theorem historyStepSum_mono (L : ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (j : ℕ) :
    Monotone (historyStepSum L ε j) := fun _ _ hk ↦
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hk) fun n _ _ ↦
    mul_nonneg (oldLayerDecay_nonneg L n j) (hε n)

/-- **A step from the order `n ≥ j` adds its term to the sum over the steps** (Core, the proof of
`prop:history-regular`(ii), `lem:step-plaquettes`): the sum up to `n + 1` is that up to `n` and
`L^{-16 max {n-j-2, 0}} ε_n`. -/
theorem historyStepSum_succ (L : ℕ) (ε : ℕ → ℝ) {j n : ℕ} (h : j ≤ n) :
    historyStepSum L ε j (n + 1) = historyStepSum L ε j n + oldLayerDecay L n j * ε n :=
  sum_Ico_succ_top h _

/-- The sum over the steps of no order is `0`. -/
@[simp]
theorem historyStepSum_self (L : ℕ) (ε : ℕ → ℝ) (j : ℕ) : historyStepSum L ε j j = 0 := by
  simp [historyStepSum]

/-- The sum over the steps is nonnegative, for nonnegative thresholds. -/
theorem historyStepSum_nonneg (L : ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (j k : ℕ) :
    0 ≤ historyStepSum L ε j k :=
  sum_nonneg fun n _ ↦ mul_nonneg (oldLayerDecay_nonneg L n j) (hε n)

/-! ### The sum over the operations -/

/-- **The term of an operation in `eq:history-induction`** without the factor `ε_j`, for
`s = h - j`: `L^{-16 max {s-2, 0}} (1 + s^{1/2})`. -/
def historyJoinTerm (L s : ℕ) : ℝ := ((L : ℝ) ^ (16 * (s - 2)))⁻¹ * (1 + √(s : ℝ))

/-- The terms of the operations are nonnegative. -/
theorem historyJoinTerm_nonneg (L s : ℕ) : 0 ≤ historyJoinTerm L s := by
  unfold historyJoinTerm
  positivity

/-- The terms with `s ≥ 3` are at most `¼ 2^{-(s-3)}`, for `L ≥ 2`. -/
theorem historyJoinTerm_add_three_le {L : ℕ} (hL : 2 ≤ L) (t : ℕ) :
    historyJoinTerm L (t + 3) ≤ 1 / 4 * (1 / 2) ^ t := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  -- `1 + (t + 3)^{1/2} ≤ t + 4 ≤ 2^{t+2}`
  have hsqrt : 1 + √((t + 3 : ℕ) : ℝ) ≤ 2 ^ (t + 2) := by
    have h₂ : ((t + 4 : ℕ) : ℝ) ≤ 2 ^ (t + 2) := by
      have : t + 4 ≤ 2 ^ (t + 2) := by
        induction t with
        | zero => norm_num
        | succ t ih =>
          have := Nat.one_le_two_pow (n := t + 2)
          rw [show t + 1 + 2 = t + 2 + 1 by ring, pow_succ]
          omega
      exact_mod_cast this
    have h₁ : √((t + 3 : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by
      have h : (1 : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t + 3)
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    push_cast at h₁ h₂ ⊢
    linarith
  -- `2^{2t+4} ≤ 2^{16(t+1)} ≤ L^{16(t+1)}`
  have hpow : (2 : ℝ) ^ (2 * t + 4) ≤ (L : ℝ) ^ (16 * (t + 1)) :=
    (pow_le_pow_right₀ one_le_two (by omega)).trans (pow_le_pow_left₀ zero_le_two hL' _)
  have hLpos : (0 : ℝ) < (L : ℝ) ^ (16 * (t + 1)) := by positivity
  rw [historyJoinTerm, show t + 3 - 2 = t + 1 by omega, inv_mul_le_iff₀ hLpos]
  calc 1 + √((t + 3 : ℕ) : ℝ) ≤ 2 ^ (t + 2) := hsqrt
    _ = (2 : ℝ) ^ (2 * t + 4) * (1 / 4 * (1 / 2) ^ t) := by
        rw [one_div_pow]
        field_simp
        ring
    _ ≤ (L : ℝ) ^ (16 * (t + 1)) * (1 / 4 * (1 / 2) ^ t) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)

/-- **The terms of the operations sum to at most `5`** (Core, the proof of `prop:history-regular`:
"`∑_{s ≥ 1} L^{-16 max {s-2, 0}} (1 + s^{1/2}) ≤ 5`"), for `L ≥ 2`: the first two are `2` and
`1 + √2`, and the others are at most `¼ 2^{-(s-3)}`. -/
theorem sum_Icc_historyJoinTerm_le {L : ℕ} (hL : 2 ≤ L) (k : ℕ) :
    ∑ s ∈ Icc 1 k, historyJoinTerm L s ≤ 5 := by
  have hsub : Icc 1 k ⊆ Ico 1 (k + 3) := fun s hs ↦ by
    simp only [mem_Icc, mem_Ico] at hs ⊢
    omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ historyJoinTerm_nonneg L s).trans ?_
  rw [sum_Ico_eq_sum_range, show k + 3 - 1 = k + 2 by omega, sum_range_succ', sum_range_succ']
  have h₁ : historyJoinTerm L (1 + 0) = 2 := by
    norm_num [historyJoinTerm]
  have h₂ : historyJoinTerm L (1 + (0 + 1)) = 1 + √2 := by
    norm_num [historyJoinTerm]
  have htail : ∑ t ∈ range k, historyJoinTerm L (1 + (t + 1 + 1)) ≤ 1 / 2 := by
    calc ∑ t ∈ range k, historyJoinTerm L (1 + (t + 1 + 1))
        ≤ ∑ t ∈ range k, 1 / 4 * (1 / 2 : ℝ) ^ t := sum_le_sum fun t _ ↦ by
          rw [show 1 + (t + 1 + 1) = t + 3 by ring]
          exact historyJoinTerm_add_three_le hL t
      _ = 1 / 4 * ∑ t ∈ range k, (1 / 2 : ℝ) ^ t := by rw [mul_sum]
      _ ≤ 1 / 4 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hs : √(2 : ℝ) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [h₁, h₂]
  linarith

/-- **The sum over the operations in `eq:history-induction`** without the factor `ε_j` (Core, the
proof of `prop:history-regular`), with the depths `N(n)` and `h(n) = n - N(n)`:
`∑_n L^{-16 max {h(n)-j-2, 0}} (1 + (h(n)-j)^{1/2}) / (2 N(n)²)` over all the orders `n < k` with
`h(n) > j`.  The Core sums over the orders of the operations of a formation only; this sum is at
least that one. -/
def historyJoinSum (L : ℕ) (N : ℕ → ℕ) (j k : ℕ) : ℝ :=
  ∑ n ∈ (range k).filter (fun n ↦ j < n - N n),
    historyJoinTerm L (n - N n - j) / (2 * (N n : ℝ) ^ 2)

/-- **The sum over the operations is at most `5`** (Core, the proof of `prop:history-regular`):
the orders `n` with one value `h₀` of `h(n) = n - N(n)` have distinct depths, so that
`∑ 1/(2 N(n)²) ≤ ∑_{N ≥ 1} 1/(2 N²) ≤ 1` over them, and
`∑_{s ≥ 1} L^{-16 max {s-2, 0}} (1 + s^{1/2}) ≤ 5` (`sum_Icc_historyJoinTerm_le`), for `L ≥ 2`.
The map `n ↦ (h(n) - j, N(n))` is injective on the orders with `h(n) > j`. -/
theorem historyJoinSum_le {L : ℕ} (hL : 2 ≤ L) (N : ℕ → ℕ) (j k : ℕ) :
    historyJoinSum L N j k ≤ 5 := by
  set S := (range k).filter (fun n ↦ j < n - N n)
  let f : ℕ → ℕ × ℕ := fun n ↦ (n - N n - j, N n)
  have hinj : Set.InjOn f S := by
    intro n hn n' hn' h
    simp only [S, coe_filter, Set.mem_ofPred_eq, f, Prod.mk.injEq] at hn hn' h
    omega
  have himage : S.image f ⊆ Icc 1 k ×ˢ range (k + 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hp
    simp only [S, mem_filter, mem_range] at hn
    simp only [f, mem_product, mem_Icc, mem_range]
    omega
  have hg (p : ℕ × ℕ) : 0 ≤ historyJoinTerm L p.1 / (2 * (p.2 : ℝ) ^ 2) :=
    div_nonneg (historyJoinTerm_nonneg _ _) (by positivity)
  -- `∑_{N ≤ k} 1/(2 N²) ≤ 1`, the term `N = 0` being `0`
  have hN : ∑ n ∈ range (k + 1), (1 / (2 * (n : ℝ) ^ 2)) ≤ 1 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (k + 1)
    rw [← Ico_succ_left_eq_Ioo] at h
    simp only [Nat.cast_zero, zero_add, div_one] at h
    calc 1 / (2 * ((0 : ℕ) : ℝ) ^ 2) + ∑ n ∈ Ico (0 + 1) (k + 1), 1 / (2 * (n : ℝ) ^ 2)
        = 1 / 2 * ∑ n ∈ Ico 1 (k + 1), ((n : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]
          simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, div_zero, zero_add]
          refine sum_congr rfl fun n _ ↦ ?_
          rw [one_div, mul_inv, one_div]
      _ ≤ 1 / 2 * 2 := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 1 := by norm_num
  calc historyJoinSum L N j k
      = ∑ p ∈ S.image f, historyJoinTerm L p.1 / (2 * (p.2 : ℝ) ^ 2) := by
        rw [sum_image hinj]
        rfl
    _ ≤ ∑ p ∈ Icc 1 k ×ˢ range (k + 1), historyJoinTerm L p.1 / (2 * (p.2 : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg himage fun p _ _ ↦ hg p
    _ = (∑ s ∈ Icc 1 k, historyJoinTerm L s) * ∑ n ∈ range (k + 1), 1 / (2 * (n : ℝ) ^ 2) := by
        rw [sum_product, sum_mul_sum]
        refine sum_congr rfl fun s _ ↦ sum_congr rfl fun n _ ↦ ?_
        rw [mul_one_div]
    _ ≤ 5 * 1 := mul_le_mul (sum_Icc_historyJoinTerm_le hL k) hN
        (sum_nonneg fun n _ ↦ by positivity) (by norm_num)
    _ = 5 := mul_one 5

/-- The sum over the operations is nonnegative. -/
theorem historyJoinSum_nonneg (L : ℕ) (N : ℕ → ℕ) (j k : ℕ) : 0 ≤ historyJoinSum L N j k :=
  sum_nonneg fun _ _ ↦ div_nonneg (historyJoinTerm_nonneg _ _) (by positivity)

/-- The sum over the operations grows with the last order. -/
theorem historyJoinSum_mono (L : ℕ) (N : ℕ → ℕ) (j : ℕ) : Monotone (historyJoinSum L N j) :=
  fun _ _ hk ↦ sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (range_subset_range.2 hk))
    fun _ _ _ ↦ div_nonneg (historyJoinTerm_nonneg _ _) (by positivity)

/-- **An operation of the order `k` adds its term to the sum over the operations** (Core, the
proof of `prop:history-regular`(ii), `lem:join-plaquettes`): the sum up to `k + 1` is that up to
`k` and, if `h(k) = k - N(k) > j`, the term `L^{-16 max {h(k)-j-2, 0}} (1 + (h(k)-j)^{1/2}) /
(2 N(k)²)`. -/
theorem historyJoinSum_succ (L : ℕ) (N : ℕ → ℕ) (j k : ℕ) :
    historyJoinSum L N j (k + 1) = historyJoinSum L N j k +
      if j < k - N k then historyJoinTerm L (k - N k - j) / (2 * (N k : ℝ) ^ 2) else 0 := by
  rw [historyJoinSum, historyJoinSum, range_add_one, filter_insert]
  split_ifs
  · rw [sum_insert (by simp), add_comm]
  · rw [add_zero]

/-- **The increment of `lem:join-plaquettes` is at most the term of its order** (Core, the proof of
`prop:history-regular`(ii): "which `lem:cascade-factor`(i) and the third condition of
`eq:join-room` bound by the term of the order `n`"): for `c ≤ √2` (in the Core `c = 1 + β₀`), a
depth `N ≥ 1` and `A ≥ 0`,

`A c (s + N)^{1/2} / (4 N^{5/2}) ≤ A (1 + s^{1/2}) / (2 N²)`,

as `c (s + N)^{1/2} ≤ (2 (s + N))^{1/2} ≤ 2 N^{1/2} (1 + s^{1/2})`.  With
`A = L^{-16 max {s-2, 0}}` the right side is `historyJoinTerm L s / (2 N²)`. -/
theorem mul_mul_sqrt_div_le_mul_one_add_sqrt_div {c : ℝ} (hc : c ≤ √2) {s N : ℕ} (hN : 1 ≤ N)
    {A : ℝ} (hA : 0 ≤ A) :
    A * (c * √((s + N : ℕ) : ℝ)) / (4 * (N : ℝ) ^ ((5 : ℝ) / 2)) ≤
      A * (1 + √(s : ℝ)) / (2 * (N : ℝ) ^ 2) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hP : (N : ℝ) ^ ((5 : ℝ) / 2) = (N : ℝ) ^ 2 * √(N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    norm_num
  -- `c (s + N)^{1/2} ≤ 2 N^{1/2} (1 + s^{1/2})`
  have hkey : c * √((s + N : ℕ) : ℝ) ≤ 2 * √(N : ℝ) * (1 + √(s : ℝ)) := by
    have hs0 : 0 ≤ √(s : ℝ) := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by linarith)
    have h₂ : √(s : ℝ) ^ 2 = s := Real.sq_sqrt (Nat.cast_nonneg _)
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hs0 hs0) (by linarith : (0 : ℝ) ≤ N - 1),
      mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ N)]
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
  calc A * (c * √((s + N : ℕ) : ℝ)) * (2 * (N : ℝ) ^ 2)
      ≤ A * (2 * √(N : ℝ) * (1 + √(s : ℝ))) * (2 * (N : ℝ) ^ 2) := by gcongr
    _ = A * (1 + √(s : ℝ)) * (4 * ((N : ℝ) ^ 2 * √(N : ℝ))) := by ring

end WilsonLoop

end CoreLean
