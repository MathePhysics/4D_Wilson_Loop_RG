module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecificLimits.ChooseGeometric
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Cast

/-!
# Restored births with the reserved history exponential — Supplement `prop:two-run-loop-step`

In the proof of Supplement `prop:two-run-loop-step` a seed integrated at the order `n` may restore
a birth `k` earlier than the retained ones. The bound `eq:attached-distance` for the restored
family costs `∑ i ∈ Icc k n, U k i`, where `U k i = f i + (1 + i - k) w` and
`f i = b ^ (i - l) + ∑ j ∈ Icc l i, b ^ (i - j) (v j + w)`, with `b = exp (-1/2)`. An extra history
exponential `exp (-(n - k))`, reserved in `eq:seed-variation`, pays for it: the product is at most
`C f n`, with `C` independent of the interval `[l, n]`. This file proves that bound, summed over all
births `k ∈ [l, n]`, which also bounds the maximum over `k` in the estimate of the regular
production. The initial summand `exp (-(n - l))` is the reserved factor of the histories which
begin before `l`.

## Main statements

* `pow_sub_mul_le_of_eq_pow_add_sum`: `b ^ (n - i) * f i ≤ f n`, the bound
  `f j ≤ exp ((i - j) / 2) f i` of the Supplement.
* `pow_sub_mul_sum_restored_le`: the cost of one restored birth.
* `sum_restored_le`: the sum over the births, for a history rate `d < b`, with an explicit constant.
* `exists_sum_restored_le`: the same for `d = b ^ 2`, with the constant chosen first.
* `exists_exp_restored_le`: the two displays of the Supplement, at one birth and with
  exponentials.

## Implementation notes

The sequence `f` is given by its defining equality: an upper bound would not suffice, since the
estimate compares `f` at earlier orders with `f n`. The step for one birth uses only the
comparison of `f i` with a number `F ≥ w`. The rates are `b = exp (-1/2)` for `f` and `d = exp (-1)`
for the history; only `d < b` matters.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `prop:two-run-loop-step`,
`eq:attached-distance`, `eq:seed-variation`.
-/

public section

open Finset

section Sequence

variable {b w : ℝ} {l n : ℕ} {v f : ℕ → ℝ}

/-- The sums `f` of Supplement `prop:two-run-loop-step` lose at most a factor `b` per order:
`b ^ (n - i) * f i ≤ f n` for `l ≤ i ≤ n`. -/
theorem pow_sub_mul_le_of_eq_pow_add_sum (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hv : ∀ i ∈ Icc l n, 0 ≤ v i)
    (hf : ∀ i ∈ Icc l n, f i = b ^ (i - l) + ∑ j ∈ Icc l i, b ^ (i - j) * (v j + w))
    {i : ℕ} (hi : i ∈ Icc l n) : b ^ (n - i) * f i ≤ f n := by
  obtain ⟨hli, hin⟩ := mem_Icc.mp hi
  rw [hf i hi, hf n (right_mem_Icc.mpr (hli.trans hin)), mul_add, ← pow_add, mul_sum,
    show n - i + (i - l) = n - l by omega]
  gcongr
  calc
    _ = ∑ j ∈ Icc l i, b ^ (n - j) * (v j + w) := sum_congr rfl fun j hj ↦ by
      have := (mem_Icc.mp hj).2
      rw [← mul_assoc, ← pow_add, show n - i + (i - j) = n - j by omega]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hin) fun j hj _ ↦
      mul_nonneg (pow_nonneg hb _) (add_nonneg (hv j hj) hw)

/-- The initial summand of the sums `f` of Supplement `prop:two-run-loop-step`, together with the
last one: `b ^ (n - l) + w ≤ f n`. -/
theorem pow_sub_add_le_of_eq_pow_add_sum (hb : 0 ≤ b) (hw : 0 ≤ w) (hln : l ≤ n)
    (hv : ∀ i ∈ Icc l n, 0 ≤ v i)
    (hf : ∀ i ∈ Icc l n, f i = b ^ (i - l) + ∑ j ∈ Icc l i, b ^ (i - j) * (v j + w)) :
    b ^ (n - l) + w ≤ f n := by
  have hn : n ∈ Icc l n := right_mem_Icc.mpr hln
  rw [hf n hn]
  gcongr
  calc
    w ≤ b ^ (n - n) * (v n + w) := by simpa using hv n hn
    _ ≤ _ := single_le_sum (f := fun j ↦ b ^ (n - j) * (v j + w))
      (fun j hj ↦ mul_nonneg (pow_nonneg hb _) (add_nonneg (hv j hj) hw)) hn

end Sequence

/-- One restored birth `k` in the proof of Supplement `prop:two-run-loop-step`: if
`b ^ (n - i) * f i ≤ F` for `k ≤ i ≤ n` and `w ≤ F`, then the history factor `d ^ (n - k)` times the
cost `∑ i ∈ Icc k n, (f i + (1 + i - k) w)` is at most `(h + 1) (h + 2) (d / b) ^ h F`,
with `h = n - k`. -/
theorem pow_sub_mul_sum_restored_le {b d w F : ℝ} {k n : ℕ} {f : ℕ → ℝ} (hb : 0 < b)
    (hb₁ : b ≤ 1) (hd : 0 ≤ d) (hw : 0 ≤ w) (hwF : w ≤ F) (hkn : k ≤ n)
    (hf : ∀ i ∈ Icc k n, b ^ (n - i) * f i ≤ F) :
    d ^ (n - k) * ∑ i ∈ Icc k n, (f i + (1 + ((i - k : ℕ) : ℝ)) * w) ≤
      (((n - k : ℕ) : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 2) * (d / b) ^ (n - k) * F := by
  have hF : 0 ≤ F := hw.trans hwF
  have hterm (i : ℕ) (hi : i ∈ Icc k n) : b ^ (n - k) * (f i + (1 + ((i - k : ℕ) : ℝ)) * w) ≤
      (((n - k : ℕ) : ℝ) + 2) * F := by
    obtain ⟨hki, hin⟩ := mem_Icc.mp hi
    have hfi : b ^ (n - k) * f i ≤ F := calc
      _ = b ^ (i - k) * (b ^ (n - i) * f i) := by
        rw [← mul_assoc, ← pow_add, show i - k + (n - i) = n - k by omega]
      _ ≤ b ^ (i - k) * F := by grw [hf i hi]
      _ ≤ F := mul_le_of_le_one_left hF (pow_le_one₀ hb.le hb₁)
    have hgrowth : b ^ (n - k) * ((1 + ((i - k : ℕ) : ℝ)) * w) ≤ (1 + ((n - k : ℕ) : ℝ)) * F := calc
      _ ≤ (1 + ((i - k : ℕ) : ℝ)) * w :=
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ hb.le hb₁)
      _ ≤ _ := by gcongr
    linarith
  calc
    _ = (d / b) ^ (n - k) * ∑ i ∈ Icc k n, b ^ (n - k) * (f i + (1 + ((i - k : ℕ) : ℝ)) * w) := by
      rw [← mul_sum, ← mul_assoc, ← mul_pow, div_mul_cancel₀ d hb.ne']
    _ ≤ (d / b) ^ (n - k) * ∑ _i ∈ Icc k n, (((n - k : ℕ) : ℝ) + 2) * F :=
      mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ = _ := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.sub_add_comm hkn]
      push_cast
      ring

/-- Restored births in the proof of Supplement `prop:two-run-loop-step`, for any history rate
`d < b` and with an explicit constant. The initial factor `d ^ (n - l)` belongs to the histories
which begin before `l`; the sum over the births `k ∈ [l, n]` carries no factor depending on
the length of the interval. -/
theorem sum_restored_le {b d w : ℝ} {l n : ℕ} {v f : ℕ → ℝ} (hb₁ : b ≤ 1) (hd : 0 ≤ d)
    (hdb : d < b) (hw : 0 ≤ w) (hln : l ≤ n) (hv : ∀ i ∈ Icc l n, 0 ≤ v i)
    (hf : ∀ i ∈ Icc l n, f i = b ^ (i - l) + ∑ j ∈ Icc l i, b ^ (i - j) * (v j + w)) :
    d ^ (n - l) +
        ∑ k ∈ Icc l n, d ^ (n - k) * ∑ i ∈ Icc k n, (f i + (1 + ((i - k : ℕ) : ℝ)) * w) ≤
      (1 + 2 / (1 - d / b) ^ 3) * f n := by
  have hb : 0 < b := hd.trans_lt hdb
  have hend := pow_sub_add_le_of_eq_pow_add_sum hb.le hw hln hv hf
  have hwf : w ≤ f n := (le_add_of_nonneg_left (by positivity)).trans hend
  have hfn : 0 ≤ f n := hw.trans hwf
  have hinit : d ^ (n - l) ≤ f n :=
    (pow_le_pow_left₀ hd hdb.le _).trans ((le_add_of_nonneg_right hw).trans hend)
  have hchoose (h : ℕ) : ((h : ℝ) + 1) * (h + 2) = 2 * ((h + 2).choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    push_cast
    ring
  have hsum : ∑ k ∈ Icc l n, d ^ (n - k) * ∑ i ∈ Icc k n, (f i + (1 + ((i - k : ℕ) : ℝ)) * w) ≤
      2 / (1 - d / b) ^ 3 * f n := calc
    _ ≤ ∑ k ∈ Icc l n, 2 * f n * (((n - k + 2).choose 2 : ℝ) * (d / b) ^ (n - k)) := by
      refine sum_le_sum fun k hk ↦ ?_
      obtain ⟨hlk, hkn⟩ := mem_Icc.mp hk
      refine (pow_sub_mul_sum_restored_le hb hb₁ hd hw hwf hkn fun i hi ↦
        pow_sub_mul_le_of_eq_pow_add_sum hb.le hw hv hf (Icc_subset_Icc_left hlk hi)).trans_eq ?_
      rw [hchoose]
      ring
    _ ≤ 2 * f n * (1 / (1 - d / b) ^ (2 + 1)) := by
      rw [← mul_sum]
      gcongr
      exact sum_choose_mul_pow_sub_le 2 (fun k hk ↦ (mem_Icc.mp hk).2) (by positivity)
        ((div_lt_one hb).mpr hdb)
    _ = _ := by ring
  linarith

/-- Restored births in the proof of Supplement `prop:two-run-loop-step`, with the history rate
`b ^ 2` (`b = exp (-1/2)` in the Supplement): one constant, chosen before the interval `[l, n]` and
the sequences, bounds the sum over all births. -/
theorem exists_sum_restored_le (b : ℝ) (hb : 0 < b) (hb₁ : b < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (l n : ℕ) (v : ℕ → ℝ) (w : ℝ), l ≤ n → 0 ≤ w →
    (∀ i ∈ Icc l n, 0 ≤ v i) →
    ∀ f : ℕ → ℝ, (∀ i ∈ Icc l n, f i = b ^ (i - l) +
      ∑ j ∈ Icc l i, b ^ (i - j) * (v j + w)) →
    (b ^ 2) ^ (n - l) +
      (∑ k ∈ Icc l n, (b ^ 2) ^ (n - k) *
        ∑ i ∈ Icc k n, (f i + (1 + ((i - k : ℕ) : ℝ)) * w)) ≤ C * f n := by
  have hbb : b ^ 2 < b := pow_lt_self_of_lt_one₀ hb hb₁ one_lt_two
  have : 0 < 1 - b ^ 2 / b := sub_pos.mpr ((div_lt_one hb).mpr hbb)
  exact ⟨_, by positivity, fun _l _n _v _w hln hw hv _f hf ↦
    sum_restored_le hb₁.le (sq_nonneg b) hbb hw hln hv hf⟩

/-- The two displays of the proof of Supplement `prop:two-run-loop-step` which use the reserved
history exponential: for every birth `k ∈ [l, n]`,
`exp (-(n - l)) + exp (-(n - k)) ∑ i ∈ Icc k n, U k i ≤ C f n` with `U k i = f i + (1 + i - k) w`.
Without the first summand it is the bound of a restored birth `b' ≥ l`; the first summand alone
is that of a birth before `l`; at the maximal `k` it is the bound of the regular production. -/
theorem exists_exp_restored_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (l n : ℕ) (v : ℕ → ℝ) (w : ℝ), 0 ≤ w → (∀ i ∈ Icc l n, 0 ≤ v i) →
    ∀ f : ℕ → ℝ, (∀ i ∈ Icc l n, f i = Real.exp (-((i : ℝ) - l) / 2) +
      ∑ j ∈ Icc l i, Real.exp (-((i : ℝ) - j) / 2) * (v j + w)) →
    ∀ k ∈ Icc l n, Real.exp (-((n : ℝ) - l)) +
      Real.exp (-((n : ℝ) - k)) * ∑ i ∈ Icc k n, (f i + (1 + (i : ℝ) - k) * w) ≤ C * f n := by
  have hexp {i j : ℕ} (hji : j ≤ i) :
      Real.exp (-((i : ℝ) - j) / 2) = Real.exp (-1 / 2) ^ (i - j) := by
    rw [← Real.exp_nat_mul, Nat.cast_sub hji]
    ring_nf
  have hexp_sq {i j : ℕ} (hji : j ≤ i) :
      Real.exp (-((i : ℝ) - j)) = (Real.exp (-1 / 2) ^ 2) ^ (i - j) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_sub hji]
    push_cast
    ring_nf
  obtain ⟨C, hC, h⟩ := exists_sum_restored_le (Real.exp (-1 / 2)) (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C, hC, fun l n v w hw hv f hf k hk ↦ ?_⟩
  obtain ⟨hlk, hkn⟩ := mem_Icc.mp hk
  have hln := hlk.trans hkn
  have hf' (i : ℕ) (hi : i ∈ Icc l n) : f i = Real.exp (-1 / 2) ^ (i - l) +
      ∑ j ∈ Icc l i, Real.exp (-1 / 2) ^ (i - j) * (v j + w) := by
    rw [hf i hi, hexp (mem_Icc.mp hi).1]
    exact congrArg _ (sum_congr rfl fun j hj ↦ by rw [hexp (mem_Icc.mp hj).2])
  have hf₀ (i : ℕ) (hi : i ∈ Icc l n) : 0 ≤ f i := by
    rw [hf i hi]
    exact add_nonneg (Real.exp_nonneg _) (sum_nonneg fun j hj ↦ mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (hv j (Icc_subset_Icc_right (mem_Icc.mp hi).2 hj)) hw))
  calc
    _ = (Real.exp (-1 / 2) ^ 2) ^ (n - l) + (Real.exp (-1 / 2) ^ 2) ^ (n - k) *
        ∑ i ∈ Icc k n, (f i + (1 + ((i - k : ℕ) : ℝ)) * w) := by
      rw [hexp_sq hln, hexp_sq hkn]
      congr 2
      exact sum_congr rfl fun i hi ↦ by rw [Nat.cast_sub (mem_Icc.mp hi).1, add_sub_assoc]
    _ ≤ _ := by
      gcongr
      refine single_le_sum (f := fun k ↦ (Real.exp (-1 / 2) ^ 2) ^ (n - k) *
        ∑ i ∈ Icc k n, (f i + (1 + ((i - k : ℕ) : ℝ)) * w)) (fun m hm ↦ ?_) hk
      exact mul_nonneg (by positivity) (sum_nonneg fun i hi ↦
        add_nonneg (hf₀ i (Icc_subset_Icc_left (mem_Icc.mp hm).1 hi)) (by positivity))
    _ ≤ C * f n := h l n v w hln hw hv f hf'
