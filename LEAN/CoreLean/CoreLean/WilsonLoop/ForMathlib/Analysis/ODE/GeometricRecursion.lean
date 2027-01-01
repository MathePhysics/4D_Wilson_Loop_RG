module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric bounds for recursions with memory

## Main statements

* `le_add_geometric_of_sum_le` propagates a constant plus a geometric error when the
  exponentially weighted row sums of a triangular kernel are small.
* `le_two_mul_add_geometric_of_recursion` treats a bounded recent part and a geometric tail.
* `Finset.sum_div_pow_le_of_geometric_tail` bounds such a row, weighted by inverse powers.
* `Finset.forall_le_mul_of_forall_lt_mul` tests a proposed bound at a maximizer of a ratio.
* `le_two_mul_of_weighted_recursion` allows feedback from the current index.

## Implementation notes

These are finite interval counterparts of the one-step estimates in
`Mathlib/Analysis/ODE/DiscreteGronwall.lean`. The maximum principle also fits beside
`Finset.exists_max_image` in `Mathlib/Data/Finset/Max.lean`. We use ordinary natural powers
and truncated subtraction, so a geometric majorant stays constant before its starting index.

## References

Supplement, `lem:two-run-recursion`, `lem:loop-recursion` and `lem:young-constants`.
-/

public section

open Finset Real

/-- A strict improvement of every larger weighted bound implies the proposed bound.
This is the finite maximum argument in Supplement `lem:loop-recursion` and
`lem:young-constants`, including the case of an empty index set. -/
theorem Finset.forall_le_mul_of_forall_lt_mul {ι : Type*} {s : Finset ι} {x m : ι → ℝ} {C : ℝ}
    (hm : ∀ i ∈ s, 0 < m i)
    (h : ∀ M > C, (∀ i ∈ s, x i ≤ M * m i) → ∀ i ∈ s, x i < M * m i) :
    ∀ i ∈ s, x i ≤ C * m i := by
  intro i hi
  obtain ⟨j, hj, hmax⟩ := exists_max_image s (fun k ↦ x k / m k) ⟨i, hi⟩
  apply (div_le_iff₀ (hm i hi)).mp
  refine (hmax i hi).trans (le_of_not_gt fun hC ↦ ?_)
  have hle k hk := (div_le_iff₀ (hm k hk)).mp (hmax k hk)
  exact (h _ hC hle j hj).ne (div_mul_cancel₀ _ (hm j hj).ne').symm

/-- A geometric majorant in the lag, summed using Supplement `lem:two-run-recursion`. -/
private theorem sum_le_of_lag {s : Finset ℕ} {n : ℕ} {f : ℕ → ℝ} {C r : ℝ}
    (hs : ∀ i ∈ s, i ≤ n) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₁ : r < 1)
    (hf : ∀ i ∈ s, f i ≤ C * r ^ (n - i)) :
    ∑ i ∈ s, f i ≤ C * (1 - r)⁻¹ := by
  calc
    _ ≤ ∑ i ∈ Ico 0 (n + 1), C * r ^ i := by
      refine sum_le_sum_of_injOn (fun i ↦ n - i) ?_ ?_ hf (fun _ _ _ ↦ by positivity)
      · intro i hi j hj hij
        have := hs i hi
        have := hs j hj
        dsimp at hij
        omega
      · intro i hi
        obtain ⟨j, -, rfl⟩ := mem_image.mp hi
        exact mem_Ico.mpr ⟨Nat.zero_le _, Nat.lt_succ_of_le (Nat.sub_le n j)⟩
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (by simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hr hr₁) hC

/-- Geometric decay of the initial error in Supplement `lem:two-run-recursion` and
`lem:young-constants`. Only the row sums after weighting by the inverse decay are needed.
The recurrence is required only up to the order under consideration. -/
theorem le_add_geometric_of_sum_le {n₀ N : ℕ} {e : ℕ → ℝ} {k : ℕ → ℕ → ℝ}
    {r A B c : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : c ≤ 1)
    (h₀ : ∀ i ≤ n₀, e i ≤ B)
    (hk : ∀ n ∈ Ico n₀ N, ∀ j ≤ n, 0 ≤ k n j)
    (hrow : ∀ n ∈ Ico n₀ N,
      ∑ j ∈ range (n + 1), k n j / r ^ (n + 1 - j) ≤ c)
    (hrec : ∀ n ∈ Ico n₀ N,
      e (n + 1) ≤ (∑ j ∈ range (n + 1), k n j * e j) + (1 - c) * A) :
    e N ≤ A + B * r ^ (N - n₀) := by
  suffices ∀ i ≤ N, e i ≤ A + B * r ^ (i - n₀) from this N le_rfl
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hi₀ : i ≤ n₀
    · rw [Nat.sub_eq_zero_of_le hi₀, pow_zero, mul_one]
      exact (h₀ i hi₀).trans (le_add_of_nonneg_left hA)
    obtain _ | n := i
    · omega
    have hn : n ∈ Ico n₀ N := mem_Ico.mpr ⟨by omega, hi⟩
    let M := A + B * r ^ (n + 1 - n₀)
    have hM : 0 ≤ M := by unfold M; positivity
    have hterm (j : ℕ) (hj : j ≤ n) : e j * r ^ (n + 1 - j) ≤ M := by
      have hprev := ih j (by omega) (by omega)
      refine (mul_le_mul_of_nonneg_right hprev (by positivity)).trans ?_
      rw [add_mul, mul_assoc B, ← pow_add]
      exact add_le_add (mul_le_of_le_one_right hA (pow_le_one₀ hr.le hr₁))
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁ (by omega)) hB)
    apply (hrec n hn).trans
    calc
      _ ≤ (∑ j ∈ range (n + 1), k n j / r ^ (n + 1 - j) * M) + (1 - c) * A := by
        refine add_le_add_left (sum_le_sum fun j hj ↦ ?_) _
        have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm j hj') (hk n hn j hj')
      _ ≤ c * M + (1 - c) * A := by
        rw [← sum_mul]
        gcongr
        exact hrow n hn
      _ ≤ M := by
        have hAM : A ≤ M := le_add_of_nonneg_right (by positivity)
        linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hAM)]

/-- A row with a bounded recent part and a geometric tail, summed against the inverse powers of
a weight `r` which decays more slowly than the tail. The last `m + 1` entries are at most one and
the older entries are at most `2 * q ^ (n - j)`. No lower bound on the entries is needed.

This is the splitting of the weighted sum in the proof of Supplement `lem:two-run-recursion`. It
also bounds the number `B_p` in the proof of Supplement `lem:young-constants`, with `r = t`. -/
theorem Finset.sum_div_pow_le_of_geometric_tail {n m : ℕ} {θ : ℕ → ℝ} {q r : ℝ}
    (hq : 0 ≤ q) (hqr : q < r) (hr : r ≤ 1)
    (hnear : ∀ j ≤ n, n < j + m + 1 → θ j ≤ 1)
    (hfar : ∀ j, j + m + 1 ≤ n → θ j ≤ 2 * q ^ (n - j)) :
    ∑ j ∈ range (n + 1), θ j / r ^ (n + 1 - j) ≤
      (m + 1 : ℝ) / r ^ (m + 1) + 2 / (r - q) := by
  have hr₀ : 0 < r := hq.trans_lt hqr
  rw [← sum_filter_add_sum_filter_not _ (fun j ↦ n < j + m + 1)]
  apply add_le_add
  · have hcard : ((range (n + 1)).filter (fun j ↦ n < j + m + 1)).card ≤ m + 1 := by
      have hsub : (range (n + 1)).filter (fun j ↦ n < j + m + 1) ⊆ Icc (n - m) n := by
        intro j hj
        simp only [mem_filter, mem_range, mem_Icc] at hj ⊢
        omega
      refine (card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
    refine (sum_le_card_nsmul _ _ (1 / r ^ (m + 1)) fun j hj ↦ ?_).trans ?_
    · obtain ⟨hj', hjn⟩ := mem_filter.mp hj
      exact div_le_div₀ zero_le_one (hnear j (Nat.le_of_lt_succ (mem_range.mp hj')) hjn)
        (by positivity) (pow_le_pow_of_le_one hr₀.le hr (by omega))
    · rw [nsmul_eq_mul, mul_one_div]
      gcongr
      exact_mod_cast hcard
  · have hsum : 2 / (r - q) = 2 / r * (1 - q / r)⁻¹ := by
      rw [one_sub_div hr₀.ne', inv_div, div_mul_div_cancel₀ hr₀.ne']
    rw [hsum]
    refine sum_le_of_lag (n := n) (fun j hj ↦ Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp hj).1)) (by positivity) (by positivity)
      ((div_lt_one hr₀).mpr hqr) fun j hj ↦ ?_
    have hjn := le_of_not_gt (mem_filter.mp hj).2
    rw [Nat.succ_sub (by omega : j ≤ n), pow_succ', div_pow, div_mul_div_comm]
    exact div_le_div_of_nonneg_right (hfar j hjn) (by positivity)

/-- The weighted row estimate of Supplement `lem:two-run-recursion`. The last `Nt + 1`
entries are at most one and the older entries decay at least as fast as `ρ ^ 2`. -/
private theorem sum_div_pow_le {n Nt : ℕ} {θ : ℕ → ℝ} {μ ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hμ : ρ ≤ μ) (hμ₁ : μ ≤ 1)
    (hμ₀ : 0 < μ) (hpow : 1 / 2 ≤ μ ^ (Nt + 2))
    (hnear : ∀ j ≤ n, n < j + Nt + 1 → θ j ≤ 1)
    (hfar : ∀ j, j + Nt + 1 ≤ n → θ j ≤ 2 * (ρ ^ 2) ^ (n - j)) :
    ∑ j ∈ range (n + 1), θ j / μ ^ (n + 1 - j) ≤
      2 * (Nt + 1 : ℝ) + 4 * (1 - ρ)⁻¹ := by
  have hlower (k : ℕ) (hk : k ≤ Nt + 2) : 1 / 2 ≤ μ ^ k :=
    hpow.trans (pow_le_pow_of_le_one hμ₀.le hμ₁ hk)
  have hhalf : 1 / 2 ≤ μ := by simpa using hlower 1 (by omega)
  have hρ' : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hgap : (1 - ρ) / 2 ≤ μ - ρ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hμ hρ, mul_le_mul_of_nonneg_right hhalf hρ'.le]
  refine (sum_div_pow_le_of_geometric_tail (sq_nonneg ρ) (by linarith only [hgap, hρ'])
    hμ₁ hnear hfar).trans (add_le_add ?_ ?_)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (hlower (Nt + 1) (by omega))
      (by positivity : (0 : ℝ) ≤ 2 * (Nt + 1))]
  · calc
      _ ≤ 2 / ((1 - ρ) / 2) := by gcongr
      _ = _ := by field_simp; norm_num

/-- Supplement `lem:two-run-recursion` for real sequences. The bound holds for all `n`,
including the initial interval. We drop `n₀ ≥ 1` and `0 ≤ e j`, retaining `0 ≤ E₀` which
follows in the source from `0 ≤ e 0 ≤ 2 * E₀`. We need the recursion and the bounds on the
weights only up to the chosen horizon `N`. Recent weights need only be at most one.

The depth `Nt` is arbitrary, `S'` can be any upper bound on the displayed sum, and `c` can
be any nonnegative factor. With `c = exp (-2 * κ)` and `S' = twoRunSum L ᾱ₀`, the estimate
`WLConstantConditions.exp_mul_twoRunSum_ᾱ₀_le` in `Proof/ConstantConditions.lean` is
exactly the hypothesis `hsmall`. -/
theorem le_two_mul_add_geometric_of_recursion {L Nt n₀ N : ℕ} {βd c E₀ s S' μ : ℝ}
    {e : ℕ → ℝ} {θ : ℕ → ℕ → ℝ} (hL : 2 ≤ L) (hβ : 0 < βd) (hE : 0 ≤ E₀)
    (hs : 0 ≤ s) (hc : 0 ≤ c) (hθ : ∀ n ∈ Ico n₀ N, ∀ j ≤ n, 0 ≤ θ n j)
    (hθ₁ : ∀ n ∈ Ico n₀ N, ∀ j ≤ n, n < j + Nt + 1 → θ n j ≤ 1)
    (hθ₂ : ∀ n ∈ Ico n₀ N, ∀ j ≤ n, j + Nt + 1 ≤ n →
      θ n j ≤ 2 * (L : ℝ) ^ (-βd * (n - j : ℝ)))
    (hμ : μ = max ((L : ℝ) ^ (-βd / 2)) ((2 : ℝ) ^ (-1 / ((Nt : ℝ) + 2))))
    (hS : 2 * (Nt + 1 : ℝ) + 4 * (1 - (L : ℝ) ^ (-βd / 2))⁻¹ ≤ S')
    (hsmall : c * S' ≤ 1 / 2) (h₀ : ∀ j ≤ n₀, e j ≤ 2 * E₀)
    (hrec : ∀ n ∈ Ico n₀ N, e (n + 1) ≤ c * ∑ j ∈ range (n + 1), θ n j * e j + s) :
    e N ≤ 2 * s + 16 * (1 - (L : ℝ) ^ (-βd))⁻¹ * E₀ * μ ^ (N - n₀) := by
  have hL₁ : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hL₀ := zero_lt_one.trans hL₁
  have hρ := rpow_lt_one_of_one_lt_of_neg hL₁ (show -βd / 2 < 0 by linarith)
  have hμ₀ : 0 < μ := by rw [hμ]; positivity
  have hμ₁ : μ ≤ 1 := by
    rw [hμ]
    exact max_le hρ.le (rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
  have hpow : 1 / 2 ≤ μ ^ (Nt + 2) := by
    rw [hμ]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_add, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by positivity), rpow_neg_one, one_div]
  have hK : 2 ≤ 16 * (1 - (L : ℝ) ^ (-βd))⁻¹ := by
    have hp := rpow_lt_one_of_one_lt_of_neg hL₁ (neg_lt_zero.mpr hβ)
    rw [← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr hp)]
    linarith [rpow_pos_of_pos hL₀ (-βd)]
  refine le_add_geometric_of_sum_le (k := fun i j ↦ c * θ i j)
    (n₀ := n₀) (c := 1 / 2) hμ₀ hμ₁ (by positivity) (by positivity) (by norm_num)
    (fun j hj ↦ (h₀ j hj).trans (mul_le_mul_of_nonneg_right hK hE))
    (fun i hi j hj ↦ mul_nonneg hc (hθ i hi j hj)) ?_ ?_
  · intro i hi
    simp only [mul_div_assoc, ← mul_sum]
    refine le_trans ?_ hsmall
    apply mul_le_mul_of_nonneg_left _ hc
    refine le_trans ?_ hS
    refine sum_div_pow_le (by positivity) hρ (hμ ▸ le_max_left _ _) hμ₁ hμ₀ hpow
      (hθ₁ i hi) ?_
    intro j hj
    have hji : j ≤ i := by omega
    rw [← rpow_mul_natCast hL₀.le, ← rpow_mul_natCast hL₀.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_sub hji]
    exact hθ₂ i hi j hji hj
  · intro i hi
    rw [show (1 - 1 / 2) * (2 * s) = s by ring]
    simpa only [mul_sum, mul_assoc] using hrec i hi

/-- The abstract half of Supplement `lem:loop-recursion`, from
`eq:two-run-loop-step`. The sum includes the current order. The coefficient may vary
with the order. At the initial order take it to be zero and include the individual
bound for `y l` in `q l`. -/
theorem le_two_mul_of_weighted_recursion {l N : ℕ} {y q ε : ℕ → ℝ} {C w a r : ℝ}
    (hC : 0 ≤ C) (hw : 0 ≤ w) (ha : 0 ≤ a) (har : a < r) (hr : r ≤ 1)
    (hε : ∀ n ∈ Icc l N, 0 ≤ ε n)
    (hsmall : ∀ n ∈ Icc l N, ε n / (1 - a / r) ≤ 1 / 4)
    (hq : ∀ n ∈ Icc l N, q n ≤ C * (w + r ^ (n - l)))
    (hrec : ∀ n ∈ Icc l N, y n ≤ q n + ε n * ∑ i ∈ Icc l n, a ^ (n - i) * (y i + q i)) :
    ∀ n ∈ Icc l N, y n ≤ 2 * C * (w + r ^ (n - l)) := by
  have hr₀ := ha.trans_lt har
  let W (i : ℕ) := w + r ^ (i - l)
  have hW (i : ℕ) : 0 < W i := by unfold W; positivity
  refine forall_le_mul_of_forall_lt_mul (fun i _ ↦ hW i) ?_
  intro M hM hy n hn
  have hM₀ : 0 < M := by linarith
  have hsum : ∑ i ∈ Icc l n, a ^ (n - i) * (y i + q i) ≤
      (2 * M * W n) * (1 - a / r)⁻¹ := by
    refine sum_le_of_lag (n := n) (fun i hi ↦ (mem_Icc.mp hi).2)
      (by have := hW n; positivity) (by positivity) ((div_lt_one hr₀).mpr har) ?_
    intro i hi
    obtain ⟨hli, hin⟩ := mem_Icc.mp hi
    have hi' := mem_Icc.mpr ⟨hli, hin.trans (mem_Icc.mp hn).2⟩
    have hq' : q i ≤ M * W i :=
      (hq i hi').trans (mul_le_mul_of_nonneg_right (by linarith) (hW i).le)
    have hWi : W i * r ^ (n - i) ≤ W n := by
      unfold W
      rw [add_mul, ← pow_add, show i - l + (n - i) = n - l by omega]
      exact add_le_add_left (mul_le_of_le_one_right hw (pow_le_one₀ hr₀.le hr)) _
    calc
      _ ≤ a ^ (n - i) * (2 * M * W i) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hy i hi', hq']
      _ = 2 * M * (W i * r ^ (n - i)) * (a / r) ^ (n - i) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := by gcongr
  apply (hrec n hn).trans_lt
  calc
    _ ≤ C * W n + ε n * (2 * M * W n * (1 - a / r)⁻¹) :=
      add_le_add (hq n hn) (mul_le_mul_of_nonneg_left hsum (hε n hn))
    _ = (C + ε n / (1 - a / r) * (2 * M)) * W n := by rw [div_eq_mul_inv]; ring
    _ < M * W n := by
      apply mul_lt_mul_of_pos_right _ (hW n)
      linarith only [hM, mul_le_mul_of_nonneg_right (hsmall n hn) (by positivity : 0 ≤ 2 * M)]
