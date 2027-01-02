module

public import CoreLean.WilsonLoop.Proof.ComparisonDecay
import CoreLean.WilsonLoop.Proof.StageDisplacement

/-!
# Propagation of the real discrepancy along a history — Supplement `sec:composition-comparisons`

The discrepancy `x` of the fields of two runs passes through at most `C (1 + H) (1 + N_*)` moves
of a retained history, where `H = O(K^α)` with `α < 1` and `N_*` is at most logarithmic in `K`.
Each move costs a fixed power of `K` and is available only while `x` lies in the small charts.
The total cost `exp (O((1 + H) (1 + N_*) log K)) = e^{o(K)}` is absorbed by the geometric rate
`L^{-α l}` at the least index `l` read, so every prefix of the history has error `e^{-c K}`.

## Main statements

* `add_sum_le_one_add_pow_mul_of_triangular`, `le_mul_one_add_pow_of_triangular`: the chain of
  estimates inside one move, each in terms of the preceding ones.
* `triangular_conditional`: the same chain when each estimate needs the preceding errors in their
  charts.
* `ComparisonScales.eventually_forall_propagation_le_exp`: the propagation through all moves.
* `ComparisonScales.eventually_rpow_neg_index_le_exp`: the geometric rate at the least index read.
* `ComparisonScales.eventually_forall_propagation_le_exp_of_triangular`: the three combined.
* `ComparisonScales.eventually_exp_mul_exponent_le_rpow`: the same count against `e^{-c θ K}` with
  the exponent `θ` of the interpolation distance, of order `log^{-2} (K + 2)`.

## Implementation notes

The estimates concern the scalar factors only. The inequalities for one move are assumed here
(expected from Supplement `eq:block-step`, `eq:cut-equal`, `eq:cut-projected` and
`eq:data-error`). The factors `C^{N + 5} (1 + R_n)^C` of the source enter as the power
`(K + 2)^B`, and the number of moves is allowed a full logarithm in place of `1 + N_*`. The
threshold for `K` precedes the choice of the history.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `sec:composition-comparisons`,
`sec:two-run-density-step` and the proof of `prop:two-run-density-step`.
-/

public section

open Filter Finset

namespace CoreLean.WilsonLoop

/-- The sum form of `le_mul_one_add_pow_of_triangular`: if each `y_i` is at most `A` times the sum
of `e` and the preceding terms, then `e + ∑_{j < i} y_j ≤ (1 + A)^i e`. -/
theorem add_sum_le_one_add_pow_mul_of_triangular {n : ℕ} {y : ℕ → ℝ} {A e : ℝ} (hA : 0 ≤ A)
    (h : ∀ i < n, y i ≤ A * (e + ∑ j ∈ range i, y j)) :
    ∀ i ≤ n, e + ∑ j ∈ range i, y j ≤ (1 + A) ^ i * e := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    calc e + ∑ j ∈ range (i + 1), y j = e + ∑ j ∈ range i, y j + y i := by
          rw [sum_range_succ, add_assoc]
      _ ≤ (1 + A) * (e + ∑ j ∈ range i, y j) := by linarith [h i hi]
      _ ≤ (1 + A) * ((1 + A) ^ i * e) := by gcongr; exact ih (by omega)
      _ = (1 + A) ^ (i + 1) * e := by ring

/-- The estimates inside one move in Supplement `sec:composition-comparisons`, where the errors
`b₃, Δ₃, b₂, Δ₂, b₁, Δ₁` are each bounded by `e` and the preceding ones: if
`y_i ≤ A (e + ∑_{j < i} y_j)` for `i < n`, then `y_i ≤ A (1 + A)^i e`. -/
theorem le_mul_one_add_pow_of_triangular {n : ℕ} {y : ℕ → ℝ} {A e : ℝ} (hA : 0 ≤ A)
    (h : ∀ i < n, y i ≤ A * (e + ∑ j ∈ range i, y j)) :
    ∀ i < n, y i ≤ A * (1 + A) ^ i * e := fun i hi ↦ by
  rw [mul_assoc]
  exact (h i hi).trans
    (mul_le_mul_of_nonneg_left (add_sum_le_one_add_pow_mul_of_triangular hA h i hi.le) hA)

/-- **Smallness inside one move** (Supplement `sec:composition-comparisons`): if the bound of each
`y_i` needs the preceding errors `y_j`, `j < i`, in a chart of radius `ρ`, and `A (1 + A)^n e ≤ ρ`,
then the bounds hold without this condition. This gives the hypothesis on the intermediate errors in
`ComparisonScales.eventually_forall_propagation_le_exp_of_triangular`. -/
theorem triangular_conditional {n : ℕ} {y : ℕ → ℝ} {A e ρ : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hρ : A * (1 + A) ^ n * e ≤ ρ)
    (h : ∀ i < n, (∀ j < i, y j ≤ ρ) → y i ≤ A * (e + ∑ j ∈ range i, y j)) :
    ∀ i < n, y i ≤ A * (e + ∑ j ∈ range i, y j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    refine fun hi ↦ h i hi fun j hj ↦ ?_
    have hj' := le_mul_one_add_pow_of_triangular hA (fun k hk ↦ ih k hk (hk.trans hi)) j hj
    refine (hj'.trans ?_).trans hρ
    gcongr
    exacts [le_add_of_nonneg_right hA, (hj.trans hi).le]

namespace ComparisonScales

variable (S : ComparisonScales)

/-- A bound `m ≤ B (1 + H) (1 + log (K + 2))` on a number of moves forces `B ≥ 0`. -/
private theorem nonneg_of_count_le {S : ComparisonScales} {K m : ℕ} {B : ℝ}
    (hm : (m : ℝ) ≤ B * (1 + S.intervalLength K) * (1 + Real.log (K + 2))) : 0 ≤ B := by
  have hlog : 0 ≤ Real.log ((K : ℝ) + 2) :=
    Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)])
  by_contra! hB
  have : B * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hB (by positivity)) (by positivity)
  linarith [m.cast_nonneg (α := ℝ)]

/-- Supplement `sec:composition-comparisons`, the propagation of the discrepancy on a real branch.

For all large `K`, uniformly in the number `m ≤ B (1 + H) (1 + log (K + 2))` of moves and in the
discrepancies `x`: if `x₀ ≤ (K + 2)^B e^{-c K}`, and each move with `x_k ≤ (K + 2)^{-B}` gives
`x_{k+1} ≤ (K + 2)^B (x_k + e^{-c K})`, then `x_k ≤ e^{-c K / 2}` at every prefix `k ≤ m`. The
inequality for one move is assumed here (expected from the estimates before `eq:data-error` and
`eq:cut-equal`). -/
theorem eventually_forall_propagation_le_exp {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ {m : ℕ} {x : ℕ → ℝ},
      (m : ℝ) ≤ B * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) →
      x 0 ≤ (K + 2 : ℝ) ^ B * Real.exp (-(c * K)) →
      (∀ k < m, x k ≤ (K + 2 : ℝ) ^ (-B) →
        x (k + 1) ≤ (K + 2 : ℝ) ^ B * (x k + Real.exp (-(c * K)))) →
      ∀ k ≤ m, x k ≤ Real.exp (-(c / 2 * K)) := by
  filter_upwards [S.eventually_mul_intervalLength_mul_log_rpow_le (half_pos hc)
    ((1 + B) * B + B) 2] with K hK m x hm h₀ hs
  have hK₂ : (2 : ℝ) ≤ K + 2 := by linarith [K.cast_nonneg (α := ℝ)]
  have hK₀ : (0 : ℝ) < K + 2 := by linarith
  have hlog : 0 ≤ Real.log ((K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := nonneg_of_count_le hm
  have hA : 1 ≤ (K + 2 : ℝ) ^ B := Real.one_le_rpow (by linarith) hB
  have h2A : 2 * (K + 2 : ℝ) ^ B ≤ (K + 2 : ℝ) ^ (1 + B) := by
    rw [Real.rpow_add hK₀, Real.rpow_one]
    gcongr
  rw [Real.rpow_two] at hK
  have hBlog : B * Real.log (K + 2) ≤
      B * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) ^ 2 := by
    rw [mul_assoc]
    gcongr
    nlinarith [(S.intervalLength K).cast_nonneg (α := ℝ)]
  have hmlog : (1 + B) * m * Real.log (K + 2) ≤
      (1 + B) * B * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) ^ 2 := by
    calc (1 + B) * m * Real.log (K + 2)
        ≤ (1 + B) * (B * (1 + S.intervalLength K) * (1 + Real.log (K + 2))) *
            (1 + Real.log (K + 2)) := by gcongr; linarith
      _ = _ := by ring
  have hcost : 0 ≤ (1 + B) * m * Real.log (K + 2) := by positivity
  -- The bound after all moves, which also lies in the small charts.
  have htotal : (2 * (K + 2 : ℝ) ^ B) ^ m * ((K + 2 : ℝ) ^ B * Real.exp (-(c * K))) ≤
      Real.exp (-(c / 2 * K)) := by
    calc _ ≤ ((K + 2 : ℝ) ^ (1 + B)) ^ m * ((K + 2 : ℝ) ^ B * Real.exp (-(c * K))) := by gcongr
      _ = Real.exp ((1 + B) * m * Real.log (K + 2) + B * Real.log (K + 2) - c * K) := by
          rw [← Real.rpow_mul_natCast hK₀.le, Real.rpow_def_of_pos hK₀, Real.rpow_def_of_pos hK₀,
            ← Real.exp_add, ← Real.exp_add]
          ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hchart : Real.exp (-(c / 2 * K)) ≤ (K + 2 : ℝ) ^ (-B) := by
    rw [Real.rpow_def_of_pos hK₀]
    exact Real.exp_le_exp.mpr (by linarith)
  have hδ : Real.exp (-(c * K)) ≤ (K + 2 : ℝ) ^ B * Real.exp (-(c * K)) :=
    le_mul_of_one_le_left (Real.exp_pos _).le hA
  intro k hk
  calc x k ≤ (2 * (K + 2 : ℝ) ^ B) ^ k * ((K + 2 : ℝ) ^ B * Real.exp (-(c * K))) :=
        forall_le_of_conditional_recursion hA (by positivity) (htotal.trans hchart) h₀
          (fun k hk hx ↦ (hs k hk hx).trans (by gcongr)) k hk
    _ ≤ (2 * (K + 2 : ℝ) ^ B) ^ m * ((K + 2 : ℝ) ^ B * Real.exp (-(c * K))) := by
        gcongr
        linarith
    _ ≤ _ := htotal

/-- The geometric rate at the least index `l` read by a retained history in Supplement
`sec:composition-comparisons`. If `l ≥ K/2 - 5 H - B (1 + log (K + 2))`, then
`L^{-a l} ≤ e^{-(a log L / 4) K}` for all large `K`. The lower bound on `l` is assumed here
(expected from the choice of the retained interval, with `1 + N_*` in place of the logarithm). -/
theorem eventually_rpow_neg_index_le_exp {L a : ℝ} (hL : 1 < L) (ha : 0 < a) (B : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ l : ℕ,
      (K : ℝ) / 2 - 5 * S.intervalLength K - B * (1 + Real.log (K + 2)) ≤ l →
      L ^ (-(a * l)) ≤ Real.exp (-(a * Real.log L / 4 * K)) := by
  filter_upwards [S.eventually_mul_intervalLength_le (c := 1 / 8) (by norm_num) 5,
    S.eventually_mul_intervalLength_mul_log_rpow_le (c := 1 / 8) (by norm_num) |B| 1]
    with K hH hlogK l hl
  have hlog : 0 ≤ Real.log ((K : ℝ) + 2) :=
    Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)])
  have hBlog : B * (1 + Real.log (K + 2)) ≤ 1 / 8 * K := by
    refine le_trans ?_ hlogK
    rw [Real.rpow_one]
    gcongr
    exact (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) (by simp))
  have hl' : (K : ℝ) / 4 ≤ l := by linarith
  rw [Real.rpow_def_of_pos (one_pos.trans hL)]
  have := mul_le_mul_of_nonneg_left hl' (mul_pos ha (Real.log_pos hL)).le
  exact Real.exp_le_exp.mpr (by linarith)

/-- Supplement `sec:composition-comparisons`, the propagation on a real branch from the estimates
inside each move.

Let `l` be the least index read and `E_k = x_k + L^{-a l}`. Each move with `x_k ≤ (K + 2)^{-B}`
has `n` intermediate errors `y_{k,i}` (in the source `b₃, Δ₃, b₂, Δ₂, b₁, Δ₁`), each at most
`(K + 2)^B` times the sum of `E_k` and the preceding ones, and `x_{k+1}` is bounded in the same way
by all of them. Then for all large `K`, uniformly in the history, `x_k ≤ e^{-(a log L / 8) K}` at
every prefix. The bounds inside a move, for the number of moves and for `l` are assumed here
(expected from `eq:block-step`, `eq:cut-equal`, `eq:cut-projected`, `eq:data-error` and the choice
of the retained interval).

The source bounds an intermediate error only while the preceding ones of the same move lie in their
charts. That smallness follows from `triangular_conditional`, with `A = (K + 2)^{B₀}`,
`e = x_k + L^{-a l}` and charts of radius `ρ = (K + 2)^{-r}`, if `B` is large enough in terms of
`B₀`, `r` and `n`, for large `K`. -/
theorem eventually_forall_propagation_le_exp_of_triangular {L a : ℝ} (hL : 1 < L) (ha : 0 < a)
    (B : ℝ) (n : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∀ {m l : ℕ} {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ},
      (m : ℝ) ≤ B * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) →
      (K : ℝ) / 2 - 5 * S.intervalLength K - B * (1 + Real.log (K + 2)) ≤ l →
      (∀ k ≤ m, 0 ≤ x k) →
      x 0 ≤ (K + 2 : ℝ) ^ B * L ^ (-(a * l)) →
      (∀ k < m, x k ≤ (K + 2 : ℝ) ^ (-B) → ∀ i < n,
        y k i ≤ (K + 2 : ℝ) ^ B * (x k + L ^ (-(a * l)) + ∑ j ∈ range i, y k j)) →
      (∀ k < m, x k ≤ (K + 2 : ℝ) ^ (-B) →
        x (k + 1) ≤ (K + 2 : ℝ) ^ B * (x k + L ^ (-(a * l)) + ∑ j ∈ range n, y k j)) →
      ∀ k ≤ m, x k ≤ Real.exp (-(a * Real.log L / 8 * K)) := by
  have hc : 0 < a * Real.log L / 4 := by have := Real.log_pos hL; positivity
  filter_upwards [S.eventually_forall_propagation_le_exp hc ((1 + B) * (n + 1)),
    S.eventually_rpow_neg_index_le_exp hL ha B] with K hprop hindex m l x y hm hl hx h₀ hy hs
  have hK₂ : (2 : ℝ) ≤ K + 2 := by linarith [K.cast_nonneg (α := ℝ)]
  have hK₀ : (0 : ℝ) < K + 2 := by linarith
  have hlog : 0 ≤ Real.log ((K : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := nonneg_of_count_le hm
  have hBn : B ≤ (1 + B) * (n + 1) := by nlinarith [n.cast_nonneg (α := ℝ)]
  have hA : 1 ≤ (K + 2 : ℝ) ^ B := Real.one_le_rpow (by linarith) hB
  have h1A : 1 + (K + 2 : ℝ) ^ B ≤ (K + 2 : ℝ) ^ (1 + B) := by
    rw [Real.rpow_add hK₀, Real.rpow_one]
    nlinarith
  -- The estimates inside one move cost a fixed power of K + 2.
  have hmove : (K + 2 : ℝ) ^ B * (1 + (K + 2 : ℝ) ^ B) ^ n ≤
      (K + 2 : ℝ) ^ ((1 + B) * (n + 1)) := by
    calc _ ≤ (K + 2 : ℝ) ^ (1 + B) * ((K + 2 : ℝ) ^ (1 + B)) ^ n := by gcongr <;> linarith
      _ = _ := by
          rw [← pow_succ', ← Real.rpow_mul_natCast hK₀.le, Nat.cast_succ]
  have hgeom := hindex l hl
  intro k hk
  refine (hprop (hm.trans ?_) (h₀.trans ?_) (fun k hk hxk ↦ ?_) k hk).trans_eq (by ring_nf)
  · gcongr
  · gcongr
    linarith
  · have hxk' : x k ≤ (K + 2 : ℝ) ^ (-B) :=
      hxk.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hBn))
    have hxk₀ := hx k hk.le
    have hL₀ : 0 < L := one_pos.trans hL
    calc x (k + 1)
        ≤ (K + 2 : ℝ) ^ B * (x k + L ^ (-(a * l)) + ∑ j ∈ range n, y k j) := hs k hk hxk'
      _ ≤ (K + 2 : ℝ) ^ B * ((1 + (K + 2 : ℝ) ^ B) ^ n * (x k + L ^ (-(a * l)))) := by
          gcongr
          exact add_sum_le_one_add_pow_mul_of_triangular (by positivity) (hy k hk hxk') n le_rfl
      _ = (K + 2 : ℝ) ^ B * (1 + (K + 2 : ℝ) ^ B) ^ n * (x k + L ^ (-(a * l))) := by ring
      _ ≤ _ := by gcongr

/-- The geometric bound in the proof of Supplement `prop:two-run-density-step`, for the comparison
in the distance `D_θ` of `eq:interpolation-distance`.

The cost `(K + 2)^{B m}` of `m ≤ B (1 + H) (1 + log (K + 2))` moves against the rate `e^{-c θ K}`
is below any fixed power `(K + 2)^{-p}` for all large `K`, uniformly in `m` and in the exponents
`θ ≥ b log^{-2} (K + 2)`. The choice of `θ` in `sec:two-run-density-step` is eventually
`log^{-2} (K + 2)`, the case `b = 1`. -/
theorem eventually_exp_mul_exponent_le_rpow {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ θ : ℝ, b / Real.log (K + 2) ^ 2 ≤ θ → ∀ m : ℕ,
      (m : ℝ) ≤ B * (1 + S.intervalLength K) * (1 + Real.log (K + 2)) →
      (K + 2 : ℝ) ^ (B * m) * Real.exp (-(c * θ * K)) ≤ (K + 2 : ℝ) ^ (-p) := by
  filter_upwards [S.eventually_mul_intervalLength_mul_log_rpow_le (mul_pos hc hb)
    (B * B + |p|) 4] with K hK θ hθ m hm
  have hK₀ : (0 : ℝ) < K + 2 := by positivity
  set ℓ := Real.log ((K : ℝ) + 2)
  have hℓ : 0 < ℓ := Real.log_pos (by linarith [K.cast_nonneg (α := ℝ)])
  have hB : 0 ≤ B := nonneg_of_count_le hm
  have hH : 1 ≤ 1 + (S.intervalLength K : ℝ) := by simp
  -- The cost of the moves and of the target power.
  have hcost : B * m * ℓ + p * ℓ ≤
      (B * B + |p|) * (1 + S.intervalLength K) * (1 + ℓ) ^ 2 := by
    have hmoves : B * m * ℓ ≤ B * (B * (1 + S.intervalLength K) * (1 + ℓ)) * (1 + ℓ) := by
      gcongr
      linarith
    have hpower : p * ℓ ≤ |p| * ((1 + S.intervalLength K) * (1 + ℓ) ^ 2) := by
      gcongr
      exacts [le_abs_self p, by nlinarith]
    linarith
  have hrate : B * m * ℓ + p * ℓ ≤ c * θ * K := by
    calc B * m * ℓ + p * ℓ ≤ c * b * K / ℓ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          refine le_trans ?_ hK
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
          calc _ ≤ (B * B + |p|) * (1 + S.intervalLength K) * (1 + ℓ) ^ 2 * (1 + ℓ) ^ 2 := by
                gcongr
                linarith
            _ = _ := by ring
      _ = c * (b / ℓ ^ 2) * K := by ring
      _ ≤ c * θ * K := by gcongr
  rw [Real.rpow_def_of_pos hK₀, Real.rpow_def_of_pos hK₀, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end ComparisonScales

end CoreLean.WilsonLoop
