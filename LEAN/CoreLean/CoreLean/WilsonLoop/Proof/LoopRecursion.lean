module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Field.GeomSum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.GeometricRecursion

/-!
# The loop recursion of two runs — Supplement `lem:loop-recursion`

Supplement `lem:loop-recursion` bounds the regular production `y`, the new errors `q` of the
regular inputs and the sums `f` of `prop:two-run-loop-step` on an interval `[l, N]` of orders by
`D (w + r ^ (i - l))`, from the recursion `eq:two-run-loop-step`, the estimate
`eq:carried-differences` of the old regular differences `u` (`lem:carried-differences`), and the
definition of `f`. This file proves the numerical half: the three bounds are hypotheses, stated
as upper bounds, so a caller may use the Supplement's quantities or larger majorants.

## Main statements

* `add_pow_sub_mul_pow_sub_le`: the envelope `w + r ^ (j - l)` loses at most `r` per order.
* `Finset.sum_pow_sub_mul_le_of_le_const_add_mul_pow` bounds the convolution of a sequence
  majorised by `A + B * r ^ (j - J)` over any finite set of orders at most `n`.
* `sum_pow_sub_mul_le_of_le_add_pow`: the convolution of a sequence bounded by the envelope
  `A (w + r ^ (j - l))` against a geometric kernel of a smaller rate `d` is bounded by the same
  envelope at the last index, times `(1 - d / r)⁻¹`.
* `sum_Ico_pow_pred_sub_mul_le_of_le_add_pow`: the same for the lagged kernel `d ^ (i - 1 - j)` of
  `eq:carried-differences`, which sums the strictly earlier orders.
* `le_add_geometric_loop_recursion`: Supplement `lem:loop-recursion`, `eq:loop-recursion`, with an
  explicit constant.
* `exists_le_add_geometric_loop_recursion`: the same with the constant chosen before the interval,
  the sequences and `w`.

## Implementation notes

The envelope `w + r ^ (i - l)` uses truncated subtraction, so it is constant before `l`. The
recursion for `y` is `le_two_mul_of_weighted_recursion`; at the initial order the caller takes
`ε l = 0` and puts the individual bound of `y l` into `q l`. In `eq:carried-differences` the
remainder `O(K^{-p})` enters `w`, and the convolution `∑_{m=0}^{n-l} a^m y_{n-m}` of the old
differences at order `n = i - 1` is written `∑ j ∈ Ico l i, a ^ (i - 1 - j) * y j`; its tail
`C a ^ (i - 1 - l)` is at most `(C / a) a ^ (i - l)`, so the caller enlarges `C` by the fixed factor
`1 / a`, and the earlier orders before `l` enter the individual bounds.

## References

Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:carried-differences`,
`prop:two-run-loop-step`, `lem:loop-recursion` and `lem:young-constants`.
-/

public section

open Finset

/-- The envelope `w + r ^ (j - l)` of Supplement `lem:loop-recursion` loses at most a factor `r`
per order: its value at `j`, times `r ^ (i - j)`, is at most its value at a later order `i`. -/
theorem add_pow_sub_mul_pow_sub_le {l i j : ℕ} {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hr₁ : r ≤ 1) (hji : j ≤ i) :
    (w + r ^ (j - l)) * r ^ (i - j) ≤ w + r ^ (i - l) := by
  rw [add_mul, ← pow_add]
  exact add_le_add (mul_le_of_le_one_right hw (pow_le_one₀ hr hr₁))
    (pow_le_pow_of_le_one hr hr₁ (by omega))

/-- The geometric convolution in Supplement `lem:young-constants` and `lem:loop-recursion`.
On any finite set of orders at most `n`, a constant plus a geometric tail starting at `J`
acquires a factor of at most `(1 - q / r)⁻¹` under convolution with the kernel `q ^ (n - j)`.
The coefficients may vanish independently, and the set may include orders before `J`. -/
theorem Finset.sum_pow_sub_mul_le_of_le_const_add_mul_pow
    {s : Finset ℕ} {n J : ℕ} {q r A B : ℝ} {f : ℕ → ℝ}
    (hs : ∀ j ∈ s, j ≤ n) (hq : 0 ≤ q) (hqr : q < r) (hr : r ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ j ∈ s, f j ≤ A + B * r ^ (j - J)) :
    ∑ j ∈ s, q ^ (n - j) * f j ≤ (1 - q / r)⁻¹ * (A + B * r ^ (n - J)) := by
  have hr₀ : 0 < r := hq.trans_lt hqr
  have hsum := sum_pow_sub_le_inv_one_sub hs (div_nonneg hq hr₀.le) ((div_lt_one hr₀).mpr hqr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  have henv : f j * r ^ (n - j) ≤ A + B * r ^ (n - J) := by
    refine (mul_le_mul_of_nonneg_right (hf j hj) (pow_nonneg hr₀.le _)).trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add (mul_le_of_le_one_right hA (pow_le_one₀ hr₀.le hr))
      (mul_le_mul_of_nonneg_left ?_ hB)
    simpa only [zero_add] using
      add_pow_sub_mul_pow_sub_le (l := J) (le_refl 0) hr₀.le hr (hs j hj)
  calc
    _ = (q / r) ^ (n - j) * (f j * r ^ (n - j)) := by
      rw [div_pow, mul_comm (f j), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hr₀.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_left henv (by positivity)

/-- The geometric convolution estimate of Supplement `lem:loop-recursion`: a sequence bounded
by the envelope `A (w + r ^ (j - l))` at indices `j ≤ n`, convolved with the kernel `d ^ (n - j)`
of a smaller rate `d < r`, is bounded by the envelope at `n` times `(1 - d / r)⁻¹`. -/
theorem sum_pow_sub_mul_le_of_le_add_pow {s : Finset ℕ} {l n : ℕ} {x : ℕ → ℝ} {A w d r : ℝ}
    (hs : ∀ j ∈ s, j ≤ n) (hA : 0 ≤ A) (hw : 0 ≤ w) (hd : 0 ≤ d) (hdr : d < r) (hr : r ≤ 1)
    (hx : ∀ j ∈ s, x j ≤ A * (w + r ^ (j - l))) :
    ∑ j ∈ s, d ^ (n - j) * x j ≤ A * (w + r ^ (n - l)) / (1 - d / r) := by
  rw [div_eq_inv_mul, mul_add A]
  exact sum_pow_sub_mul_le_of_le_const_add_mul_pow hs hd hdr hr (mul_nonneg hA hw) hA
    fun j hj ↦ by simpa only [mul_add] using hx j hj

/-- The lagged convolution of `eq:carried-differences` (Supplement `lem:carried-differences`):
the old differences at order `i` sum the strictly earlier orders `j ∈ [l, i)` against
`d ^ (i - 1 - j)`. A sequence bounded by the envelope `A (w + r ^ (j - l))` gives at most the
envelope at `i` times `(r (1 - d / r))⁻¹`; the factor `r⁻¹` is the cost of the lag. -/
theorem sum_Ico_pow_pred_sub_mul_le_of_le_add_pow {l i : ℕ} {x : ℕ → ℝ} {A w d r : ℝ}
    (hA : 0 ≤ A) (hw : 0 ≤ w) (hd : 0 ≤ d) (hdr : d < r) (hr : r ≤ 1)
    (hx : ∀ j ∈ Ico l i, x j ≤ A * (w + r ^ (j - l))) :
    ∑ j ∈ Ico l i, d ^ (i - 1 - j) * x j ≤ A * (w + r ^ (i - l)) / (r * (1 - d / r)) := by
  have hr₀ : 0 < r := hd.trans_lt hdr
  have hκ : 0 < 1 - d / r := sub_pos.mpr ((div_lt_one hr₀).mpr hdr)
  refine (sum_pow_sub_mul_le_of_le_add_pow (fun j hj ↦ by have := (mem_Ico.mp hj).2; omega)
    hA hw hd hdr hr hx).trans ?_
  calc
    _ ≤ A * ((w + r ^ (i - l)) / r) / (1 - d / r) := by
      gcongr
      rw [le_div_iff₀ hr₀, add_mul, ← pow_succ]
      exact add_le_add (mul_le_of_le_one_right hw hr) (pow_le_pow_of_le_one hr₀.le hr (by omega))
    _ = _ := by rw [← mul_div_assoc, div_div]

/-- Supplement `lem:loop-recursion`, `eq:loop-recursion`, with an explicit constant. On an
interval `[l, N]` of orders, the regular production `y` satisfies the recursion
`eq:two-run-loop-step` with coefficients `ε i`, small against the rate `a < r`, and the new
errors `q` of the regular inputs are at most `C (w + a ^ (i - l))`. The old regular differences
`u` obey `eq:carried-differences` and `f` its definition in `prop:two-run-loop-step` with the rate
`b < r` (`b = exp (-1/2)` in the Supplement); both are taken as upper bounds. Then
`y i + q i + f i` is at most a constant, depending only on `a`, `b`, `r` and `C`, times
`w + r ^ (i - l)`.

The Supplement states the recursion for `n > l`; here it is also asked at `n = l`, which a caller
meets with `ε l = 0` and the individual bound of `y l` in `q l`. Neither `y` nor `q` need be
nonnegative. The Supplement takes `r < 1`; `r ≤ 1` suffices. -/
theorem le_add_geometric_loop_recursion {l N : ℕ} {y q ε u f : ℕ → ℝ} {a b r C w : ℝ}
    (ha : 0 ≤ a) (har : a < r) (hb : 0 ≤ b) (hbr : b < r) (hr : r ≤ 1) (hC : 0 ≤ C)
    (hw : 0 ≤ w)
    (hε : ∀ i ∈ Icc l N, 0 ≤ ε i ∧ ε i / (1 - a / r) ≤ 1 / 4)
    (hq : ∀ i ∈ Icc l N, q i ≤ C * (w + a ^ (i - l)))
    (hy : ∀ i ∈ Icc l N, y i ≤ q i + ε i * ∑ j ∈ Icc l i, a ^ (i - j) * (y j + q j))
    (hu : ∀ i ∈ Icc l N, u i ≤ C * (w + a ^ (i - l) + ∑ j ∈ Ico l i, a ^ (i - 1 - j) * y j))
    (hf : ∀ i ∈ Icc l N, f i ≤ b ^ (i - l) +
      ∑ j ∈ Icc l i, b ^ (i - j) * (u j + y j + q j + w)) :
    ∀ i ∈ Icc l N, y i + q i + f i ≤
      (3 * C + 1 + (C * (1 + 2 * C / (r * (1 - a / r))) + 3 * C + 1) / (1 - b / r)) *
        (w + r ^ (i - l)) := by
  have hr₀ : 0 < r := ha.trans_lt har
  have hκ : 0 < 1 - a / r := sub_pos.mpr ((div_lt_one hr₀).mpr har)
  have hpow {c : ℝ} (hc : 0 ≤ c) (hcr : c < r) (j : ℕ) : c ^ (j - l) ≤ r ^ (j - l) :=
    pow_le_pow_left₀ hc hcr.le _
  -- The new errors and, by the recursion, the regular production stay below the envelope.
  have hq' (j : ℕ) (hj : j ∈ Icc l N) : q j ≤ C * (w + r ^ (j - l)) :=
    (hq j hj).trans (by gcongr)
  have hy' := le_two_mul_of_weighted_recursion hC hw ha har hr (fun n hn ↦ (hε n hn).1)
    (fun n hn ↦ (hε n hn).2) hq' hy
  -- The old differences, through the lagged convolution.
  set U := C * (1 + 2 * C / (r * (1 - a / r)))
  have hU : 0 ≤ U := by positivity
  have hu' (j : ℕ) (hj : j ∈ Icc l N) : u j ≤ U * (w + r ^ (j - l)) := by
    have hsum := sum_Ico_pow_pred_sub_mul_le_of_le_add_pow (x := y) (by positivity : 0 ≤ 2 * C)
      hw ha har hr fun k hk ↦ hy' k (Ico_subset_Icc_self.trans
        (Icc_subset_Icc_right (mem_Icc.mp hj).2) hk)
    calc
      _ ≤ C * (w + r ^ (j - l) + 2 * C * (w + r ^ (j - l)) / (r * (1 - a / r))) := by
        grw [hu j hj, hpow ha har j, hsum]
      _ = _ := by simp only [U]; ring
  -- The sums `f`, through the convolution with the rate `b`.
  intro i hi
  have hsub : Icc l i ⊆ Icc l N := Icc_subset_Icc_right (mem_Icc.mp hi).2
  have hsum := sum_pow_sub_mul_le_of_le_add_pow (s := Icc l i) (n := i) (l := l)
    (x := fun j ↦ u j + y j + q j + w) (A := U + 3 * C + 1) (fun j hj ↦ (mem_Icc.mp hj).2)
    (by positivity) hw hb hbr hr fun j hj ↦ by
      have := hu' j (hsub hj)
      have := hy' j (hsub hj)
      have := hq' j (hsub hj)
      have : w ≤ w + r ^ (j - l) := le_add_of_nonneg_right (by positivity)
      linarith
  have hbi := hpow hb hbr i
  calc
    _ ≤ 2 * C * (w + r ^ (i - l)) + C * (w + r ^ (i - l)) +
        ((w + r ^ (i - l)) + (U + 3 * C + 1) * (w + r ^ (i - l)) / (1 - b / r)) := by
      have : r ^ (i - l) ≤ w + r ^ (i - l) := le_add_of_nonneg_left hw
      linarith [hy' i hi, hq' i hi, hf i hi]
    _ = _ := by ring

/-- Supplement `lem:loop-recursion`, `eq:loop-recursion`: for rates `a, b < r < 1` and a constant
`C`, one constant `D` serves every interval `[l, N]` of orders, every `w ≥ 0` and all sequences
which satisfy the hypotheses of `le_add_geometric_loop_recursion`. -/
theorem exists_le_add_geometric_loop_recursion {a b r C : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hb : 0 ≤ b) (hbr : b < r) (hr : r < 1) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (l N : ℕ) (y q ε u f : ℕ → ℝ) (w : ℝ), 0 ≤ w →
      (∀ i ∈ Icc l N, 0 ≤ ε i ∧ ε i / (1 - a / r) ≤ 1 / 4) →
      (∀ i ∈ Icc l N, q i ≤ C * (w + a ^ (i - l))) →
      (∀ i ∈ Icc l N, y i ≤ q i + ε i * ∑ j ∈ Icc l i, a ^ (i - j) * (y j + q j)) →
      (∀ i ∈ Icc l N, u i ≤ C * (w + a ^ (i - l) + ∑ j ∈ Ico l i, a ^ (i - 1 - j) * y j)) →
      (∀ i ∈ Icc l N, f i ≤ b ^ (i - l) +
        ∑ j ∈ Icc l i, b ^ (i - j) * (u j + y j + q j + w)) →
      ∀ i ∈ Icc l N, y i + q i + f i ≤ D * (w + r ^ (i - l)) := by
  have hr₀ : 0 < r := ha.trans_lt har
  have hκa : 0 < 1 - a / r := sub_pos.mpr ((div_lt_one hr₀).mpr har)
  have hκb : 0 < 1 - b / r := sub_pos.mpr ((div_lt_one hr₀).mpr hbr)
  exact ⟨_, by positivity, fun _l _N _y _q _ε _u _f _w hw hε hq hy hu hf ↦
    le_add_geometric_loop_recursion ha har hb hbr hr.le hC hw hε hq hy hu hf⟩
