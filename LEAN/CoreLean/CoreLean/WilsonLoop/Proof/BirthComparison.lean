module

public import CoreLean.WilsonLoop.Proof.BirthMaximum
public import CoreLean.WilsonLoop.Proof.YoungLoopRate
import CoreLean.WilsonLoop.Proof.BirthDecay
import CoreLean.WilsonLoop.Proof.ComparisonStrip
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The operation increment and the recursion at each birth after a retained interval

## Main statements

* `birth_operation_le` removes the fresh discrepancy from the operation bound at one birth.
* `ComparisonScales.eventually_birthMaximum_le` bounds the fresh and post-operation birth maxima
  by `M T w` from `l` on, starting from a polynomial bound at an order `b ≤ l - H`.
* `ComparisonScales.eventually_birth_bounds` adds the increment of `z_i` at an operation, with its
  factor `s_i` outside, and the unweighted recursion from every birth `a ≥ l`.

## Implementation notes

Supplement `lem:young-constants` uses these bounds with `b = b₁ = K - 2H`, `l = K - H`,
`r = exp (-1)` and `q = (1 + r) / 2`. The factor `T ≥ 1` stands for `1 + U + Z` there. It is
quantified after the threshold for `K`, as are the orders and all the sequences, so the bounds may
be used inside the argument which determines `U` and `Z`. The constants `C` and `M` do not involve
the initial polynomial `B K^p`, which only moves the threshold.

At `b` only the maximum after the operation is assumed to be polynomially bounded. The iteration
therefore starts from that maximum alone and includes the fresh one from `b + 1` on.

The recursion at a birth has the factor `1 + s (n + 1)` at the step from `n` to `n + 1`. For
`uniform_comparison` its sequence of growth rates is thus `n ↦ s (n + 1)`.

## References

Supplement `def:close-densities`, `prop:two-run-density-operation`,
`eq:two-run-density-operation` and `lem:young-constants`.
-/

public section

namespace CoreLean.WilsonLoop

open Finset Filter

/-- One birth in the first two inequalities of Supplement `eq:two-run-density-operation`, which
are assumed here. The number `x` is the discrepancy `d_{i-1}^{(b)}` before the step, or zero at
birth, and `f` is the fresh discrepancy. The number `W` is `Y_i⁻ + e^{-(i - b₀)}`,
`G` bounds `W`, and `A` bounds `C F_i`.
The factor `1 + s` stays on the previous discrepancy, as the last step of Supplement
`lem:young-constants` requires. -/
theorem birth_operation_le {x f d s A G W : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hA : 0 ≤ A)
    (hG : 0 ≤ G) (hW : W ≤ G) (hf : f ≤ x + A) (hd : d ≤ f + A + s * (W + f)) :
    d ≤ (1 + s) * x + (3 * A + G) := by
  calc d ≤ (1 + s) * f + A + s * W := by linarith only [hd]
    _ ≤ (1 + s) * (x + A) + A + s * G := by gcongr
    _ ≤ (1 + s) * x + (3 * A + G) := by
      linarith only [mul_le_of_le_one_left hA hs', mul_le_of_le_one_left hG hs']

namespace ComparisonScales

variable (S : ComparisonScales)

/-- The birth maxima `Y_i⁻` and `Y_i` of Supplement `lem:young-constants` are at most `M T w` from
`l` on, if `b₀ + H ≤ b` and `b + H ≤ l`. The polynomial bound of `Y_b`, the smallness
`(1 + 2 s_i) r ≤ q` and the first two inequalities of `eq:two-run-density-operation`, with
`C F_i` replaced by `C T w`, are assumed here (expected from the separate estimates, the small
coupling, `prop:two-run-density-operation` and the summation at the boundary in
`lem:young-constants`). The threshold for `K` is uniform in the orders, the sequences and `T`. -/
theorem eventually_birthMaximum_le {r q C M : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q)
    (hq : q < 1) (hC : 0 ≤ C) (hM : 1 + (4 * C + 1) / (1 - q) ≤ M) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ (b₀ b l N : ℕ), b₀ + S.intervalLength K ≤ b →
      b + S.intervalLength K ≤ l →
      ∀ (d f : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (T : ℝ), 1 ≤ T →
      birthMaximum r b₀ d b ≤ B * (K : ℝ) ^ p →
      (∀ i ∈ Ioc b N, 0 ≤ s i ∧ s i ≤ 1 ∧ (1 + 2 * s i) * r ≤ q) →
      (∀ i ∈ Ioc b N, ∀ a ∈ Icc b₀ i, f a i ≤
        (if a = i then 0 else d a (i - 1)) + C * T * S.comparisonRate K) →
      (∀ i ∈ Ioc b N, ∀ a ∈ Icc b₀ i, d a i ≤ f a i + C * T * S.comparisonRate K +
        s i * (birthMaximum r b₀ f i + r ^ (i - b₀) + f a i)) →
      ∀ i ∈ Icc l N, max (birthMaximum r b₀ f i) (birthMaximum r b₀ d i) ≤
        M * T * S.comparisonRate K := by
  have hq₀ := hr.trans hrq
  have hr₁ := hrq.trans_lt hq
  filter_upwards [S.eventually_le_of_contraction hq₀ hq B p,
    S.eventually_pow_le_comparisonRate 0 hr hr₁, S.tendsto_intervalLength.eventually_ge_atTop 1]
    with K hdecay hpow hH b₀ b l N hb hl d f s T hT hinit hs hfresh hop i hi
  obtain ⟨hli, hiN⟩ := mem_Icc.mp hi
  have hw := S.comparisonRate_nonneg K
  have hT₀ := zero_le_one.trans hT
  set w := S.comparisonRate K
  have hA : 0 ≤ C * T * w := by positivity
  -- Only the maximum after the operation is bounded at `b`.
  let y (n : ℕ) : ℝ := if n = b then birthMaximum r b₀ d b else
    max (birthMaximum r b₀ f n) (birthMaximum r b₀ d n)
  have hdy (n : ℕ) : birthMaximum r b₀ d n ≤ y n := by
    by_cases h : n = b <;> simp [y, h]
  have hy {n : ℕ} (hn : b < n) :
      y n = max (birthMaximum r b₀ f n) (birthMaximum r b₀ d n) :=
    ite_eq_right hn.ne'
  have hstep : ∀ n ∈ Ico b N, y (n + 1) ≤ q * y n + (4 * C + 1) * T * w := by
    intro n hn
    obtain ⟨hbn, hnN⟩ := mem_Ico.mp hn
    have hn' : n + 1 ∈ Ioc b N := mem_Ioc.mpr ⟨by omega, hnN⟩
    obtain ⟨hs₀, hs₁, hsq⟩ := hs _ hn'
    have hE : r ^ (n + 1 - b₀) ≤ T * w :=
      (hpow _ (by omega)).trans (le_mul_of_one_le_left hw hT)
    have hmax := (birthMaximum_succ_le hr hr₁.le hs₀ hA (pow_nonneg hr (n + 1 - b₀))
      (by simpa using hfresh _ hn' (n + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (fun a ha ↦ by
        obtain ⟨ha₀, han⟩ := mem_Icc.mp ha
        simpa [(Nat.lt_succ_of_le han).ne] using
          hfresh _ hn' a (mem_Icc.mpr ⟨ha₀, by omega⟩))
      (hop _ hn')).2
    rw [hy (by omega)]
    refine hmax.trans ?_
    have hY := birthMaximum_nonneg r b₀ d n
    calc _ ≤ q * birthMaximum r b₀ d n + (2 + 2 * 1) * (C * T * w) + 1 * (T * w) := by
          gcongr
      _ ≤ q * y n + (2 + 2 * 1) * (C * T * w) + 1 * (T * w) := by
          gcongr
          exact hdy n
      _ = _ := by ring
  have hyi := hdecay b N y ((4 * C + 1) * T) (by positivity) (by simpa [y] using hinit) hstep i
    (mem_Icc.mpr ⟨hl.trans hli, hiN⟩)
  rw [← hy (by omega)]
  refine hyi.trans (mul_le_mul_of_nonneg_right ?_ hw)
  calc 1 + (4 * C + 1) * T / (1 - q) ≤ T + (4 * C + 1) * T / (1 - q) := by gcongr
    _ = (1 + (4 * C + 1) / (1 - q)) * T := by ring
    _ ≤ M * T := by gcongr

/-- The birth maxima, the operation increment and the recursion at each birth in Supplement
`lem:young-constants`, for the orders at and after `l`, where `b₀ + H ≤ b` and `b + H ≤ l`.

* The fresh and post-operation birth maxima are at most `M T w`.
* The increment `s_i (F_i + Y_i⁻ + e^{-(i - b₀)})` of `z_i` in the third inequality of
  `eq:two-run-density-operation` is at most `s_i (C + M + 1) T w`.
* From a birth `a ≥ l` the discrepancies start below `(3 C + M + 1) T w` and grow in one order at
  most by the factor `1 + s_{n+1}` and the same additive error.

Assumed here: the polynomial bound of `Y_b` (expected from the separate estimates before `b₁` in
`lem:young-constants`), the smallness `(1 + 2 s_i) r ≤ q` (expected from the small coupling), the
bound `F_i ≤ C T w` (expected from the summation at the boundary in `lem:young-constants`) and the
first two inequalities of `eq:two-run-density-operation`, with `C F_i` replaced by `C T w`
(expected from `prop:two-run-density-operation`). The threshold for `K` is uniform in the orders,
the sequences and `T`. -/
theorem eventually_birth_bounds {r q C M : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q)
    (hq : q < 1) (hC : 0 ≤ C) (hM : 1 + (4 * C + 1) / (1 - q) ≤ M) (B p : ℝ) :
    ∀ᶠ K : ℕ in atTop, ∀ (b₀ b l N : ℕ), b₀ + S.intervalLength K ≤ b →
      b + S.intervalLength K ≤ l →
      ∀ (d f : ℕ → ℕ → ℝ) (s F : ℕ → ℝ) (T : ℝ), 1 ≤ T →
      birthMaximum r b₀ d b ≤ B * (K : ℝ) ^ p →
      (∀ i ∈ Ioc b N, 0 ≤ s i ∧ s i ≤ 1 ∧ (1 + 2 * s i) * r ≤ q) →
      (∀ i ∈ Ioc b N, F i ≤ C * T * S.comparisonRate K) →
      (∀ i ∈ Ioc b N, ∀ a ∈ Icc b₀ i, f a i ≤
        (if a = i then 0 else d a (i - 1)) + C * T * S.comparisonRate K) →
      (∀ i ∈ Ioc b N, ∀ a ∈ Icc b₀ i, d a i ≤ f a i + C * T * S.comparisonRate K +
        s i * (birthMaximum r b₀ f i + r ^ (i - b₀) + f a i)) →
      (∀ i ∈ Icc l N, max (birthMaximum r b₀ f i) (birthMaximum r b₀ d i) ≤
        M * T * S.comparisonRate K ∧
        s i * (F i + birthMaximum r b₀ f i + r ^ (i - b₀)) ≤
          s i * (C + M + 1) * T * S.comparisonRate K) ∧
      ∀ a ∈ Icc l N, d a a ≤ (3 * C + M + 1) * T * S.comparisonRate K ∧
        ∀ n ∈ Ico a N, d a (n + 1) ≤ (1 + s (n + 1)) * d a n +
          (3 * C + M + 1) * T * S.comparisonRate K := by
  filter_upwards [S.eventually_birthMaximum_le hr hrq hq hC hM B p,
    S.eventually_pow_le_comparisonRate 0 hr (hrq.trans_lt hq),
    S.tendsto_intervalLength.eventually_ge_atTop 1]
    with K hmax hpow hH b₀ b l N hb hl d f s F T hT hinit hs hF hfresh hop
  have hY := hmax b₀ b l N hb hl d f s T hT hinit hs hfresh hop
  have hw := S.comparisonRate_nonneg K
  have hT₀ := zero_le_one.trans hT
  set w := S.comparisonRate K
  have hlate {i : ℕ} (hi : i ∈ Icc l N) : i ∈ Ioc b N := by
    rw [mem_Icc] at hi
    exact mem_Ioc.mpr ⟨by omega, hi.2⟩
  -- The cost of the earlier births, in the increment and in the new boundary terms.
  have hcost {i : ℕ} (hi : i ∈ Icc l N) :
      birthMaximum r b₀ f i + r ^ (i - b₀) ≤ (M + 1) * T * w := by
    have hbi := (mem_Ioc.mp (hlate hi)).1
    have hE : r ^ (i - b₀) ≤ T * w :=
      (hpow _ (by omega)).trans (le_mul_of_one_le_left hw hT)
    linarith only [(le_max_left _ _).trans (hY i hi), hE]
  have hG {i : ℕ} (hi : i ∈ Icc l N) : 0 ≤ (M + 1) * T * w :=
    (add_nonneg (birthMaximum_nonneg r b₀ f i) (pow_nonneg hr _)).trans (hcost hi)
  have hrow {i a : ℕ} (hi : i ∈ Icc l N) (ha : a ∈ Icc b₀ i) :
      d a i ≤ (1 + s i) * (if a = i then 0 else d a (i - 1)) + (3 * C + M + 1) * T * w := by
    obtain ⟨hs₀, hs₁, -⟩ := hs i (hlate hi)
    refine (birth_operation_le hs₀ hs₁ (by positivity) (hG hi) (hcost hi)
      (hfresh i (hlate hi) a ha) (hop i (hlate hi) a ha)).trans_eq ?_
    ring
  refine ⟨fun i hi ↦ ⟨hY i hi, ?_⟩, fun a ha ↦ ⟨?_, fun n hn ↦ ?_⟩⟩
  · rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hs i (hlate hi)).1
    linarith only [hF i (hlate hi), hcost hi]
  · have hba := (mem_Ioc.mp (hlate ha)).1
    simpa using hrow ha (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · obtain ⟨hla, -⟩ := mem_Icc.mp ha
    obtain ⟨han, hnN⟩ := mem_Ico.mp hn
    simpa [(Nat.lt_succ_of_le han).ne] using
      hrow (i := n + 1) (a := a) (mem_Icc.mpr ⟨by omega, hnN⟩) (mem_Icc.mpr ⟨by omega, by omega⟩)

end ComparisonScales

end CoreLean.WilsonLoop
