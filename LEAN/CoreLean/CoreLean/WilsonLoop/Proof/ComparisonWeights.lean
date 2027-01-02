module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.ODE.UniformComparison
public import CoreLean.WilsonLoop.Proof.ConstructionSystem
public import CoreLean.WilsonLoop.Proof.YoungLoopRate
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The weights of the comparison of two runs — Supplement `eq:comparison-scales`

The differences of two runs are compared with the weights `m_i = Λ (i + 1) t^i + ĝ_i w`. In the
proof of Supplement `lem:young-constants` the sums over the orders are bounded by these weights,
using that the couplings `ĝ_i` are nondecreasing and that `ĝ_i⁻²` has a lower slope in the
distance from the last common order `K`. This file proves these bounds, and with them the three
numerical hypotheses of `uniform_comparison_weights`.

## Main definitions

* `IsCouplingSlope G K c gbar`: the properties of the couplings used in the sums.
* `comparisonWeight Λ t w G i`: the weight `m_i`.
* `HasSecondComparisonBounds` records the bounds on the weights `u` and the individual errors
  `zpol` used in the backward sum. `HasForwardComparisonBounds.secondBounds` extracts them.
* `HasForwardComparisonBounds`: the bounds on the kernel, the coefficients and the individual
  errors of the forward comparison.

## Main statements

* `ParameterConstants.TubeSetting.isCouplingSlope_ref`: the reference couplings of a tube satisfy
  `IsCouplingSlope`, with the slope `b_*` of the class of tubes.
* `IsCouplingSlope.sum_Ioc_le`, `IsCouplingSlope.exists_sum_rpow_le`,
  `IsCouplingSlope.sum_rpow_lt_le`: sums of powers of the couplings.
* `HasSecondComparisonBounds.sum_lt_le` and `HasSecondComparisonBounds.sum_second_le` bound
  the contribution below `J` and the sum of the weights from `J` on in `eq:coupling-backward`.
* `IsCouplingSlope.sum_kernel_mul_comparisonWeight_le`,
  `IsCouplingSlope.sq_mul_sum_comparisonWeight_le`: the forward and the backward sum of the
  weights, with the constants `B_p` and `B_g` of the source.
* `HasForwardComparisonBounds.sum_second_le` bounds the sum of the second-family weights
  at orders `j > n` with `J ≤ j ≤ K` by the sum of the powers `ĝ_j^a` times `Cu`.
* `HasForwardComparisonBounds.row_le`, `HasForwardComparisonBounds.old_le`,
  `HasForwardComparisonBounds.late_le`: the three numerical hypotheses of
  `uniform_comparison_weights`, with explicit constants.
* `exists_comparisonWeight_bounds`, `exists_comparisonWeight_strict_bound`: the hypotheses and the
  conclusion of `uniform_comparison_weights` for these weights, with constants independent of the
  interval and of the couplings.
* `ComparisonScales.rpow_le_comparisonRate`: `w` is at least `K^(1 - a_*)`.
* `ComparisonScales.eventually_mul_rpow_le_comparisonRate`: `w` dominates the geometric tail over
  a retained interval.

## Implementation notes

The smallness condition `hsmall` is Supplement `eq:coupling-smallness`, with the step coefficient
`a_p` included in the kernel `P`. The bounds on the sequences are collected in the hypothesis
`HasForwardComparisonBounds`, which is on real sequences only.

## References

Supplement `eq:comparison-scales`, `lem:young-constants`, `eq:coupling-backward`,
`eq:coupling-smallness`, `def:close-densities`; [WL] `eq:tube-couplings`.
-/

public section

open Finset Filter

namespace CoreLean.WilsonLoop

/-- The properties of the couplings `G i = ĝ_i` used in the sums of Supplement
`lem:young-constants`, up to the last common order `K`: they are positive, nondecreasing and at
most `gbar ≤ 1`, and their inverse squares have the lower slope `c > 0` in the distance from `K`
(the number `c_g` of the source). -/
structure IsCouplingSlope (G : ℕ → ℝ) (K : ℕ) (c gbar : ℝ) : Prop where
  /-- The slope is positive. -/
  slope_pos : 0 < c
  /-- The couplings are positive. -/
  pos : ∀ i ≤ K, 0 < G i
  /-- The couplings are nondecreasing. -/
  mono : ∀ i j, i ≤ j → j ≤ K → G i ≤ G j
  /-- The couplings are at most `gbar`. -/
  le_bound : ∀ i ≤ K, G i ≤ gbar
  /-- The upper bound is at most one. -/
  bound_le_one : gbar ≤ 1
  /-- The inverse squares grow at least linearly in the distance from `K`. -/
  slope_le : ∀ i ≤ K, c * (K - i : ℝ) ≤ (G i ^ 2)⁻¹

/-- The reference couplings `ĝ_j = u_j^{-1/2}` of a tube ([WL] `eq:tube-couplings`) satisfy the
conditions used in Supplement `lem:young-constants`. The slope `b_*` depends only on the class of
tubes. -/
theorem ParameterConstants.TubeSetting.isCouplingSlope_ref {L : ℕ} {C : ParameterConstants L}
    (S : C.TubeSetting) : IsCouplingSlope S.ref S.K C.bLow S.tube.gbar where
  slope_pos := C.bLow_pos
  pos i _ := S.ref_pos i
  mono _ _ hij _ := S.ref_le_ref hij
  le_bound _ _ := S.tube.ref_le_gbar _
  bound_le_one := S.gbar_lt_one.le
  slope_le i hi := by
    have hi' : (0 : ℝ) ≤ S.K - i := sub_nonneg.2 (by exact_mod_cast hi)
    rw [← zpow_neg_two_eq_inv_sq, S.ref_zpow, Tube.upper, Nat.cast_sub hi]
    have := mul_le_mul_of_nonneg_right (S.tube.bLow_le.trans S.tube.b_le) hi'
    linarith [S.tube.t_pos, S.tube.CW_nonneg]

/-- The weight `m_i = Λ (i + 1) t^i + ĝ_i w` of Supplement `eq:comparison-scales`, for couplings
`G i = ĝ_i`. -/
@[expose] noncomputable def comparisonWeight (Λ t w : ℝ) (G : ℕ → ℝ) (i : ℕ) : ℝ :=
  Λ * (i + 1) * t ^ i + G i * w

variable {G : ℕ → ℝ} {K : ℕ} {c gbar Λ t w : ℝ}

/-- The geometric part of the backward sum of the weights in Supplement `lem:young-constants`. -/
theorem sum_Ioc_mul_pow_le (ht : 0 < t) (ht₁ : t < 1) (n K : ℕ) :
    ∑ j ∈ Ioc n K, ((j : ℝ) + 1) * t ^ j ≤ (1 - t)⁻¹ ^ 2 * ((n + 2) * t ^ (n + 1)) := by
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one 1
    (show ‖t‖ < 1 by rwa [Real.norm_of_nonneg ht.le])
  simp only [Nat.choose_one_right, one_div] at hs
  rw [show Ioc n K = Ico (n + 1) (K + 1) by ext; simp, sum_Ico_eq_sum_range]
  calc _ ≤ ∑ m ∈ range (K + 1 - (n + 1)), ((m + 1 : ℕ) * t ^ m) * ((n + 2) * t ^ (n + 1)) := by
        refine sum_le_sum fun m _ ↦ ?_
        rw [pow_add]
        have hmn : ((n + 1 + m : ℕ) : ℝ) + 1 ≤ (m + 1 : ℕ) * (n + 2) := by
          push_cast
          nlinarith [mul_nonneg (m.cast_nonneg (α := ℝ)) (n.cast_nonneg (α := ℝ)),
            m.cast_nonneg (α := ℝ)]
        calc _ ≤ ((m + 1 : ℕ) * (n + 2) : ℝ) * (t ^ (n + 1) * t ^ m) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        rw [← sum_mul, inv_pow]
        gcongr
        exact sum_le_hasSum _ (fun m _ ↦ by positivity) hs

namespace IsCouplingSlope

/-- The positive lower slope in Supplement `lem:young-constants` may be decreased. -/
theorem of_slope_le (h : IsCouplingSlope G K c gbar) {c' : ℝ}
    (hc' : 0 < c') (hle : c' ≤ c) : IsCouplingSlope G K c' gbar :=
  { h with
    slope_pos := hc'
    slope_le := fun i hi ↦
      (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (Nat.cast_le.mpr hi))).trans
        (h.slope_le i hi) }

@[deprecated (since := "2027-01-01")]
alias mono_slope := of_slope_le

/-- `ĝ_i² c (K - i) ≤ 1`. -/
theorem sq_mul_le_one (h : IsCouplingSlope G K c gbar) {i : ℕ} (hi : i ≤ K) :
    G i ^ 2 * (c * (K - i : ℝ)) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (h.slope_le i hi) (sq_nonneg _)).trans
    (mul_inv_cancel₀ (pow_pos (h.pos i hi) 2).ne').le

/-- `ĝ_i ((K - i) / c)^{1/2} ≤ 1 / c`. -/
theorem mul_sqrt_le (h : IsCouplingSlope G K c gbar) {i : ℕ} (hi : i ≤ K) :
    G i * √((K - i : ℝ) / c) ≤ 1 / c := by
  have hc := h.slope_pos
  have hi' : (0 : ℝ) ≤ K - i := sub_nonneg.2 (by exact_mod_cast hi)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity)]
  calc _ = G i ^ 2 * (c * (K - i : ℝ)) := by field_simp
    _ ≤ 1 := h.sq_mul_le_one hi

/-- The square of a coupling is at most the next coupling. -/
theorem sq_le_succ (h : IsCouplingSlope G K c gbar) {n : ℕ} (hn : n < K) :
    G n ^ 2 ≤ G (n + 1) := by
  have h₁ := (h.le_bound n hn.le).trans h.bound_le_one
  have h₀ := (h.pos n hn.le).le
  exact (pow_le_of_le_one h₀ h₁ two_ne_zero).trans (h.mono n _ n.le_succ hn)

/-- The sum of the couplings after the order `n`, in the proof of Supplement
`lem:young-constants`. -/
theorem sum_Ioc_le (h : IsCouplingSlope G K c gbar) {n : ℕ} (hn : n < K) :
    ∑ i ∈ Ioc n K, G i ≤ 1 + 2 * √((K - n : ℝ) / c) := by
  have hc := h.slope_pos
  -- The comparison with the integral of `x^(-1/2)` bounds the sum of all terms but the last.
  have key (N : ℕ) : ∀ n, n + N + 1 = K → ∑ i ∈ Ioc n K, G i ≤ 1 + 2 * √((N : ℝ) / c) := by
    induction N with
    | zero =>
      rintro n rfl
      simpa using (h.le_bound _ le_rfl).trans h.bound_le_one
    | succ N ih =>
      intro n hnK
      have hstep := h.mul_sqrt_le (i := n + 1) (by omega)
      have hcast : (K : ℝ) - ((n + 1 : ℕ) : ℝ) = N + 1 := by
        rw [← hnK]
        push_cast
        ring
      rw [hcast] at hstep
      rw [← sum_Ioc_consecutive _ n.le_succ (by omega : n + 1 ≤ K), Nat.succ_eq_add_one,
        Nat.Ioc_succ_singleton, sum_singleton]
      have hrest := ih (n + 1) (by omega)
      push_cast
      set a := √((N + 1 : ℝ) / c)
      set b := √((N : ℝ) / c)
      have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
      have hab : b ≤ a := Real.sqrt_le_sqrt (by gcongr; linarith)
      have hsq : a ^ 2 - b ^ 2 = 1 / c := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hG : G (n + 1) ≤ 2 * (a - b) :=
        le_of_mul_le_mul_right (hstep.trans (by nlinarith [sq_nonneg (a - b)])) ha
      linarith
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_lt hn
  refine (key N n rfl).trans ?_
  gcongr
  push_cast
  linarith

/-- The sum of the powers `ĝ_j^a` is bounded for every `a > 2`, uniformly in `K` and in the
couplings of a given slope. The source uses it for `a = a_*`.

`StepNumbers.IsAdmissible.sum_rpow_le` is the corresponding bound for the couplings of an admissible
system of parameters, with the explicit constant `scaleSum`. -/
theorem exists_sum_rpow_le {c a : ℝ} (hc : 0 < c) (ha : 2 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {G : ℕ → ℝ} {K : ℕ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∑ j ∈ range (K + 1), G j ^ a ≤ B := by
  let f (m : ℕ) : ℝ := c⁻¹ ^ (a / 2) * (((m + 1 : ℕ) : ℝ) ^ (a / 2))⁻¹
  have hf₀ (m : ℕ) : 0 ≤ f m := by positivity
  have hf : Summable f := ((summable_nat_add_iff 1).2
    (Real.summable_nat_rpow_inv.2 (by linarith : 1 < a / 2))).mul_left _
  refine ⟨∑' m, f m + 1, by positivity, fun {G K gbar} h ↦ ?_⟩
  rw [← sum_range_reflect, sum_range_succ']
  refine add_le_add ((sum_le_sum fun m hm ↦ ?_).trans (hf.sum_le_tsum (range K) fun m _ ↦ hf₀ m))
    (Real.rpow_le_one (h.pos _ (by omega)).le
      ((h.le_bound _ (by omega)).trans h.bound_le_one) (by linarith))
  have hmK := mem_range.1 hm
  have hi : K + 1 - 1 - (m + 1) ≤ K := by omega
  set i := K + 1 - 1 - (m + 1) with hi_def
  have hcast : (K : ℝ) - i = (m + 1 : ℕ) := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (by omega : K = m + 1 + i)
  have hsq : G i ^ 2 ≤ c⁻¹ * ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have := h.sq_mul_le_one hi
    rw [hcast] at this
    rwa [← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
  calc G i ^ a = (G i ^ 2) ^ (a / 2) := by
        rw [← Real.rpow_natCast_mul (h.pos i hi).le]
        congr 1
        push_cast
        ring
    _ ≤ (c⁻¹ * ((m + 1 : ℕ) : ℝ)⁻¹) ^ (a / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq (by linarith)
    _ = f m := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (Nat.cast_nonneg (m + 1))]

/-- The sum of the powers `ĝ_j^{2b}` below an order `J ≤ K / 2` is at most a constant times
`K^{1 - b}`, since `ĝ_j² ≤ 2 / (c K)` there. For `b = a_*` this is the contribution of the orders
below `J = ⌊K/2⌋` in the proof of Supplement `lem:young-constants`. -/
theorem sum_rpow_lt_le (h : IsCouplingSlope G K c gbar) {J : ℕ} (hJ : 2 * J ≤ K) {b : ℝ}
    (hb : 0 ≤ b) : ∑ j ∈ range J, G j ^ (2 * b) ≤ (2 / c) ^ b * (K : ℝ) ^ (1 - b) := by
  have hc := h.slope_pos
  rcases K.eq_zero_or_pos with rfl | hK
  · obtain rfl : J = 0 := by omega
    simpa using by positivity
  have hK₀ : (0 : ℝ) < K := by exact_mod_cast hK
  have hJ' : 2 * (J : ℝ) ≤ K := by exact_mod_cast hJ
  have hterm (j : ℕ) (hj : j ∈ range J) : G j ^ (2 * b) ≤ (2 / c * (K : ℝ)⁻¹) ^ b := by
    have hjJ := mem_range.1 hj
    have hjK : j ≤ K := by omega
    have hjJ' : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
    rw [Real.rpow_mul (h.pos j hjK).le, Real.rpow_two]
    refine Real.rpow_le_rpow (sq_nonneg _) ?_ hb
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    have : G j ^ 2 * (c * K) ≤ G j ^ 2 * (2 * (c * (K - j : ℝ))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith [h.sq_mul_le_one hjK]
  calc _ ≤ (J : ℝ) * (2 / c * (K : ℝ)⁻¹) ^ b := by
        simpa using sum_le_card_nsmul _ _ _ hterm
    _ ≤ K * (2 / c * (K : ℝ)⁻¹) ^ b := by
        gcongr
        linarith [J.cast_nonneg (α := ℝ)]
    _ = (2 / c) ^ b * (K : ℝ) ^ (1 - b) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK₀.le,
          Real.rpow_sub hK₀, Real.rpow_one]
        ring

/-- The forward sum `T_n m ≤ B_p m_{n+1}` in the proof of Supplement `lem:young-constants`, for a
kernel with `∑_{j ≤ n} θ_j t^{-(n+1-j)} ≤ B_p`. -/
theorem sum_kernel_mul_comparisonWeight_le (h : IsCouplingSlope G K c gbar)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (ht₁ : t ≤ 1) (hw : 0 ≤ w) {n : ℕ} (hn : n < K) {θ : ℕ → ℝ} {Bp : ℝ}
    (hθ : ∀ j ≤ n, 0 ≤ θ j) (hB : ∑ j ∈ range (n + 1), θ j / t ^ (n + 1 - j) ≤ Bp) :
    ∑ j ∈ range (n + 1), θ j * comparisonWeight Λ t w G j ≤
      Bp * comparisonWeight Λ t w G (n + 1) := by
  have hm : 0 ≤ comparisonWeight Λ t w G (n + 1) := by
    have := h.pos _ hn
    unfold comparisonWeight
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB hm)
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  have hjn := Nat.le_of_lt_succ (mem_range.1 hj)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hθ j hjn)
  rw [le_div_iff₀ (by positivity), comparisonWeight, comparisonWeight, add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc _ (t ^ j), ← pow_add, show j + (n + 1 - j) = n + 1 by omega]
    gcongr
    omega
  · refine (mul_le_of_le_one_right (mul_nonneg (h.pos j (by omega)).le hw)
      (pow_le_one₀ ht.le ht₁)).trans ?_
    exact mul_le_mul_of_nonneg_right (h.mono j _ (by omega) hn) hw

/-- The backward sum `ĝ_n² ∑_{i > n} m_i ≤ B_g m_{n+1}` in the proof of Supplement
`lem:young-constants`, with `B_g = (1 - t)^{-2} + 1 + 2 / c_g`. -/
theorem sq_mul_sum_comparisonWeight_le (h : IsCouplingSlope G K c gbar)
    (hΛ : 0 ≤ Λ) (ht : 0 < t) (ht₁ : t < 1) (hw : 0 ≤ w) {n : ℕ} (hn : n < K) :
    G n ^ 2 * ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j ≤
      ((1 - t)⁻¹ ^ 2 + 1 + 2 / c) * comparisonWeight Λ t w G (n + 1) := by
  have hc := h.slope_pos
  have hG := h.pos n hn.le
  have hG₁ := (h.le_bound n hn.le).trans h.bound_le_one
  have hG' := h.pos _ hn
  -- The geometric part, with `ĝ_n² ≤ 1`.
  have hgeom : G n ^ 2 * ∑ j ∈ Ioc n K, Λ * (j + 1) * t ^ j ≤
      (1 - t)⁻¹ ^ 2 * (Λ * ((n + 1 : ℕ) + 1) * t ^ (n + 1)) := by
    refine (mul_le_of_le_one_left (sum_nonneg fun j _ ↦ by positivity)
      (pow_le_one₀ hG.le hG₁)).trans ?_
    have := mul_le_mul_of_nonneg_left (sum_Ioc_mul_pow_le ht ht₁ n K) hΛ
    rw [mul_sum] at this
    calc _ = ∑ j ∈ Ioc n K, Λ * ((j + 1) * t ^ j) := by simp only [mul_assoc]
      _ ≤ _ := this
      _ = _ := by push_cast; ring
  -- The sum of the couplings, using one factor `ĝ_n` for the slope.
  have hcoupling : G n ^ 2 * ∑ j ∈ Ioc n K, G j ≤ (1 + 2 / c) * G (n + 1) :=
    calc _ ≤ G n ^ 2 * (1 + 2 * √((K - n : ℝ) / c)) := by gcongr; exact h.sum_Ioc_le hn
      _ = (G n + 2 * (G n * √((K - n : ℝ) / c))) * G n := by ring
      _ ≤ (1 + 2 * (1 / c)) * G (n + 1) := by
        gcongr
        · exact h.mul_sqrt_le hn.le
        · exact h.mono n _ n.le_succ hn
      _ = _ := by ring
  have hgeom₀ : 0 ≤ Λ * ((n + 1 : ℕ) + 1) * t ^ (n + 1) := by positivity
  simp only [comparisonWeight, sum_add_distrib, ← sum_mul]
  calc _ = G n ^ 2 * ∑ j ∈ Ioc n K, Λ * (j + 1) * t ^ j +
        G n ^ 2 * (∑ j ∈ Ioc n K, G j) * w := by ring
    _ ≤ (1 - t)⁻¹ ^ 2 * (Λ * ((n + 1 : ℕ) + 1) * t ^ (n + 1)) +
        (1 + 2 / c) * G (n + 1) * w := by gcongr
    _ ≤ _ := by
      have h₁ : 0 ≤ (1 + 2 / c) * (Λ * ((n + 1 : ℕ) + 1) * t ^ (n + 1)) := by positivity
      have h₂ : 0 ≤ (1 - t)⁻¹ ^ 2 * (G (n + 1) * w) := by positivity
      linarith

end IsCouplingSlope

@[deprecated (since := "2027-01-01")]
alias IsCouplingSlope.sum_Ioc_mul_pow_le := sum_Ioc_mul_pow_le

/-- The weights are positive. -/
theorem IsCouplingSlope.comparisonWeight_pos (h : IsCouplingSlope G K c gbar) (hΛ : 0 < Λ)
    (ht : 0 < t) (hw : 0 ≤ w) {i : ℕ} (hi : i ≤ K) : 0 < comparisonWeight Λ t w G i := by
  have := h.pos i hi
  unfold comparisonWeight
  positivity

/-- The part `ĝ_i w` of a weight is at most the weight. -/
theorem mul_le_comparisonWeight (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (i : ℕ) :
    G i * w ≤ comparisonWeight Λ t w G i :=
  le_add_of_nonneg_left (by positivity)

/-- The individual bounds for the second family used in Supplement `eq:coupling-backward`.
They are assumed here (expected from `sec:family-comparison`). The sequence `zpol` is the
error on the fixed polynomial tests, set to `2 ĝ_j^a` below `J` in the source. -/
structure HasSecondComparisonBounds (G : ℕ → ℝ) (J K : ℕ) (a Cu Cz : ℝ)
    (u zpol : ℕ → ℝ) : Prop where
  /-- The weights of the second family are nonnegative through order `K`. -/
  second_nonneg : ∀ j ≤ K, 0 ≤ u j
  /-- The weights are at most `Cu ĝ_j^a` through order `K`. -/
  second_le : ∀ j ≤ K, u j ≤ Cu * G j ^ a
  /-- The individual errors below `J` are nonnegative. -/
  zpol_nonneg : ∀ j < J, 0 ≤ zpol j
  /-- The individual errors below `J` are at most `Cz ĝ_j^a`. -/
  zpol_le : ∀ j < J, zpol j ≤ Cz * G j ^ a

namespace HasSecondComparisonBounds

variable {J : ℕ} {a Cu Cz : ℝ} {u z : ℕ → ℝ}

/-- A factor of the second family can be moved into its weights `u_i`: with it, the constant `C_δ`
of Supplement `eq:affine-two-runs` for the second family does not enter the constant of the first
one, which `eq:coupling-smallness` makes small. -/
theorem const_mul (hX : HasSecondComparisonBounds G J K a Cu Cz u z) {C : ℝ} (hC : 0 ≤ C) :
    HasSecondComparisonBounds G J K a (C * Cu) Cz (fun i ↦ C * u i) z where
  second_nonneg j hj := mul_nonneg hC (hX.second_nonneg j hj)
  second_le j hj := (mul_le_mul_of_nonneg_left (hX.second_le j hj) hC).trans_eq (by ring)
  zpol_nonneg := hX.zpol_nonneg
  zpol_le := hX.zpol_le

/-- In Supplement `lem:young-constants`, the orders below `J` contribute at most
`Cu Cz (2 / c)^a w` to the second sum of `eq:coupling-backward`. -/
theorem sum_lt_le (hX : HasSecondComparisonBounds G J K a Cu Cz u z)
    (h : IsCouplingSlope G K c gbar) (hJ : 2 * J ≤ K) (ha : 0 ≤ a) (hw : (K : ℝ) ^ (1 - a) ≤ w)
    (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz) (n : ℕ) :
    ∑ j ∈ Ioc n K with j < J, u j * z j ≤ Cu * Cz * (2 / c) ^ a * w := by
  have hc := h.slope_pos
  have hJK {j : ℕ} (hj : j ∈ range J) : j < J ∧ j ≤ K := by
    have := mem_range.1 hj
    omega
  calc _ ≤ ∑ j ∈ range J, u j * z j :=
        sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_range.2 (mem_filter.1 hj).2)
          fun j hj _ ↦ mul_nonneg (hX.second_nonneg j (hJK hj).2) (hX.zpol_nonneg j (hJK hj).1)
    _ ≤ ∑ j ∈ range J, Cu * Cz * G j ^ (2 * a) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hG := h.pos j (hJK hj).2
        calc _ ≤ Cu * G j ^ a * (Cz * G j ^ a) := mul_le_mul (hX.second_le j (hJK hj).2)
              (hX.zpol_le j (hJK hj).1) (hX.zpol_nonneg j (hJK hj).1) (by positivity)
          _ = _ := by rw [two_mul, Real.rpow_add hG]; ring
    _ ≤ Cu * Cz * ((2 / c) ^ a * (K : ℝ) ^ (1 - a)) := by
        rw [← mul_sum]
        gcongr
        exact h.sum_rpow_lt_le hJ ha
    _ ≤ Cu * Cz * ((2 / c) ^ a * w) := by gcongr
    _ = _ := by ring

/-- From order `J` on, the sum of the second-family weights after `n` is bounded by
`Cu` times a bound for the sum of the powers `ĝ_j^a`, as in Supplement `lem:young-constants`. -/
theorem sum_second_le (hX : HasSecondComparisonBounds G J K a Cu Cz u z)
    {B : ℝ} (hCu : 0 ≤ Cu) (hB : ∑ j ∈ range (K + 1), G j ^ a ≤ B) (n : ℕ) :
    ∑ j ∈ Ioc n K with J ≤ j, u j ≤ Cu * B := by
  have hjK {j : ℕ} (hj : j ∈ range (K + 1)) : j ≤ K := Nat.le_of_lt_succ (mem_range.1 hj)
  calc _ ≤ ∑ j ∈ range (K + 1), u j :=
        sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ mem_range.2 (Nat.lt_succ_of_le (mem_Ioc.1 (mem_filter.1 hj).1).2))
          fun j hj _ ↦ hX.second_nonneg j (hjK hj)
    _ ≤ ∑ j ∈ range (K + 1), Cu * G j ^ a := sum_le_sum fun j hj ↦ hX.second_le j (hjK hj)
    _ ≤ Cu * B := by
        rw [← mul_sum]
        gcongr

end HasSecondComparisonBounds

/-- The bounds on the sequences of the forward comparison of two runs, in the form used by
Supplement `lem:young-constants` with the couplings `G i = ĝ_i` and the weights
`comparisonWeight Λ t w G`.

They are assumed here (expected from `eq:first-comparison`, `eq:coupling-backward` and the
individual estimates of the source). The kernel `P` includes the step coefficient `a_p`, and the
exponent `a` is `a_*` in the source. The constants `t`, `a`, `Bp`, `ag`, `Cu`, `Cz` and `Cf` are
meant to be independent of the couplings and of the orders `J` and `K`. -/
structure HasForwardComparisonBounds (G : ℕ → ℝ) (J K : ℕ) (Λ t w a Bp ag Cu Cz Cf : ℝ)
    (P : ℕ → ℕ → ℝ) (g u zpol f : ℕ → ℝ) : Prop where
  /-- The forward kernel is nonnegative. -/
  kernel_nonneg : ∀ n < K, ∀ j ≤ n, 0 ≤ P n j
  /-- The weighted row sums of the forward kernel, the number `a_p B_p` of the source. -/
  kernel_sum_le : ∀ n < K, ∑ j ∈ range (n + 1), P n j / t ^ (n + 1 - j) ≤ Bp
  /-- The coefficient of the coupling difference is nonnegative. -/
  coeff_nonneg : ∀ n < K, 0 ≤ g n
  /-- The coefficient of the coupling difference is at most `a_g ĝ_n²`. -/
  coeff_le : ∀ n < K, g n ≤ ag * G n ^ 2
  /-- The weights of the second family in the backward sum are nonnegative. -/
  second_nonneg : ∀ j ≤ K, 0 ≤ u j
  /-- The weights of the second family in the backward sum are at most `C ĝ_j^a`. -/
  second_le : ∀ j ≤ K, u j ≤ Cu * G j ^ a
  /-- The individual errors of the second family below `J` are nonnegative. -/
  zpol_nonneg : ∀ j < J, 0 ≤ zpol j
  /-- The individual errors of the second family below `J` are at most `C ĝ_j^a`. -/
  zpol_le : ∀ j < J, zpol j ≤ Cz * G j ^ a
  /-- The additive errors are at most a multiple of the next weight. In the source they contain a
  power of `log ĝ_n⁻²`, which the power of the logarithm in `Λ` has to absorb. -/
  error_le : ∀ n < K, f n ≤ Cf * comparisonWeight Λ t w G (n + 1)

namespace HasForwardComparisonBounds

variable {J : ℕ} {a Bp ag Cu Cz Cf Cδ E₀ B : ℝ} {P : ℕ → ℕ → ℝ} {g u zpol f : ℕ → ℝ}

/-- The four individual bounds used in Supplement `eq:coupling-backward` follow from the
bounds assumed for the forward comparison. -/
theorem secondBounds (h : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f) :
    HasSecondComparisonBounds G J K a Cu Cz u zpol where
  second_nonneg := h.second_nonneg
  second_le := h.second_le
  zpol_nonneg := h.zpol_nonneg
  zpol_le := h.zpol_le

/-- The hypothesis `hrow` of `uniform_comparison_weights`: the forward and the backward sum of the
weights, under the smallness condition Supplement `eq:coupling-smallness`. -/
theorem row_le (hX : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f)
    (h : IsCouplingSlope G K c gbar) (hΛ : 0 < Λ) (ht : 0 < t) (ht₁ : t < 1) (hw : 0 ≤ w)
    (hag : 0 ≤ ag) (hCδ : 0 ≤ Cδ) (hE₀ : 0 ≤ E₀)
    (hsmall : Bp + ag * Cδ * E₀ * ((1 - t)⁻¹ ^ 2 + 1 + 2 / c) ≤ 1 / 4) {n : ℕ} (hn : n < K) :
    (∑ j ∈ range (n + 1), P n j * comparisonWeight Λ t w G j) +
      g n * (Cδ * ∑ j ∈ Ioc n K, E₀ * comparisonWeight Λ t w G j) ≤
        comparisonWeight Λ t w G (n + 1) / 4 := by
  have hm (i : ℕ) (hi : i ≤ K) := h.comparisonWeight_pos hΛ ht hw hi
  have hforward := h.sum_kernel_mul_comparisonWeight_le hΛ.le ht ht₁.le hw hn
    (hX.kernel_nonneg n hn) (hX.kernel_sum_le n hn)
  have hsum₀ : 0 ≤ ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j :=
    sum_nonneg fun j hj ↦ (hm j (mem_Ioc.1 hj).2).le
  have hback : g n * (Cδ * ∑ j ∈ Ioc n K, E₀ * comparisonWeight Λ t w G j) ≤
      ag * Cδ * E₀ * (((1 - t)⁻¹ ^ 2 + 1 + 2 / c) * comparisonWeight Λ t w G (n + 1)) := by
    rw [← mul_sum]
    calc _ ≤ ag * G n ^ 2 * (Cδ * (E₀ * ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j)) := by
          gcongr
          exact hX.coeff_le n hn
      _ = ag * Cδ * E₀ * (G n ^ 2 * ∑ j ∈ Ioc n K, comparisonWeight Λ t w G j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (h.sq_mul_sum_comparisonWeight_le hΛ.le ht ht₁ hw hn) (by positivity)
  linarith [mul_le_mul_of_nonneg_right hsmall (hm _ hn).le]

/-- The part of Supplement `eq:coupling-backward` from the second family below `J` is
`O(w)` under the forward comparison bounds. -/
theorem sum_lt_le (hX : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f)
    (h : IsCouplingSlope G K c gbar) (hJ : 2 * J ≤ K) (ha : 0 ≤ a) (hw : (K : ℝ) ^ (1 - a) ≤ w)
    (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz) (n : ℕ) :
    ∑ j ∈ Ioc n K with j < J, u j * zpol j ≤ Cu * Cz * (2 / c) ^ a * w :=
  hX.secondBounds.sum_lt_le h hJ ha hw hCu hCz n

/-- The hypothesis `hold` of `uniform_comparison_weights`: the contribution of the orders below `J`
and the additive errors. -/
theorem old_le (hX : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f)
    (h : IsCouplingSlope G K c gbar) (hJ : 2 * J ≤ K) (ha : 0 ≤ a) (hΛ : 0 ≤ Λ) (ht : 0 ≤ t)
    (hw : (K : ℝ) ^ (1 - a) ≤ w) (hag : 0 ≤ ag) (hCδ : 0 ≤ Cδ) (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz)
    {n : ℕ} (hn : n < K) :
    g n * (Cδ * ∑ j ∈ Ioc n K with j < J, u j * zpol j) + f n ≤
      (ag * Cδ * (Cu * Cz * (2 / c) ^ a) + Cf) * comparisonWeight Λ t w G (n + 1) := by
  have hc := h.slope_pos
  have hw₀ : 0 ≤ w := (Real.rpow_nonneg K.cast_nonneg _).trans hw
  have hG := (h.pos _ hn).le
  have hg₀ := hX.coeff_nonneg n hn
  have hg : g n ≤ ag * G (n + 1) :=
    (hX.coeff_le n hn).trans (mul_le_mul_of_nonneg_left (h.sq_le_succ hn) hag)
  rw [add_mul]
  refine add_le_add ?_ (hX.error_le n hn)
  calc _ ≤ g n * (Cδ * (Cu * Cz * (2 / c) ^ a * w)) := by
        gcongr
        exact hX.sum_lt_le h hJ ha hw hCu hCz n
    _ ≤ ag * G (n + 1) * (Cδ * (Cu * Cz * (2 / c) ^ a * w)) := by gcongr
    _ = ag * Cδ * (Cu * Cz * (2 / c) ^ a) * (G (n + 1) * w) := by ring
    _ ≤ _ := by
        gcongr
        exact mul_le_comparisonWeight hΛ ht _

/-- The weights of the second family at the orders from `J` on have a bounded sum, by the sum of the
powers `ĝ_j^a` in the proof of Supplement `lem:young-constants`. -/
theorem sum_second_le (hX : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f)
    (hCu : 0 ≤ Cu) (hB : ∑ j ∈ range (K + 1), G j ^ a ≤ B) (n : ℕ) :
    ∑ j ∈ Ioc n K with J ≤ j, u j ≤ Cu * B :=
  hX.secondBounds.sum_second_le hCu hB n

/-- The hypothesis `hlate` of `uniform_comparison_weights`: the contribution of the orders from `J`
on, per unit of the trial bound. One factor `ĝ_n` gives the small factor `gbar`. -/
theorem late_le (hX : HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f)
    (h : IsCouplingSlope G K c gbar) (hΛ : 0 ≤ Λ) (ht : 0 ≤ t) (hw : 0 ≤ w) (hag : 0 ≤ ag)
    (hCδ : 0 ≤ Cδ) (hCu : 0 ≤ Cu) (hB : ∑ j ∈ range (K + 1), G j ^ a ≤ B) {n : ℕ} (hn : n < K) :
    g n * (Cδ * ∑ j ∈ Ioc n K with J ≤ j, u j * w) ≤
      ag * Cδ * (Cu * B) * gbar * comparisonWeight Λ t w G (n + 1) := by
  have hB₀ : 0 ≤ B := (sum_nonneg fun j hj ↦
    Real.rpow_nonneg (h.pos j (Nat.le_of_lt_succ (mem_range.1 hj))).le _).trans hB
  have hsum := hX.sum_second_le hCu hB n
  have hG := (h.pos n hn.le).le
  have hG' := (h.pos _ hn).le
  have hgbar := hG.trans (h.le_bound n hn.le)
  have hg₀ := hX.coeff_nonneg n hn
  have hg : g n ≤ ag * (gbar * G (n + 1)) := by
    refine (hX.coeff_le n hn).trans ?_
    rw [sq]
    gcongr
    · exact h.le_bound n hn.le
    · exact h.mono n _ n.le_succ hn
  rw [← sum_mul]
  calc _ ≤ g n * (Cδ * (Cu * B * w)) := by gcongr
    _ ≤ ag * (gbar * G (n + 1)) * (Cδ * (Cu * B * w)) := by gcongr
    _ = ag * Cδ * (Cu * B) * gbar * (G (n + 1) * w) := by ring
    _ ≤ _ := by
        gcongr
        exact mul_le_comparisonWeight hΛ ht _

end HasForwardComparisonBounds

/-- The three numerical hypotheses of `uniform_comparison_weights` for the weights of Supplement
`eq:comparison-scales`, and the positivity of the weights.

The constants `A` and `Cη` depend only on the slope `c`, the exponent `a` (`a_*` in the source)
and the constants of the sequences. They precede the couplings, the orders `J` and `K`, and the
numbers `Λ` and `w`. The bounds on the sequences are the hypothesis `HasForwardComparisonBounds`,
and `hsmall` is `eq:coupling-smallness`, also assumed here. -/
theorem exists_comparisonWeight_bounds {c a t Cu Cz ag Cδ E₀ Bp : ℝ} (hc : 0 < c) (ha : 2 < a)
    (ht : 0 < t) (ht₁ : t < 1) (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz) (hag : 0 ≤ ag) (hCδ : 0 ≤ Cδ)
    (hE₀ : 0 ≤ E₀)
    (hsmall : Bp + ag * Cδ * E₀ * ((1 - t)⁻¹ ^ 2 + 1 + 2 / c) ≤ 1 / 4) :
    ∃ A Cη : ℝ, 0 ≤ A ∧ 0 ≤ Cη ∧ ∀ {G : ℕ → ℝ} {K : ℕ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ {J : ℕ}, 2 * J ≤ K → ∀ {Λ : ℝ}, 0 < Λ → ∀ {w : ℝ}, (K : ℝ) ^ (1 - a) ≤ w →
      ∀ {P : ℕ → ℕ → ℝ} {g u zpol f : ℕ → ℝ} {Cf : ℝ},
      HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f →
      (∀ i ≤ K, 0 < comparisonWeight Λ t w G i) ∧
      (∀ n < K, (∑ j ∈ range (n + 1), P n j * comparisonWeight Λ t w G j) +
        g n * (Cδ * ∑ j ∈ Ioc n K, E₀ * comparisonWeight Λ t w G j) ≤
          comparisonWeight Λ t w G (n + 1) / 4) ∧
      (∀ n < K, g n * (Cδ * ∑ j ∈ Ioc n K with j < J, u j * zpol j) + f n ≤
        (A + Cf) * comparisonWeight Λ t w G (n + 1)) ∧
      ∀ n < K, g n * (Cδ * ∑ j ∈ Ioc n K with J ≤ j, u j * w) ≤
        Cη * gbar * comparisonWeight Λ t w G (n + 1) := by
  obtain ⟨B, hB, hsum⟩ := IsCouplingSlope.exists_sum_rpow_le hc ha
  refine ⟨ag * Cδ * (Cu * Cz * (2 / c) ^ a), ag * Cδ * (Cu * B), by positivity, by positivity, ?_⟩
  intro G K gbar h J hJ Λ hΛ w hw P g u zpol f Cf hX
  have hw₀ : 0 ≤ w := (Real.rpow_nonneg K.cast_nonneg _).trans hw
  exact ⟨fun i hi ↦ h.comparisonWeight_pos hΛ ht hw₀ hi,
    fun n hn ↦ hX.row_le h hΛ ht ht₁ hw₀ hag hCδ hE₀ hsmall hn,
    fun n hn ↦ hX.old_le h hJ (by linarith) hΛ.le ht.le hw hag hCδ hCu hCz hn,
    fun n hn ↦ hX.late_le h hΛ.le ht.le hw₀ hag hCδ hCu (hsum h) hn⟩

/-- The conclusion of `uniform_comparison_weights` for the weights of Supplement
`eq:comparison-scales`: the closing condition for the endpoint errors and the strict trial bound
for the forward errors (`ForwardComparison.IsStrictBound`).

The constants `A` and `Cη` are those of `exists_comparisonWeight_bounds`, under the same
hypotheses. One then chooses `E`, next `Z`, and last the bound `gbar` on the couplings, so that
`Cη gbar Z ≤ 1 / 4`. -/
theorem exists_comparisonWeight_strict_bound {c a t Cu Cz ag Cδ E₀ Bp : ℝ} (hc : 0 < c)
    (ha : 2 < a) (ht : 0 < t) (ht₁ : t < 1) (hCu : 0 ≤ Cu) (hCz : 0 ≤ Cz) (hag : 0 ≤ ag)
    (hCδ : 0 ≤ Cδ) (hE₀ : 0 ≤ E₀)
    (hsmall : Bp + ag * Cδ * E₀ * ((1 - t)⁻¹ ^ 2 + 1 + 2 / c) ≤ 1 / 4) :
    ∃ A Cη : ℝ, 0 ≤ A ∧ 0 ≤ Cη ∧ ∀ {B Cf E Z η : ℝ}, 0 ≤ Cf → 2 * (A + Cf) + 1 ≤ E →
      2 + 4 * B * (1 + E) ≤ Z → 0 ≤ Z → η * Z ≤ 1 / 4 →
      ∀ {G : ℕ → ℝ} {K : ℕ} {gbar : ℝ}, IsCouplingSlope G K c gbar → Cη * gbar ≤ η →
      ∀ {J : ℕ}, 2 * J ≤ K → ∀ {Λ : ℝ}, 0 < Λ → ∀ {w : ℝ}, (K : ℝ) ^ (1 - a) ≤ w →
      ∀ {P : ℕ → ℕ → ℝ} {g u zpol f : ℕ → ℝ},
      HasForwardComparisonBounds G J K Λ t w a Bp ag Cu Cz Cf P g u zpol f →
      1 + 4 * (B * (1 + E) + η * Z) ≤ Z ∧
      ∀ n < K, (∑ j ∈ range (n + 1), P n j * (E * comparisonWeight Λ t w G j)) +
        g n * (Cδ * ∑ j ∈ Ioc n K, (E₀ * (E * comparisonWeight Λ t w G j) +
          u j * (if j < J then zpol j else Z * w))) + f n <
        E * comparisonWeight Λ t w G (n + 1) := by
  obtain ⟨A, Cη, hA, hCη, hbounds⟩ :=
    exists_comparisonWeight_bounds hc ha ht ht₁ hCu hCz hag hCδ hE₀ hsmall
  refine ⟨A, Cη, hA, hCη, ?_⟩
  intro B Cf E Z η hCf hE hZ hZ₀ hηZ G K gbar h hη J hJ Λ hΛ w hw P g u zpol f hX
  obtain ⟨hm, hrow, hold, hlate⟩ := hbounds h hJ hΛ hw hX
  exact uniform_comparison_weights (add_nonneg hA hCf) hE hZ hηZ hZ₀ hm hrow hold fun n hn ↦
    (hlate n hn).trans (mul_le_mul_of_nonneg_right hη (hm _ hn).le)

namespace ComparisonScales

variable (S : ComparisonScales)

/-- The base of `Λ` in Supplement `eq:comparison-scales` is at least one. -/
private theorem one_le_one_add_log (K : ℕ) : 1 ≤ 1 + Real.log ((K : ℝ) + 2) :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)]))

/-- `Λ > 0` in Supplement `eq:comparison-scales`: the condition on `Λ` in
`exists_comparisonWeight_bounds`. -/
theorem logFactor_pos (K : ℕ) : 0 < S.logFactor K :=
  Real.rpow_pos_of_pos (one_pos.trans_le (one_le_one_add_log K)) _

/-- `K^{1 - a_*} ≤ w` when the power of the logarithm in `Λ` is nonnegative: the condition on `w`
in `exists_comparisonWeight_bounds`. Supplement `eq:comparison-scales` takes this power
sufficiently large. -/
theorem rpow_le_comparisonRate (hS : 0 ≤ S.logPower) (K : ℕ) :
    (K : ℝ) ^ (1 - S.aStar) ≤ S.comparisonRate K :=
  le_mul_of_one_le_left (Real.rpow_nonneg K.cast_nonneg _)
    (Real.one_le_rpow (one_le_one_add_log K) hS)

/-- The geometric tail over a retained interval in the proof of Supplement `lem:young-constants`:
with `d_K = C (1 + log K)`, the number `D e^{-η H / d_K}` is at most `w` for large `K`. -/
theorem eventually_mul_rpow_le_comparisonRate (D : ℝ) {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ K : ℕ in atTop, D * Real.exp (-η / (C * (1 + Real.log K))) ^ S.intervalLength K ≤
      S.comparisonRate K := by
  have hα := S.α_pos
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le 1 (half_pos hα)
  have hA₀ : 0 < A := by
    have := hA 1 le_rfl
    rw [Real.rpow_one, Real.one_rpow, mul_one] at this
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + 2 by norm_num)]
  filter_upwards [S.eventually_mul_exp_neg_rpow_le_comparisonRate (half_pos hα)
    (show 0 < η / (8 * C * A) by positivity) (|D| * Real.exp (η / C)),
    eventually_ge_atTop 1] with K hK hK₁
  have hK₁' : (1 : ℝ) ≤ K := by exact_mod_cast hK₁
  have hK₀ : (0 : ℝ) < K := one_pos.trans_le hK₁'
  have hlog := Real.log_nonneg hK₁'
  have hlogA : 1 + Real.log K ≤ A * (K : ℝ) ^ (S.α / 2) := by
    have := hA K hK₁'
    rw [Real.rpow_one] at this
    linarith [Real.log_le_log hK₀ (show (K : ℝ) ≤ K + 2 by linarith)]
  -- Half of the power `K^α` absorbs the logarithm.
  have hmain : η / (8 * C * A) * (K : ℝ) ^ (S.α / 2) ≤
      η / (C * (1 + Real.log K)) * ((K : ℝ) ^ S.α / 8) := by
    have hx : 0 < (K : ℝ) ^ (S.α / 2) := by positivity
    calc _ = η / (C * (A * (K : ℝ) ^ (S.α / 2))) *
          ((K : ℝ) ^ (S.α / 2) * (K : ℝ) ^ (S.α / 2) / 8) := by field_simp
      _ ≤ η / (C * (1 + Real.log K)) * ((K : ℝ) ^ (S.α / 2) * (K : ℝ) ^ (S.α / 2) / 8) := by
          gcongr
      _ = _ := by rw [← Real.rpow_add hK₀, add_halves]
  have hfloor : η / (C * (1 + Real.log K)) * ((K : ℝ) ^ S.α / 8) ≤
      η / (C * (1 + Real.log K)) * S.intervalLength K + η / C := by
    have h₁ : η / (C * (1 + Real.log K)) ≤ η / C := by
      gcongr
      exact le_mul_of_one_le_right hC.le (by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (S.lt_intervalLength_add_one K).le
      (show 0 ≤ η / (C * (1 + Real.log K)) by positivity)
    linarith
  calc _ ≤ |D| * Real.exp (-η / (C * (1 + Real.log K))) ^ S.intervalLength K := by
        gcongr
        exact le_abs_self D
    _ ≤ |D| * Real.exp (η / C + -(η / (8 * C * A)) * (K : ℝ) ^ (S.α / 2)) := by
        rw [← Real.exp_nat_mul]
        gcongr
        rw [neg_div]
        linarith
    _ ≤ S.comparisonRate K := by rwa [Real.exp_add, ← mul_assoc]

end ComparisonScales

end CoreLean.WilsonLoop
