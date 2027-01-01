module

public import CoreLean.WilsonLoop.Proof.ComparisonTubeLog
public import CoreLean.WilsonLoop.Proof.ComparisonDecay
import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds

/-!
# Fresh errors and the forward sum at late orders

## Main statements

* `eventually_logFactor_mul_succ_pow_le` bounds the geometric part of `m_{n+1}` by `w`.
* `eventually_comparisonWeight_succ_le` bounds `m_{n+1}` by `2w` when `G (n+1) ≤ 1`.
* `eventually_fresh_error_le` bounds the fresh error `σ_n` of Supplement `eq:fresh-distance`
  with an arbitrarily small coefficient of the bound on the coupling difference.
* `eventually_sum_kernel_mul_le` bounds the forward sum `T_n e` at the rate `w`.

## Implementation notes

The estimates apply for `K ≤ 4 n` and `n < K`. The rate `w` is `S.comparisonRate K` and
`Λ` is `S.logFactor K`. The coupling threshold precedes the cutoff and the trial bounds.
The condition `R.tube.t ≤ K` holds eventually for each fixed target coupling.

## References

Supplement `eq:fresh-distance`, `prop:two-run-density-step`, `eq:two-run-density-step`,
`eq:comparison-scales`, `lem:young-constants`. [WL] `eq:tube-couplings`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter Finset

variable (S : ComparisonScales)

/-- The geometric part of the next weight of Supplement `eq:comparison-scales` is at most
`w` on the late orders of `lem:young-constants`. -/
theorem eventually_logFactor_mul_succ_pow_le {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ 4 * n → n < K →
      S.logFactor K * (n + 2) * t ^ (n + 1) ≤ S.comparisonRate K := by
  filter_upwards [S.eventually_logFactor_mul_pow_le_comparisonRate ht.le ht' 2 1] with K hK n hn hnK
  have h := hK (n + 1) (by omega)
  rw [Real.rpow_one, mul_comm _ (S.logFactor K)] at h
  have hΛ := S.logFactor_nonneg K
  have : (n : ℝ) + 2 ≤ 2 * K := by exact_mod_cast (by omega : n + 2 ≤ 2 * K)
  exact le_trans (by gcongr) h

/-- On the late orders of Supplement `lem:young-constants`, the next weight `m_{n+1}` of
`eq:comparison-scales` is at most `2w` whenever the next coupling is at most one. -/
theorem eventually_comparisonWeight_succ_le {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K ≤ 4 * n → n < K → ∀ G : ℕ → ℝ, G (n + 1) ≤ 1 →
      comparisonWeight (S.logFactor K) t (S.comparisonRate K) G (n + 1) ≤
        2 * S.comparisonRate K := by
  filter_upwards [S.eventually_logFactor_mul_succ_pow_le ht ht'] with K hK n hn hnK G hG
  rw [comparisonWeight, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, two_mul]
  exact add_le_add (hK n hn hnK) (mul_le_of_le_one_left (S.comparisonRate_nonneg K) hG)

/-- The geometric part of Supplement `eq:fresh-distance` is at most `w` for large `K`,
uniformly in tubes with a common upper slope bound in [WL] `eq:tube-couplings`. -/
private theorem eventually_log_ref_rpow_mul_pow_le {p b t : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ S.logPower) (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ {L : ℕ} {P : ParameterConstants L} (R : P.TubeSetting),
      R.K = K → R.tube.t ≤ K → P.bUpp ≤ b → ∀ n : ℕ, K ≤ 4 * n →
      Real.log (R.ref n ^ (-2 : ℤ)) ^ p * t ^ n ≤ S.comparisonRate K := by
  filter_upwards
    [S.eventually_logFactor_mul_pow_le_comparisonRate ht.le ht' ((1 + Real.log (2 + b)) ^ p) 0]
    with K hK L P R hRK hcut hb' n hn
  subst K
  have h := hK n hn
  rw [Real.rpow_zero, mul_one] at h
  have hlogK : (1 : ℝ) ≤ 1 + Real.log (R.K + 2) :=
    le_add_of_nonneg_right (Real.log_nonneg
      (le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two))
  have hlogb := Real.log_nonneg (le_add_of_le_of_nonneg one_le_two hb.le)
  have hlog : Real.log (R.ref n ^ (-2 : ℤ)) ≤
      (1 + Real.log (2 + b)) * (1 + Real.log (R.K + 2)) := by
    have := P.bUpp_pos
    refine (R.log_ref_le_log_cutoff hcut n).trans ?_
    gcongr
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.le n)) h
  refine (Real.rpow_le_rpow (zero_le_two.trans (R.two_le_log_ref n)) hlog hp).trans ?_
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hlogK)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogK hp') (by positivity)

/-- In the coupling term of Supplement `eq:fresh-distance`, one power of the coupling
controls the square root in the assumed backward estimate of `lem:young-constants`.
The other power absorbs the logarithm. -/
private theorem log_ref_rpow_mul_sq_mul_abs_le {K n : ℕ} {G : ℕ → ℝ}
    {p c gbar ε r w B δ : ℝ} (h : IsCouplingSlope G K c gbar) (hn : n ≤ K)
    (hlog : 0 ≤ Real.log (G n ^ (-2 : ℤ)))
    (hsmall : G n * Real.log (G n ^ (-2 : ℤ)) ^ p * (2 + 1 / c) ≤ ε)
    (hw : 0 ≤ w) (hr : r ≤ w) (hB : 0 ≤ B)
    (hδ : |δ| ≤ B * (r + (1 + √(((K : ℝ) - n) / c)) * w)) :
    Real.log (G n ^ (-2 : ℤ)) ^ p * (G n ^ 2 * |δ|) ≤ ε * B * w := by
  have hG := (h.pos n hn).le
  set d := √(((K : ℝ) - n) / c)
  set A := Real.log (G n ^ (-2 : ℤ)) ^ p
  have hA : 0 ≤ A := Real.rpow_nonneg hlog _
  have hdist : G n * (2 + d) ≤ 2 + 1 / c := by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left zero_le_two
      ((h.le_bound n hn).trans h.bound_le_one)) (h.mul_sqrt_le hn)
  calc
    A * (G n ^ 2 * |δ|) ≤ A * (G n ^ 2 * (B * (w + (1 + d) * w))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hδ.trans ?_) (sq_nonneg _)) hA
      gcongr
    _ = G n * A * (G n * (2 + d)) * B * w := by ring
    _ ≤ G n * A * (2 + 1 / c) * B * w := by gcongr
    _ ≤ ε * B * w := by gcongr

/-- The fresh error of Supplement `eq:fresh-distance` in `eq:two-run-density-step`, with
`t` in place of `q_*` and `p` the logarithmic exponent `c_σ`. The bound on `|δ|` is assumed
here (expected from `eq:coupling-backward` and the trial bounds in `lem:young-constants`).
The coefficient of its prefactor `B` can be made arbitrarily small uniformly in `B`. -/
theorem eventually_fresh_error_le {p c b t ε : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ S.logPower) (hc : 0 < c) (hb : 0 < b)
    (ht : 0 < t) (ht' : t < 1) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {L : ℕ} {P : ParameterConstants L} (R : P.TubeSetting),
      R.K = K → R.tube.t ≤ K → R.tube.gbar ≤ γ → c ≤ P.bLow → P.bUpp ≤ b →
      ∀ n : ℕ, K ≤ 4 * n → n < K → ∀ B δ : ℝ, 0 ≤ B →
      |δ| ≤ B * (S.logFactor K * (n + 2) * t ^ (n + 1) +
        (1 + √(((K : ℝ) - n) / c)) * S.comparisonRate K) →
      Real.log (R.ref n ^ (-2 : ℤ)) ^ p * (t ^ n + R.ref n ^ 2 * |δ|) ≤
        (1 + ε * B) * S.comparisonRate K := by
  have hlim := (tendsto_couplingThreshold 1 p).mul_const (2 + 1 / c)
  rw [zero_mul] at hlim
  obtain ⟨γ, hγ, hsmall⟩ :=
    eventually_nhdsGT_iff_exists_forall_le.mp (hlim.eventually_le_const hε)
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [S.eventually_log_ref_rpow_mul_pow_le hp hp' hb ht ht',
    S.eventually_logFactor_mul_succ_pow_le ht ht']
    with K hgeom hnext L P R hRK hcut hg hc' hb' n hn hnK B δ hB hδ
  subst K
  have hslope := R.isCouplingSlope_ref.mono_slope hc hc'
  have hs := hsmall (R.ref n) (R.ref_pos n) ((R.tube.ref_le_gbar _).trans hg)
  rw [couplingThreshold, one_mul] at hs
  rw [mul_add, add_mul, one_mul]
  exact add_le_add (hgeom R rfl hcut hb' n hn)
    (log_ref_rpow_mul_sq_mul_abs_le hslope hnK.le (zero_le_two.trans (R.two_le_log_ref n))
      hs (S.comparisonRate_nonneg _) (hnext n hn hnK) hB hδ)

/-- The forward sum `T_n e` in Supplement `eq:two-run-density-step` at late orders.
The trial bound `e_i ≤ U m_i` and the nonnegative row with its weighted sum bound are
assumed here (expected from `lem:young-constants` and `lem:two-run-recursion`). -/
theorem eventually_sum_kernel_mul_le {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ {c gbar : ℝ} {G : ℕ → ℝ}, IsCouplingSlope G K c gbar →
      ∀ n : ℕ, K ≤ 4 * n → n < K →
      ∀ (e θ : ℕ → ℝ) (U B : ℝ), 0 ≤ U →
      (∀ i ≤ n, e i ≤ U * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G i) →
      (∀ i ≤ n, 0 ≤ θ i) → (∑ i ∈ range (n + 1), θ i / t ^ (n + 1 - i)) ≤ B →
      ∑ i ∈ range (n + 1), θ i * e i ≤ 2 * B * U * S.comparisonRate K := by
  filter_upwards [S.eventually_comparisonWeight_succ_le ht ht']
    with K hnext c gbar G h n hn hnK e θ U B hU he hθ hB
  have hw := S.comparisonRate_nonneg K
  have hB₀ : 0 ≤ B := le_trans (sum_nonneg fun i hi ↦
    div_nonneg (hθ i (Nat.le_of_lt_succ (mem_range.mp hi))) (pow_nonneg ht.le _)) hB
  have hm := hnext n hn hnK G ((h.le_bound _ hnK).trans h.bound_le_one)
  have hrow := h.sum_kernel_mul_comparisonWeight_le (S.logFactor_nonneg K) ht ht'.le hw hnK
    hθ hB
  calc
    _ ≤ U * ∑ i ∈ range (n + 1), θ i *
        comparisonWeight (S.logFactor K) t (S.comparisonRate K) G i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi ↦ ?_
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [mul_left_comm U]
      exact mul_le_mul_of_nonneg_left (he i hin) (hθ i hin)
    _ ≤ U * (B * (2 * S.comparisonRate K)) :=
      mul_le_mul_of_nonneg_left (hrow.trans (mul_le_mul_of_nonneg_left hm hB₀)) hU
    _ = _ := by ring

end CoreLean.WilsonLoop.ComparisonScales
