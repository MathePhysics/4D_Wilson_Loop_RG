module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# Coupling sums for attached insertions

## Main results

`exists_sum_exp_neg_cubeSize_le` and `exists_sum_exp_neg_cutoffRadius_le` bound the losses
of Supplement `prop:attached` (ii), (iv). The two corollaries give the rate of the cross
species and the product of the carrying factors of `eq:carry-rates`.

## Implementation notes

Use the lower edge of the tube at each scale, also for the upper history defining the
cubes. Counting backwards from the stopping step gives a progression of slope at least
`bLow`, so no packing factor depending on the window width is needed. All bounds apply to
arbitrary subsets of the steps, including step zero.

## References

Supplement `prop:attached`, `eq:carry-rates`, `eq:cross-carry`; [WL] `lem:tube-cubes`,
`eq:stopping-coupling`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace Real

variable {c b q X η : ℝ}

/-- The inverse-square majorant in the coupling sum of Supplement `prop:attached` (ii). -/
theorem exp_neg_log_rpow_le_inv_sq (hc : 0 < c) (hq : 1 < q) (hX : 1 < X)
    (h : 2 ≤ c * log X ^ (q - 1)) {u : ℝ} (hu : X ≤ u) :
    exp (-(c * log u ^ q)) ≤ (u ^ 2)⁻¹ := by
  have hX₀ := zero_lt_one.trans hX
  have hlog := log_pos (hX.trans_le hu)
  have h₂ := h.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (log_pos hX).le (log_le_log hX₀ hu) (sub_nonneg.mpr hq.le)) hc.le)
  have hmul := mul_le_mul_of_nonneg_right h₂ hlog.le
  rw [mul_assoc, ← rpow_add_one hlog.ne', sub_add_cancel] at hmul
  refine (exp_le_exp.mpr (neg_le_neg hmul)).trans_eq ?_
  rw [exp_neg, two_mul, exp_add, exp_log (hX₀.trans_le hu), sq]

/-- On a progression with positive step, inverse squares after the first telescope
against successive differences of reciprocals (Supplement `prop:attached` (ii)). -/
private theorem sum_inv_sq_add_mul_le (hX : 0 < X) (hb : 0 < b) (N : ℕ) :
    ∑ n ∈ range N, ((X + b * n) ^ 2)⁻¹ ≤ (X ^ 2)⁻¹ + X⁻¹ / b := by
  cases N with
  | zero => simpa using (show 0 ≤ (X ^ 2)⁻¹ + X⁻¹ / b by positivity)
  | succ N =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero, add_comm]
    refine add_le_add le_rfl ?_
    let f (n : ℕ) := (X + b * n)⁻¹ / b
    calc
      _ ≤ ∑ n ∈ range N, (f n - f (n + 1)) := by
        refine sum_le_sum fun n _ ↦ ?_
        dsimp [f]
        push_cast
        field_simp
        nlinarith [sq_nonneg b]
      _ ≤ _ := by
        rw [sum_range_sub']
        exact (sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f])

/-- The coupling sum of Supplement `prop:attached` (ii) for any sequence above the
progression, with its explicit bound and summability. -/
theorem tsum_exp_neg_log_rpow_le (hc : 0 < c) (hq : 1 < q) (hX : 1 < X)
    (h : 2 ≤ c * log X ^ (q - 1)) (hb : 0 < b) {u : ℕ → ℝ}
    (hu : ∀ n, X + b * n ≤ u n) :
    Summable (fun n ↦ exp (-(c * log (u n) ^ q))) ∧
    ∑' n, exp (-(c * log (u n) ^ q)) ≤ (X ^ 2)⁻¹ + X⁻¹ / b := by
  have hX₀ := zero_lt_one.trans hX
  have hsum (N : ℕ) : ∑ n ∈ range N, exp (-(c * log (u n) ^ q)) ≤
      (X ^ 2)⁻¹ + X⁻¹ / b := by
    refine le_trans (sum_le_sum fun n _ ↦ ?_) (sum_inv_sq_add_mul_le hX₀ hb N)
    refine (exp_neg_log_rpow_le_inv_sq hc hq hX h
      ((le_add_of_nonneg_right (by positivity)).trans (hu n))).trans ?_
    gcongr
    exact hu n
  exact ⟨summable_of_sum_range_le (fun _ ↦ (exp_pos _).le) hsum,
    Real.tsum_le_of_sum_range_le (fun _ ↦ (exp_pos _).le) hsum⟩

/-- Uniform smallness for all slopes above a fixed positive lower bound
(Supplement `prop:attached` (ii)). -/
theorem eventually_tsum_exp_neg_log_rpow_le (hc : 0 < c) (hq : 1 < q)
    (hη : 0 < η) (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, ∀ b' : ℝ, b ≤ b' → ∀ u : ℕ → ℝ, (∀ n, X + b' * n ≤ u n) →
      Summable (fun n ↦ exp (-(c * log (u n) ^ q))) ∧
      ∑' n, exp (-(c * log (u n) ^ q)) ≤ η := by
  have hlim : Tendsto (fun X : ℝ ↦ (X ^ 2)⁻¹ + X⁻¹ / b) atTop (𝓝 0) := by
    simpa [inv_pow] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add
      (tendsto_inv_atTop_zero.div_const b)
  have hlog := ((tendsto_rpow_atTop (sub_pos.mpr hq)).comp tendsto_log_atTop).const_mul_atTop hc
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop 2,
    hlim.eventually_le_const hη] with X hX h hsmall
  intro b' hb' u hu
  exact (tsum_exp_neg_log_rpow_le hc hq hX h hb (u := u) fun n ↦
    le_trans (by gcongr) (hu n)).imp_right fun hsum ↦ hsum.trans hsmall

end Real

namespace CoreLean.WilsonLoop

variable {c q η bLow A₀ p₀ : ℝ} {r : ℕ}

/-- Supplement `prop:attached` (ii), coupling sum for a history up to the stopping step.
The threshold precedes the choice of tube class with the given slope bound. -/
theorem exists_sum_exp_neg_log_history_le (hc : 0 < c) (hq : 1 < q)
    (hη : 0 < η) (hb : 0 < bLow) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {𝔠 : TubeClass} (T : Tube 𝔠), bLow ≤ 𝔠.bLow →
      ∀ {K k jq : ℕ} {x : ℕ → ℝ}, T.IsHistory K k x →
      γ ^ (-2 : ℤ) ≤ T.stoppingCouplingInvSq jq →
      ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ k ∧ m + jq ≤ K) →
        ∑ m ∈ s, exp (-(c * log (x m) ^ q)) ≤ η := by
  obtain ⟨X, hX, hsmall⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (eventually_tsum_exp_neg_log_rpow_le hc hq hη hb)).exists
  have hX₀ := zero_lt_one.trans hX
  refine ⟨(√X)⁻¹, by positivity, ?_⟩
  intro 𝔠 T hclass K k jq x hx hγ s hs
  rw [inv_sqrt_zpow_neg_two hX₀.le, T.stoppingCouplingInvSq_eq_lower] at hγ
  obtain ⟨hsum, hle⟩ := hsmall T.b (hclass.trans T.bLow_le) (fun n ↦ X + T.b * n)
    (fun _ ↦ le_rfl)
  let j (m : ℕ) := K - (m + jq)
  have hinj : Set.InjOn j s := by
    intro m hm n hn he
    have := (hs m hm).2
    have := (hs n hn).2
    unfold j at he
    omega
  refine le_trans ?_ ((hsum.sum_le_tsum (s.image j) fun _ _ ↦ (exp_pos _).le).trans hle)
  rw [sum_image hinj]
  refine sum_le_sum fun m hm ↦ exp_le_exp.mpr (neg_le_neg ?_)
  have hu : X + T.b * j m ≤ x m := by
    refine le_trans (add_le_add_left hγ _) (le_trans ?_ (hx.lower_le m (hs m hm).1))
    rw [show K - m = jq + j m by have := (hs m hm).2; unfold j; omega, Tube.lower,
      Tube.lower, Nat.cast_add]
    exact le_of_eq (by ring)
  have h₁ : 1 < X + T.b * j m :=
    hX.trans_le (le_add_of_nonneg_right (mul_nonneg T.b_pos.le (Nat.cast_nonneg _)))
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (log_pos h₁).le
    (log_le_log (zero_lt_one.trans h₁) hu) (zero_lt_one.trans hq).le) hc.le

/-- The sum `S_R` of Supplement `eq:carry-rates`, uniformly in all settings with
exponent `r` and lower slope bound `bLow`. -/
theorem exists_sum_exp_neg_cubeSize_le (hc : 0 < c) (hη : 0 < η) (hr : 2 ≤ r)
    (hb : 0 < bLow) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {L : ℕ} {C : ParameterConstants L} (S : C.TubeSetting),
      C.r = r → bLow ≤ C.bLow → ∀ {jq : ℕ}, γ ^ (-2 : ℤ) ≤ S.tube.stoppingCouplingInvSq jq →
      ∀ s : Finset ℕ, (∀ m ∈ s, m + jq ≤ S.K) →
        ∑ m ∈ s, exp (-(c * S.cubeSystem.R m)) ≤ η := by
  obtain ⟨γ, hγ, h⟩ := exists_sum_exp_neg_log_history_le hc
    (show (1 : ℝ) < r by exact_mod_cast hr) hη hb
  refine ⟨γ, hγ, ?_⟩
  intro L C S he hclass jq hstop s hs
  subst r
  refine le_trans ?_ (h S.tube hclass (S.tube.isHistory_upper S.K) hstop s
    fun m hm ↦ ⟨by have := hs m hm; omega, hs m hm⟩)
  refine sum_le_sum fun m _ ↦ exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))
  rw [rpow_natCast, S.cubeSystem_R]
  exact StoppingData.log_pow_le_cubeSize (D := C.stoppingDataOf S.tube)
    (gbar := S.tube.gbar) _

/-- The cutoff part of the loss of rate in Supplement `prop:attached` (iv), at the
actual couplings of a history. -/
theorem exists_sum_exp_neg_cutoffRadius_le (hA : 0 < A₀) (hp : 1 < p₀)
    (hη : 0 < η) (hb : 0 < bLow) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {𝔠 : TubeClass} (T : Tube 𝔠), bLow ≤ 𝔠.bLow →
      ∀ {K k jq : ℕ} {x : ℕ → ℝ}, T.IsHistory K k x →
      γ ^ (-2 : ℤ) ≤ T.stoppingCouplingInvSq jq →
      ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ k ∧ m + jq ≤ K) →
        ∑ m ∈ s, exp (-cutoffRadius A₀ p₀ (√(x m))⁻¹ / 4) ≤ η := by
  obtain ⟨γ, hγ, h⟩ := exists_sum_exp_neg_log_history_le
    (show 0 < A₀ / 4 by positivity) hp hη hb
  refine ⟨γ, hγ, ?_⟩
  intro 𝔠 T hclass K k jq x hx hstop s hs
  refine le_trans (le_of_eq (sum_congr rfl fun m hm ↦ ?_)) (h T hclass hx hstop s hs)
  rw [cutoffRadius, log_inv_sq_inv_sqrt (hx.pos (hs m hm).1)]
  ring_nf

/-- One threshold for the total loss and the rate `λ_n` on any selection of operation
steps in Supplement `eq:cross-carry`. -/
theorem exists_cross_carry_rate_ge (hA : 0 < A₀) (hp : 1 < p₀) (hr : 2 ≤ r)
    (hb : 0 < bLow) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {L : ℕ} {C : ParameterConstants L} (S : C.TubeSetting),
      C.r = r → bLow ≤ C.bLow → ∀ {k jq : ℕ} {x : ℕ → ℝ}, S.tube.IsHistory S.K k x →
      γ ^ (-2 : ℤ) ≤ S.tube.stoppingCouplingInvSq jq →
      ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ k ∧ m + jq ≤ S.K) →
        (∑ m ∈ s, (exp (-cutoffRadius A₀ p₀ (√(x m))⁻¹ / 4) +
          exp (-(31 / 512 * (S.cubeSystem.R m : ℝ))))) ≤ 1 / 32 ∧
        31 / 32 ≤ 1 - ∑ m ∈ s, (exp (-cutoffRadius A₀ p₀ (√(x m))⁻¹ / 4) +
          exp (-(31 / 512 * (S.cubeSystem.R m : ℝ)))) := by
  obtain ⟨γ, hγ, h⟩ := exists_sum_exp_neg_cutoffRadius_le hA hp
    (show (0 : ℝ) < 1 / 64 by norm_num) hb
  obtain ⟨γ', hγ', h'⟩ := exists_sum_exp_neg_cubeSize_le (show (0 : ℝ) < 31 / 512 by norm_num)
    (show (0 : ℝ) < 1 / 64 by norm_num) hr hb
  have hmin := lt_min hγ hγ'
  refine ⟨_, hmin, ?_⟩
  intro L C S he hclass k jq x hx hstop s hs
  have ha := h S.tube hclass hx (le_trans
    (zpow_le_zpow_left_of_nonpos₀ (by norm_num) hmin (min_le_left _ _)) hstop) s hs
  have hb' := h' S he hclass (le_trans
    (zpow_le_zpow_left_of_nonpos₀ (by norm_num) hmin (min_le_right _ _)) hstop) s
    fun m hm ↦ (hs m hm).2
  rw [sum_add_distrib]
  constructor <;> linarith only [ha, hb']

/-- Supplement `eq:carry-rates`: the losses sum to at most `log (3/2)`. Including one
birth inflation still costs at most `(5/4)(3/2)`. -/
theorem exists_carry_prod_le (hc : 0 < c) (hr : 2 ≤ r) (hb : 0 < bLow) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {L : ℕ} {C : ParameterConstants L} (S : C.TubeSetting),
      C.r = r → bLow ≤ C.bLow → ∀ {jq : ℕ}, γ ^ (-2 : ℤ) ≤ S.tube.stoppingCouplingInvSq jq →
      ∀ (s : Finset ℕ) (ε δ : ℕ → ℝ), (∀ m ∈ s, m + jq ≤ S.K) →
      (∀ m ∈ s, 0 ≤ ε m ∧ ε m ≤ 1 / 4) →
      (∀ m ∈ s, δ m = 2 * ε m * exp (-(c * S.cubeSystem.R m))) →
        ∑ m ∈ s, δ m ≤ log (3 / 2) ∧ (∏ m ∈ s, (1 + δ m)) ≤ 3 / 2 ∧
        ∀ e : ℝ, e ≤ 1 / 4 → (1 + e) * ∏ m ∈ s, (1 + δ m) ≤ 5 / 4 * (3 / 2) := by
  obtain ⟨γ, hγ, h⟩ := exists_sum_exp_neg_cubeSize_le hc
    (log_pos (show (1 : ℝ) < 3 / 2 by norm_num)) hr hb
  refine ⟨γ, hγ, ?_⟩
  intro L C S he hclass jq hstop s ε δ hs hε hδ
  have hd (m) (hm : m ∈ s) : 0 ≤ 1 + δ m := by
    rw [hδ m hm]
    have := (hε m hm).1
    positivity
  have hsum : ∑ m ∈ s, δ m ≤ log (3 / 2) := by
    refine le_trans (sum_le_sum fun m hm ↦ ?_) (h S he hclass hstop s hs)
    rw [hδ m hm]
    exact mul_le_of_le_one_left (exp_pos _).le (by linarith [(hε m hm).2])
  have hprod : ∏ m ∈ s, (1 + δ m) ≤ 3 / 2 := by
    refine le_trans (prod_le_prod₀ hd fun m _ ↦ (add_comm _ _).le.trans (add_one_le_exp _)) ?_
    rw [← exp_sum]
    exact (exp_le_exp.mpr hsum).trans_eq (exp_log (by norm_num))
  exact ⟨hsum, hprod, fun e he' ↦ mul_le_mul (by linarith) hprod (prod_nonneg hd)
    (by norm_num)⟩

end CoreLean.WilsonLoop
