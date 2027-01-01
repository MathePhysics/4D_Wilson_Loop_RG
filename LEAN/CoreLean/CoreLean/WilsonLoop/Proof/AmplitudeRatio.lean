module

public import CoreLean.WilsonLoop.Proof.CrossWrappingRun
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist

/-!
# Amplitudes at consecutive steps of a tube history

## Main statements

* `rho_le_mul_succ` and `rhoTilde_le_mul_succ` give [WL] `eq:rho-ratio` without division
  by an amplitude, so they also apply when the class constant vanishes.
* `speciesSumConditions_of_scale_le` supplies the amplitude input to `oldSum_runBounds_le`.

## Implementation notes

Iterate the one-step estimate. The logarithm comparison in [WL] `eq:tube-two-seven` in
this direction depends on the gap between the steps.

## References

[WL] `lem:tube-couplings`, `eq:rho-ratio`, `eq:species-sums`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {x : ℕ → ℝ}
  {j k n : ℕ} (P : ClassParameterConstants PC.A₁ PC.p₀)

/-- The cutoff factor at consecutive steps, by [WL] `eq:tube-two-seven` with gap one. -/
theorem one_add_cutoffRadius_le_mul_succ (hx : S.tube.IsHistory S.K k x) (hn : n + 1 ≤ k) :
    1 + cutoffRadius PC.A₁ PC.p₀ ((S.parameterSystem x).coupling n) ≤
      (1 + PC.β₀) * (1 + cutoffRadius PC.A₁ PC.p₀ ((S.parameterSystem x).coupling (n + 1))) := by
  have hlog := hx.log_rpow_le_rpow_mul PC.isSmallCoupling.pstar_div_le PC.p₀_nonneg
    PC.p₀_le_pstar (zero_lt_one.trans_le PC.one_le_pstar) (Nat.lt_add_one n) hn
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] at hlog
  have hdiv : (S.tube.b' + S.tube.CW) / x (n + 1) ≤ PC.β₀ :=
    (div_le_iff₀ (hx.pos hn)).2
      (Tube.b'_add_CW_le PC.isSmallCoupling.bUpp_mul_sq_le (hx.lower_le _ hn))
  have hbase : 1 ≤ 1 + (S.tube.b' + S.tube.CW) / x (n + 1) :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg S.tube.b'_pos.le S.tube.CW_nonneg)
      (hx.pos hn).le)
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase PC.toTubeClass.β₀_le_one
  rw [Real.rpow_one] at hpow
  have hlog' : 0 ≤ Real.log (x (n + 1)) :=
    (zero_le_two.trans PC.two_le_log_gamma).trans (hx.log_gamma_le hn)
  have h := hlog.trans (mul_le_mul_of_nonneg_right
    (hpow.trans (add_le_add_right hdiv 1)) (Real.rpow_nonneg hlog' _))
  rw [cutoffRadius, cutoffRadius, parameterSystem_coupling, parameterSystem_coupling,
    log_inv_sq_inv_sqrt (hx.pos (show n ≤ k by omega)), log_inv_sq_inv_sqrt (hx.pos hn),
    mul_add, mul_one, mul_left_comm (1 + PC.β₀)]
  exact add_le_add (le_add_of_nonneg_right PC.β₀_pos.le)
    (mul_le_mul_of_nonneg_left h PC.A₁_pos.le)

/-- [WL] `eq:rho-ratio` for `ρ`. Two powers come from the coupling and four from the cutoff. -/
theorem rho_le_mul_succ (hx : S.tube.IsHistory S.K k x) (hn : n + 1 ≤ k) :
    P.rho ((S.parameterSystem x).coupling n) ≤
      (1 + PC.β₀) ^ 6 * P.rho ((S.parameterSystem x).coupling (n + 1)) := by
  have hg := (hx.isCouplingSequence PC.isSmallCoupling.bUpp_mul_sq_le).le_mul n (n + 1)
    (Nat.lt_add_one n) hn
  have hgn := hx.coupling_pos (show n ≤ k by omega)
  have hcut := cutoffRadius_nonneg PC.p₀ PC.A₁_pos.le
    (show |(S.parameterSystem x).coupling n| ≤ 1 by
      rw [parameterSystem_coupling, abs_of_pos hgn]
      exact (Tube.coupling_le_gamma (hx.lower_le n (by omega))).trans PC.γ_lt_one.le)
  unfold ClassParameterConstants.rho
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgn.le hg 2) P.Cρ_nonneg)
    (pow_le_pow_left₀ (add_nonneg zero_le_one hcut)
      (one_add_cutoffRadius_le_mul_succ hx hn) 4)
    (by positivity) (mul_nonneg P.Cρ_nonneg (sq_nonneg _))).trans_eq ?_
  simp only [parameterSystem_coupling]
  ring

/-- [WL] `eq:rho-ratio` iterated from `j` to `k`. -/
theorem rho_le_pow_mul (hx : S.tube.IsHistory S.K k x) (hj : j ≤ k) :
    P.rho ((S.parameterSystem x).coupling j) ≤
      (1 + PC.β₀) ^ (6 * (k - j)) * P.rho ((S.parameterSystem x).coupling k) := by
  induction hj using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    refine (rho_le_mul_succ P hx hj).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    rw [← mul_assoc, ← pow_add, show k - j = k - (j + 1) + 1 by omega]
    ring

/-- The two inputs to [WL] `eq:species-sums` from the scale inequality and stage zero.
The estimate of `ρ` actually holds down to step zero. -/
theorem speciesSumConditions_of_scale_le {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
    {j₀ : ℕ} (hPC : PC.toConstructionExponents.IsStageZero) (hx : S.tube.IsHistory S.K k x)
    (hs : 2 ≤ min c.remainder.νx c.catt * (L : ℝ) ^ (j₀ - k) / S.cubeSystem.M) :
    S.SpeciesSumConditions c x j₀ k := by
  refine ⟨fun j hj ↦ (rho_le_pow_mul c.params hx (Finset.mem_Icc.mp hj).2).trans ?_, hs⟩
  have hβ : 1 ≤ 1 + PC.β₀ := le_add_of_nonneg_right PC.β₀_pos.le
  have h₆ := (pow_le_pow_right₀ hβ (show 6 ≤ 8 by norm_num)).trans hPC.one_add_β₀_pow_le
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hβ) _) h₆ _)
    (c.params.rho_nonneg _)

variable (S) in
/-- [WL] `eq:rho-ratio`, the amplitude after paying for the smaller of the two radii. -/
def rhoTilde (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  P.rho ((S.parameterSystem x).coupling n) /
    min ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n)

/-- Nonnegativity of the normalized amplitude of [WL] `eq:rho-ratio`. -/
theorem rhoTilde_nonneg (S : PC.TubeSetting) (x : ℕ → ℝ) (hn : n ≤ S.k) :
    0 ≤ S.rhoTilde P x n := by
  exact div_nonneg (P.rho_nonneg _) (le_min ((S.parameterSystem x).α₀_pos n hn).le
    ((S.parameterSystem x).α₁_pos n hn).le)

/-- The radius comparison of [WL] `eq:tube-two-eight` at gap one gives even a single
factor `1 + β₀` before rounding up to the square used in `eq:rho-ratio`. -/
theorem min_alpha_succ_le_mul (S : PC.TubeSetting) (x : ℕ → ℝ) (hq : 0 ≤ PC.q₀)
    (hn : n + 1 ≤ S.k) :
    min ((S.parameterSystem x).α₀ (n + 1)) ((S.parameterSystem x).α₁ (n + 1)) ≤
      (1 + PC.β₀) ^ 2 * min ((S.parameterSystem x).α₀ n) ((S.parameterSystem x).α₁ n) := by
  have hβ : 1 ≤ 1 + PC.β₀ := le_add_of_nonneg_right PC.β₀_pos.le
  have h {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
      couplingThreshold c p (S.ref (n + 1)) ≤
        (1 + PC.β₀) ^ 2 * couplingThreshold c p (S.ref n) := by
    refine (S.couplingThreshold_ref_le_mul_sqrt hc hp (Nat.lt_add_one n) hn).trans ?_
    rw [Nat.add_sub_cancel_left, Nat.cast_one, Real.sqrt_one, mul_one]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num))
      (S.couplingThreshold_ref_nonneg hc p n)
  rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
  exact min_le_min (h PC.Cα₀_pos.le hq) (h PC.Cα₁_pos.le PC.q₁_nonneg)

/-- [WL] `eq:rho-ratio` for `ρ̃`, with the radii at the reference couplings. -/
theorem rhoTilde_le_mul_succ (hx : S.tube.IsHistory S.K k x) (hq : 0 ≤ PC.q₀)
    (hn : n + 1 ≤ k) (hS : n + 1 ≤ S.k) :
    S.rhoTilde P x n ≤ (1 + PC.β₀) ^ 8 * S.rhoTilde P x (n + 1) := by
  have hpos (i : ℕ) (hi : i ≤ S.k) :=
    lt_min ((S.parameterSystem x).α₀_pos i hi) ((S.parameterSystem x).α₁_pos i hi)
  unfold rhoTilde
  rw [← mul_div_assoc, div_le_div_iff₀ (hpos n (by omega)) (hpos _ hS)]
  refine (mul_le_mul (rho_le_mul_succ P hx hn) (min_alpha_succ_le_mul S x hq hS)
    (hpos _ hS).le (mul_nonneg (by positivity) (P.rho_nonneg _))).trans_eq ?_
  ring

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
