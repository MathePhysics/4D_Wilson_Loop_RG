module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.PowerBounds
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# The small numbers of the steps against the coupling `ḡ`

The amplitudes of the steps of a run, `ρ(g_j)`, `τ(g_j)²`, `𝔞_j` and `𝔢̄(g_j)` ([WL]
`eq:class-parameters`, `def:amplitude`, `sec:large-field-step`), are `g_j²` times a power of
`log g_j⁻²`, or decrease faster than every power of `g_j`.  Along a history `g_j ≤ 2 ĝ_j`, and the
reference couplings `ĝ_j` increase with `j` and are at most `ḡ`.  As `g² (1 + log g⁻²)^p` increases
with `g` up to a constant, the amplitudes at the steps `j ≤ n` are at most a constant times
`u² (1 + log u⁻²)^p` at every `u ∈ [ĝ_n, 1]`, in particular at `u = ĝ_n` and at `u = ḡ`
([WL] `eq:sup-amplitudes`, `eq:amplitude-bound`).  The bound by a constant times `ĝ_n` is a
consequence.

## Main statements

* `exists_rho_tau_sq_le`: at one coupling, `ρ(g) ≤ C_ρ A g² (1 + log g⁻²)^{4p₀}`,
  `τ(g)² ≤ C_τ² A g² (1 + log g⁻²)^{6p₀}`.
* `exists_rAmplitude_le`: `𝔢̄(g) ≤ A g^{2m}` for every `m`.
* `ParameterConstants.TubeSetting.exists_run_amplitudes_le_sq_mul_log`: **[WL] `eq:sup-amplitudes`
  and `eq:amplitude-bound`**, the bounds of the steps `j ≤ n` of a history at `u ∈ [ĝ_n, 1]`.
* `ParameterConstants.TubeSetting.exists_run_amplitudes_le`: the linear form, `ρ(g_j) ≤ C_ρ A ĝ_n`,
  `𝔞_j ≤ (C_τ² + C_ρ) A ĝ_n` and `R_j³ 𝔢̄(g_j) ≤ A ĝ_n`.

## References

* [WL] `eq:class-parameters`, `def:amplitude`, `eq:amplitude-bound`, `eq:tube-coupling-ratio`,
  `eq:tube-ratio-bound`, `eq:sup-amplitudes`, `cor:remainder-sum`, `eq:nonvanishing-quantities`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The amplitudes at a coupling -/

/-- `(1 + r(g))^m ≤ (1 + A₁)^m (1 + log g⁻²)^{p₀ m}` for the radius `r(g) = A₁ (log g⁻²)^{p₀}` of
the cutoff ([WL] `eq:class-parameters`). -/
theorem one_add_cutoffRadius_pow_le {A₁ p₀ g : ℝ} (hA₁ : 0 ≤ A₁) (hp₀ : 0 ≤ p₀) (hg : 0 < g)
    (hg1 : g ≤ 1) (m : ℕ) :
    (1 + cutoffRadius A₁ p₀ g) ^ m ≤
      (1 + A₁) ^ m * (1 + Real.log (g ^ (-2 : ℤ))) ^ (p₀ * m) := by
  have hl := Real.log_zpow_neg_two_nonneg hg hg1
  rw [cutoffRadius, Real.log_inv_sq_eq_log_zpow, Real.rpow_mul (by linarith), Real.rpow_natCast,
    ← mul_pow]
  set l := Real.log (g ^ (-2 : ℤ))
  have h2 : l ^ p₀ ≤ (1 + l) ^ p₀ := Real.rpow_le_rpow hl (by linarith) hp₀
  have h3 : 1 ≤ (1 + l) ^ p₀ := Real.one_le_rpow (by linarith) hp₀
  gcongr
  nlinarith

/-- **`𝔢̄(g)` decreases faster than every power of `g`** ([WL] `sec:large-field-step`): for
`c_⋆ > 0`, `p_⋆ > 1` and every `m` there is `A ≥ 0` with `𝔢̄(g) ≤ A g^{2m}` for `0 < g ≤ 1`. -/
theorem exists_rAmplitude_le {cstar pstar : ℝ} (hcstar : 0 < cstar) (hpstar : 1 < pstar) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → rAmplitude cstar pstar g ≤ A * (g ^ 2) ^ m := by
  obtain ⟨A, hA0, hA⟩ := Real.exists_exp_neg_log_rpow_le (a := cstar / 16) (by positivity) hpstar m
  refine ⟨A, hA0, fun g hg hg1 ↦ ?_⟩
  rw [rAmplitude, Real.log_inv_sq_eq_log_zpow]
  exact hA g hg hg1

/-- **The amplitudes `ρ(g)` and `τ(g)²` at a coupling `g ≤ 1`** ([WL] `eq:class-parameters`): for
`A₁ > 0`, `p₀ > 1/2` and a rate `c_τ > 0` there is `A ≥ 0` with
`ρ(g) ≤ C_ρ A g² (1 + log g⁻²)^{4p₀}` and `τ(g)² ≤ C_τ² A g² (1 + log g⁻²)^{6p₀}` for all constants
with the rate `c_τ`. -/
theorem exists_rho_tau_sq_le {A₁ p₀ cτ : ℝ} (hA₁ : 0 < A₁) (hp₀ : 1 / 2 < p₀) (hcτ : 0 < cτ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ P : ClassParameterConstants A₁ p₀, P.cτ = cτ →
      P.rho g ≤ P.Cρ * (A * (g ^ 2 * (1 + Real.log (g ^ (-2 : ℤ))) ^ (4 * p₀))) ∧
      P.tau g ^ 2 ≤ P.Cτ ^ 2 * (A * (g ^ 2 * (1 + Real.log (g ^ (-2 : ℤ))) ^ (6 * p₀))) := by
  have hp0 : 0 ≤ p₀ := by linarith
  obtain ⟨D, hD0, hD⟩ := Real.exists_exp_neg_log_rpow_le (a := 2 * cτ * A₁ ^ 2) (q := p₀ * 2)
    (by positivity) (by linarith) 1
  refine ⟨(1 + A₁) ^ 4 + 2 * (1 + A₁) ^ 6 + 2 * D, by positivity,
    fun g hg hg1 P hP ↦ ⟨?_, ?_⟩⟩
  · have := P.Cρ_nonneg
    have hl := Real.log_zpow_neg_two_nonneg hg hg1
    have h := one_add_cutoffRadius_pow_le hA₁.le hp0 hg hg1 4
    rw [mul_comm p₀, Nat.cast_ofNat] at h
    calc P.rho g = P.Cρ * (g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ 4) := by
          rw [ClassParameterConstants.rho]; ring
      _ ≤ P.Cρ * (g ^ 2 * ((1 + A₁) ^ 4 * (1 + Real.log (g ^ (-2 : ℤ))) ^ (4 * p₀))) := by gcongr
      _ = P.Cρ * ((1 + A₁) ^ 4 * (g ^ 2 * (1 + Real.log (g ^ (-2 : ℤ))) ^ (4 * p₀))) := by ring
      _ ≤ _ := by
          gcongr
          linarith [show 0 ≤ 2 * (1 + A₁) ^ 6 by positivity]
  · have hl := Real.log_zpow_neg_two_nonneg hg hg1
    have h := one_add_cutoffRadius_pow_le hA₁.le hp0 hg hg1 6
    rw [mul_comm p₀, Nat.cast_ofNat] at h
    have hr1 : 1 ≤ (1 + Real.log (g ^ (-2 : ℤ))) ^ (6 * p₀) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have he : Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2)) ^ 2 ≤ D * g ^ 2 := by
      calc _ = Real.exp (-(2 * cτ * A₁ ^ 2 * Real.log (g ^ (-2 : ℤ)) ^ (p₀ * 2))) := by
            rw [← Real.exp_nat_mul, Real.rpow_mul hl, Real.rpow_ofNat, cutoffRadius,
              Real.log_inv_sq_eq_log_zpow]
            congr 1
            push_cast
            ring
        _ ≤ D * g ^ 2 := by simpa using hD g hg hg1
    set l := (1 + Real.log (g ^ (-2 : ℤ))) ^ (6 * p₀)
    calc P.tau g ^ 2 = P.Cτ ^ 2 * (g * (1 + cutoffRadius A₁ p₀ g) ^ 3 +
            Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2))) ^ 2 := by
          rw [ClassParameterConstants.tau, hP]; ring
      _ ≤ P.Cτ ^ 2 * (2 * (g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ 6) +
            2 * Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2)) ^ 2) := by
          gcongr
          nlinarith [sq_nonneg (g * (1 + cutoffRadius A₁ p₀ g) ^ 3 -
            Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2)))]
      _ ≤ P.Cτ ^ 2 * (2 * (g ^ 2 * ((1 + A₁) ^ 6 * l)) + 2 * (D * g ^ 2 * l)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (by gcongr) ?_) (sq_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact he.trans (le_mul_of_one_le_right (by positivity) hr1)
      _ = P.Cτ ^ 2 * ((2 * (1 + A₁) ^ 6 + 2 * D) * (g ^ 2 * l)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (sq_nonneg _)
          linarith [show 0 ≤ (1 + A₁) ^ 4 by positivity]

/-! ### The amplitudes along a history -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L}

/-- **`g_j ≤ 2 ĝ_j`** along a history ([WL] `eq:tube-coupling-ratio`, `eq:tube-ratio-bound`: the
ratio is at most `(3/2)^{1/2}`), and `0 < g_j ≤ 1`. -/
theorem coupling_bounds_of_isHistory (S : PC.TubeSetting) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) {j : ℕ} (hj : j ≤ S.k) :
    0 < (S.parameterSystem x).coupling j ∧ (S.parameterSystem x).coupling j ≤ 1 ∧
      (S.parameterSystem x).coupling j ≤ 2 * S.ref j := by
  rw [S.parameterSystem_coupling]
  have hx0 := hx.pos hj
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 hx0), ?_, ?_⟩
  · refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
    exact (one_le_zpow_of_nonpos₀ PC.toTubeClass.γ_pos PC.γ_lt_one.le (by norm_num)).trans
      ((S.tube.gamma_le_lower _).trans (hx.lower_le j hj))
  · refine (S.tube.coupling_le_ref (hx.lower_le j hj)).trans ?_
    have h : √S.tube.ratio ≤ 2 := Real.sqrt_le_iff.2
      ⟨zero_le_two, S.tube.ratio_le.trans (by norm_num)⟩
    exact mul_le_mul_of_nonneg_right h (S.ref_pos j).le

/-- `R_j³ 𝔢̄(g_j) ≤ A ĝ_j²` along a history: the numbers `𝔢̄(g_j)` of the `𝐑`-steps absorb the
powers of the cube sizes `R_j` (the terms of `S^𝐑(ḡ)`, [WL] `cor:remainder-sum`). -/
theorem exists_run_rAmplitude_le {cstar pstar : ℝ} (hcstar : 0 < cstar) (hpstar : 1 < pstar) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ j ≤ S.k, (S.cubeSystem.R j : ℝ) ^ 3 *
        rAmplitude cstar pstar ((S.parameterSystem x).coupling j) ≤ A * S.ref j ^ 2 := by
  obtain ⟨E, hE0, hE⟩ := exists_rAmplitude_le hcstar hpstar 2
  obtain ⟨B, hB0, hB⟩ := Real.exists_one_add_log_rpow_mul_rpow_le (p := (PC.r : ℝ) * (3 : ℕ))
    (by positivity) two_pos
  refine ⟨L ^ 3 * E * 2 ^ 4 * B, by positivity, fun S x hx j hj ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx hj
  have hu := S.ref_pos j
  have hl := Real.log_zpow_neg_two_nonneg hu (S.ref_lt_one j).le
  have hB := hB _ hu (S.ref_lt_one j).le
  rw [Real.rpow_two] at hB
  have he : rAmplitude cstar pstar ((S.parameterSystem x).coupling j) ≤
      E * (2 * S.ref j) ^ 4 := by
    refine (hE _ h0 h1).trans ?_
    rw [← pow_mul]
    gcongr
  have hR : (S.cubeSystem.R j : ℝ) ≤ L * (1 + Real.log (S.ref j ^ (-2 : ℤ))) ^ (PC.r : ℝ) :=
    (S.R_le_mul_log_rpow j).trans (by gcongr; linarith)
  set l := Real.log (S.ref j ^ (-2 : ℤ))
  calc _ ≤ (L * (1 + l) ^ (PC.r : ℝ)) ^ 3 * (E * (2 * S.ref j) ^ 4) :=
        mul_le_mul (by gcongr) he (rAmplitude_nonneg _ _ _) (by positivity)
    _ = L ^ 3 * E * 2 ^ 4 * ((1 + l) ^ ((PC.r : ℝ) * (3 : ℕ)) * S.ref j ^ 2) * S.ref j ^ 2 := by
        rw [Real.rpow_mul (by linarith), Real.rpow_natCast _ 3]
        ring
    _ ≤ _ := by gcongr

/-- **The amplitudes of the steps `j ≤ n` of a history** ([WL] `eq:sup-amplitudes`,
`eq:amplitude-bound`): for rates `c_τ, c_⋆ > 0` there is `A ≥ 0` such that on every tube setting and
history, at the steps `j ≤ n ≤ k` and for every `u` with `ĝ_n ≤ u ≤ 1`,

`ρ(g_j) ≤ C_ρ A u² (1 + log u⁻²)^{4p₀}`, `τ(g_j)² ≤ C_τ² A u² (1 + log u⁻²)^{6p₀}` and
`𝔞_j ≤ (C_τ² + C_ρ) A u² (1 + log u⁻²)^{6p₀}`

for all constants with the rate `c_τ`, and `R_j³ 𝔢̄(g_j) ≤ A u²`.  [WL] has `u = ḡ`
(`ĝ_n ≤ ḡ` by `Tube.ref_le_gbar`); `u = ĝ_n` is the stronger bound. -/
theorem exists_run_amplitudes_le_sq_mul_log (hPC : PC.toConstructionExponents.IsStageZero)
    {cτ cstar : ℝ} (hcτ : 0 < cτ) (hcstar : 0 < cstar) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {u : ℝ}, S.ref n ≤ u → u ≤ 1 → ∀ j ≤ n,
      (∀ P : ClassParameterConstants PC.A₁ PC.p₀, P.cτ = cτ →
        P.rho ((S.parameterSystem x).coupling j) ≤
            P.Cρ * (A * (u ^ 2 * (1 + Real.log (u ^ (-2 : ℤ))) ^ (4 * PC.p₀))) ∧
          P.tau ((S.parameterSystem x).coupling j) ^ 2 ≤
            P.Cτ ^ 2 * (A * (u ^ 2 * (1 + Real.log (u ^ (-2 : ℤ))) ^ (6 * PC.p₀))) ∧
          P.amplitude (S.parameterSystem x).coupling j ≤ (P.Cτ ^ 2 + P.Cρ) *
            (A * (u ^ 2 * (1 + Real.log (u ^ (-2 : ℤ))) ^ (6 * PC.p₀)))) ∧
      (S.cubeSystem.R j : ℝ) ^ 3 * rAmplitude cstar (2 * PC.p₁ - 14 * PC.r)
        ((S.parameterSystem x).coupling j) ≤ A * u ^ 2 := by
  have hp₀ : 1 / 2 < PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  have hpstar : 1 < 2 * PC.p₁ - 14 * PC.r := by
    have : (0 : ℝ) ≤ PC.r := Nat.cast_nonneg _
    linarith [hPC.four_mul_r_add_one_lt]
  obtain ⟨A, hA0, hA⟩ := exists_rho_tau_sq_le PC.A₁_pos hp₀ hcτ
  obtain ⟨B, hB0, hB⟩ := exists_run_rAmplitude_le (PC := PC) hcstar hpstar
  obtain ⟨D, hD0, hD⟩ := Real.exists_sq_mul_one_add_log_rpow_le (p := 4 * PC.p₀)
    (by linarith) 2
  obtain ⟨E, hE0, hE⟩ := Real.exists_sq_mul_one_add_log_rpow_le (p := 6 * PC.p₀)
    (by linarith) 2
  refine ⟨2 * A * D + A * E + B, by positivity,
    fun S x hx n hn u hu hu1 j hj ↦ ⟨fun P hP ↦ ?_, ?_⟩⟩
  · have hu0 : 0 < u := (S.ref_pos n).trans_le hu
    have hl := Real.log_zpow_neg_two_nonneg hu0 hu1
    have hρ := P.Cρ_nonneg
    set l := Real.log (u ^ (-2 : ℤ))
    have hb : ∀ i ≤ j, P.rho ((S.parameterSystem x).coupling i) ≤
        P.Cρ * (A * D * (u ^ 2 * (1 + l) ^ (4 * PC.p₀))) ∧
        P.tau ((S.parameterSystem x).coupling i) ^ 2 ≤
        P.Cτ ^ 2 * (A * E * (u ^ 2 * (1 + l) ^ (6 * PC.p₀))) := fun i hi ↦ by
      obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx ((hi.trans hj).trans hn)
      have h3 : (S.parameterSystem x).coupling i ≤ 2 * u :=
        h2.trans (by gcongr; exact (S.ref_le_ref (hi.trans hj)).trans hu)
      obtain ⟨hr, ht⟩ := hA _ h0 h1 P hP
      refine ⟨hr.trans ?_, ht.trans ?_⟩
      · rw [mul_assoc A]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hD _ _ h0 h1 hu0 hu1 h3) hA0) hρ
      · rw [mul_assoc A]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hE _ _ h0 h1 hu0 hu1 h3) hA0) (sq_nonneg _)
    have hle : (1 + l) ^ (4 * PC.p₀) ≤ (1 + l) ^ (6 * PC.p₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have c₁ : A * D ≤ 2 * A * D + A * E + B := by nlinarith [mul_nonneg hA0 hD0, mul_nonneg hA0 hE0]
    have c₂ : A * E ≤ 2 * A * D + A * E + B := by nlinarith [mul_nonneg hA0 hD0]
    have c₃ : 2 * A * D ≤ 2 * A * D + A * E + B := by nlinarith [mul_nonneg hA0 hE0]
    refine ⟨(hb j le_rfl).1.trans (by gcongr), (hb j le_rfl).2.trans (by gcongr), max_le ?_ ?_⟩
    · refine (hb (j - 1) (Nat.sub_le _ _)).2.trans ?_
      gcongr
      exact le_add_of_nonneg_right hρ
    · calc 2 * P.rho ((S.parameterSystem x).coupling j)
          ≤ P.Cρ * (2 * A * D * (u ^ 2 * (1 + l) ^ (4 * PC.p₀))) := by
            linarith [(hb j le_rfl).1]
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left (sq_nonneg _)
  · refine (hB S hx j (hj.trans hn)).trans ?_
    have h := (S.ref_le_ref hj).trans hu
    have := (S.ref_pos j).le
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- **The linear form of the bounds of the amplitudes**, a consequence of [WL] `eq:sup-amplitudes`
and `eq:amplitude-bound` (`exists_run_amplitudes_le_sq_mul_log`): for rates `c_τ, c_⋆ > 0` there is
`A ≥ 0` such that on every tube setting and history, at the steps `j ≤ n ≤ k`, `ρ(g_j) ≤ C_ρ A ĝ_n`
and `𝔞_j ≤ (C_τ² + C_ρ) A ĝ_n` for all constants with the rate `c_τ`, and `R_j³ 𝔢̄(g_j) ≤ A ĝ_n`. -/
theorem exists_run_amplitudes_le (hPC : PC.toConstructionExponents.IsStageZero) {cτ cstar : ℝ}
    (hcτ : 0 < cτ) (hcstar : 0 < cstar) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : PC.TubeSetting) {x : ℕ → ℝ}, S.tube.IsHistory S.K S.k x →
      ∀ {n : ℕ}, n ≤ S.k → ∀ j ≤ n,
      (∀ P : ClassParameterConstants PC.A₁ PC.p₀, P.cτ = cτ →
        P.rho ((S.parameterSystem x).coupling j) ≤ P.Cρ * (A * S.ref n) ∧
          P.amplitude (S.parameterSystem x).coupling j ≤
            (P.Cτ ^ 2 + P.Cρ) * (A * S.ref n)) ∧
      (S.cubeSystem.R j : ℝ) ^ 3 * rAmplitude cstar (2 * PC.p₁ - 14 * PC.r)
        ((S.parameterSystem x).coupling j) ≤ A * S.ref n := by
  have hp₀ : 0 ≤ PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  obtain ⟨A, hA0, hA⟩ := exists_run_amplitudes_le_sq_mul_log hPC hcτ hcstar
  obtain ⟨B, hB0, hB⟩ := Real.exists_one_add_log_rpow_mul_rpow_le (p := 6 * PC.p₀)
    (by positivity) one_pos
  refine ⟨A * (B + 1), by positivity, fun S x hx n hn j hj ↦ ?_⟩
  have hu := S.ref_pos n
  have hu1 := (S.ref_lt_one n).le
  have hl := Real.log_zpow_neg_two_nonneg hu hu1
  obtain ⟨h₁, h₂⟩ := hA S hx hn le_rfl hu1 j hj
  have hBn := hB _ hu hu1
  rw [Real.rpow_one] at hBn
  set l := Real.log (S.ref n ^ (-2 : ℤ))
  have h6 : A * (S.ref n ^ 2 * (1 + l) ^ (6 * PC.p₀)) ≤ A * (B + 1) * S.ref n := by
    calc _ = A * ((1 + l) ^ (6 * PC.p₀) * S.ref n) * S.ref n := by ring
      _ ≤ _ := by gcongr; linarith
  have h4 : A * (S.ref n ^ 2 * (1 + l) ^ (4 * PC.p₀)) ≤ A * (B + 1) * S.ref n :=
    le_trans (by gcongr <;> linarith) h6
  refine ⟨fun P hP ↦ ?_, h₂.trans ?_⟩
  · obtain ⟨hr, -, ha⟩ := h₁ P hP
    have := P.Cρ_nonneg
    exact ⟨hr.trans (by gcongr), ha.trans (by gcongr)⟩
  · calc A * S.ref n ^ 2 = A * S.ref n * S.ref n := by ring
      _ ≤ A * S.ref n * (B + 1) := by gcongr; linarith
      _ = _ := by ring

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
