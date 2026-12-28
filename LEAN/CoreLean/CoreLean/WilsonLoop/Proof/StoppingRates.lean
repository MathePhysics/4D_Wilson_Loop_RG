module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.PSeries
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

/-!
# The small numbers of the steps against the coupling `ḡ`

The amplitudes of the steps of a run, `ρ(g_j)`, `𝔞_j` and `𝔢̄(g_j)` ([WL] `eq:class-parameters`,
`def:amplitude`, `sec:large-field-step`), are powers of the coupling `g_j` times powers of
`log g_j⁻²`, or decrease faster than every power of `g_j`.  Along a history `g_j ≤ 2 ĝ_j`, and the
reference couplings `ĝ_j` increase with `j` and are at most `ḡ`.  Hence the amplitudes at the steps
`j ≤ n` are at most a constant times `ĝ_n`, which leaves room for the powers of `log ĝ_n⁻²` in the
scale `a_{K'}` and in the thresholds of the stopping step.  These are the rates of
[WL] `eq:nonvanishing-quantities`.

## Main statements

* `exists_one_add_log_rpow_mul_sqrt_le`: `(1 + log g⁻²)^p √g ≤ A` for `0 < g ≤ 1`.
* `exists_exp_neg_log_rpow_le`: `exp(-a (log g⁻²)^q) ≤ A g²` for `a > 0`, `q > 1`.
* `exists_amplitudes_le`: `ρ(g) ≤ C_ρ A g`, `τ(g)² ≤ C_τ² A g` and `𝔢̄(g) ≤ A g²`.
* `ParameterConstants.TubeSetting.exists_run_amplitudes_le`: along a history, at the steps
  `j ≤ n`, `ρ(g_j) ≤ C_ρ A ĝ_n`, `𝔞_j ≤ (C_τ² + C_ρ) A ĝ_n` and `R_j³ 𝔢̄(g_j) ≤ A ĝ_n`.

## References

* [WL] `eq:class-parameters`, `def:amplitude`, `eq:tube-coupling-ratio`, `eq:tube-ratio-bound`,
  `eq:sup-amplitudes`, `cor:remainder-sum`, `eq:nonvanishing-quantities`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Powers of the logarithm of a coupling -/

theorem one_le_one_add_log_zpow {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    1 ≤ 1 + Real.log (g ^ (-2 : ℤ)) :=
  le_add_of_nonneg_right (Real.log_nonneg (one_le_zpow_of_nonpos₀ hg hg1 (by norm_num)))

theorem log_inv_sq_nonneg {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 0 ≤ Real.log (g ^ 2)⁻¹ :=
  Real.log_nonneg ((one_le_inv₀ (pow_pos hg 2)).2 (pow_le_one₀ hg.le hg1))

/-- **A power of the logarithm is negligible against `g^{1/2}`**: for `p ≥ 0` there is `A ≥ 0` with
`(1 + log g⁻²)^p √g ≤ A` for `0 < g ≤ 1`. -/
theorem exists_one_add_log_rpow_mul_sqrt_le {p : ℝ} (hp : 0 ≤ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 →
      (1 + Real.log (g ^ (-2 : ℤ))) ^ p * √g ≤ A := by
  obtain ⟨A, hA⟩ := exists_one_add_log_rpow_le p (δ := 1 / 4) (by norm_num)
  have key : ∀ g : ℝ, 0 < g → g ≤ 1 → (1 + Real.log (g ^ (-2 : ℤ))) ^ p * √g ≤ A := by
    intro g hg hg1
    have hx : 1 ≤ g ^ (-2 : ℤ) := one_le_zpow_of_nonpos₀ hg hg1 (by norm_num)
    have hl := one_le_one_add_log_zpow hg hg1
    have h1 : (1 + Real.log (g ^ (-2 : ℤ))) ^ p ≤ A * (g ^ (-2 : ℤ)) ^ (1 / 4 : ℝ) :=
      (Real.rpow_le_rpow (by linarith) (by gcongr; linarith) hp).trans (hA _ hx)
    have h2 : (g ^ (-2 : ℤ)) ^ (1 / 4 : ℝ) * √g = 1 := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hg.le, Real.sqrt_eq_rpow, ← Real.rpow_add hg]
      norm_num
    calc _ ≤ A * (g ^ (-2 : ℤ)) ^ (1 / 4 : ℝ) * √g := by gcongr
      _ = A := by rw [mul_assoc, h2, mul_one]
  refine ⟨A, le_trans ?_ (key 1 one_pos le_rfl), key⟩
  simp

/-- **`exp(-a (log g⁻²)^q)` decreases faster than `g²`** for `a > 0` and `q > 1`. -/
theorem exists_exp_neg_log_rpow_le {a q : ℝ} (ha : 0 < a) (hq : 1 < q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 →
      Real.exp (-(a * Real.log (g ^ 2)⁻¹ ^ q)) ≤ A * g ^ 2 := by
  -- `y ≤ a y^q` beyond `Y = a^{-1/(q-1)}`
  set Y : ℝ := (1 / a) ^ (1 / (q - 1)) with hY
  have hY0 : 0 ≤ Y := by positivity
  refine ⟨Real.exp Y, (Real.exp_pos _).le, fun g hg hg1 ↦ ?_⟩
  set y := Real.log (g ^ 2)⁻¹ with hy
  have hy0 : 0 ≤ y := log_inv_sq_nonneg hg hg1
  have hgy : g ^ 2 = Real.exp (-y) := by
    rw [hy, Real.log_inv, neg_neg, Real.exp_log (by positivity)]
  rw [hgy, ← Real.exp_add, Real.exp_le_exp]
  rcases le_total y Y with h | h
  · have : 0 ≤ a * y ^ q := by positivity
    linarith
  · have hy1 : y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
    rcases hy0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith)]
      linarith
    · have h1 : 1 / a ≤ y ^ (q - 1) := by
        have := Real.rpow_le_rpow hY0 h (sub_nonneg.2 hq.le)
        rwa [hY, ← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.2 hq).ne',
          Real.rpow_one] at this
      have h2 : y ≤ a * y ^ q := by
        have e : y ^ q = y ^ (q - 1) * y := by
          rw [← Real.rpow_add_one h0.ne', sub_add_cancel]
        rw [div_le_iff₀ ha] at h1
        rw [e]
        nlinarith
      linarith

/-! ### The amplitudes at a coupling -/

/-- **The amplitudes at a coupling `g ≤ 1`** ([WL] `eq:class-parameters`, `sec:large-field-step`):
for `A₁ > 0`, `p₀ > 1/2`, rates `c_τ, c_⋆ > 0` and `p_⋆ > 1` there is `A ≥ 0` with
`ρ(g) ≤ C_ρ A g`, `τ(g)² ≤ C_τ² A g` for all constants with the rate `c_τ`, and `𝔢̄(g) ≤ A g²`. -/
theorem exists_amplitudes_le {A₁ p₀ cτ cstar pstar : ℝ} (hA₁ : 0 < A₁) (hp₀ : 1 / 2 < p₀)
    (hcτ : 0 < cτ) (hcstar : 0 < cstar) (hpstar : 1 < pstar) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 →
      (∀ P : ClassParameterConstants A₁ p₀, P.cτ = cτ →
        P.rho g ≤ P.Cρ * (A * g) ∧ P.tau g ^ 2 ≤ P.Cτ ^ 2 * (A * g)) ∧
      rAmplitude cstar pstar g ≤ A * g ^ 2 := by
  have hr : ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 →
      g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ m ≤ A * g := by
    intro m
    obtain ⟨A, hA0, hA⟩ := exists_one_add_log_rpow_mul_sqrt_le (p := p₀ * m) (by positivity)
    refine ⟨(1 + A₁) ^ m * A, by positivity, fun g hg hg1 ↦ ?_⟩
    have hl := one_le_one_add_log_zpow hg hg1
    set l := Real.log (g ^ (-2 : ℤ)) with hl_def
    have e : Real.log (g ^ 2)⁻¹ = l := by rw [hl_def, zpow_neg, zpow_ofNat]
    have h1 : 1 + cutoffRadius A₁ p₀ g ≤ (1 + A₁) * (1 + l) ^ p₀ := by
      have h2 : l ^ p₀ ≤ (1 + l) ^ p₀ :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have h3 : 1 ≤ (1 + l) ^ p₀ := Real.one_le_rpow hl (by linarith)
      rw [cutoffRadius, e]
      nlinarith
    have h0 : 0 ≤ 1 + cutoffRadius A₁ p₀ g := by
      have : 0 ≤ l ^ p₀ := Real.rpow_nonneg (by linarith) _
      rw [cutoffRadius, e]
      positivity
    have hs : g * g ≤ √g * g :=
      mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith)) hg.le
    calc g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ m
        ≤ √g * g * ((1 + A₁) * (1 + l) ^ p₀) ^ m := by
          rw [sq]
          gcongr
      _ = (1 + A₁) ^ m * ((1 + l) ^ (p₀ * m) * √g) * g := by
          rw [mul_pow, Real.rpow_mul (by linarith), Real.rpow_natCast]
          ring
      _ ≤ (1 + A₁) ^ m * A * g := by
          gcongr
          exact hA g hg hg1
  obtain ⟨B, hB0, hB⟩ := hr 4
  obtain ⟨C, hC0, hC⟩ := hr 6
  obtain ⟨D, hD0, hD⟩ := exists_exp_neg_log_rpow_le (a := 2 * cτ * A₁ ^ 2) (q := p₀ * 2)
    (by positivity) (by linarith)
  obtain ⟨E, hE0, hE⟩ := exists_exp_neg_log_rpow_le (a := cstar / 16) (by positivity) hpstar
  refine ⟨B + 2 * C + 2 * D + E, by positivity, fun g hg hg1 ↦ ⟨fun P hP ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · have := P.Cρ_nonneg
    calc P.rho g = P.Cρ * (g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ 4) := by
          rw [ClassParameterConstants.rho]; ring
      _ ≤ P.Cρ * (B * g) := mul_le_mul_of_nonneg_left (hB g hg hg1) this
      _ ≤ _ := by gcongr; linarith
  · have hy0 := log_inv_sq_nonneg hg hg1
    have he : Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2)) ^ 2 ≤ D * g := by
      calc _ = Real.exp (-(2 * cτ * A₁ ^ 2 * Real.log (g ^ 2)⁻¹ ^ (p₀ * 2))) := by
            rw [← Real.exp_nat_mul, Real.rpow_mul hy0, Real.rpow_ofNat, cutoffRadius]
            congr 1
            push_cast
            ring
        _ ≤ D * g ^ 2 := hD g hg hg1
        _ ≤ D * g := by gcongr; nlinarith
    calc P.tau g ^ 2 = P.Cτ ^ 2 * (g * (1 + cutoffRadius A₁ p₀ g) ^ 3 +
            Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2))) ^ 2 := by
          rw [ClassParameterConstants.tau, hP]; ring
      _ ≤ P.Cτ ^ 2 * (2 * (g ^ 2 * (1 + cutoffRadius A₁ p₀ g) ^ 6) +
            2 * Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2)) ^ 2) := by
          gcongr
          nlinarith [sq_nonneg (g * (1 + cutoffRadius A₁ p₀ g) ^ 3 -
            Real.exp (-(cτ * cutoffRadius A₁ p₀ g ^ 2)))]
      _ ≤ P.Cτ ^ 2 * (2 * (C * g) + 2 * (D * g)) := by
          gcongr P.Cτ ^ 2 * (2 * ?_ + 2 * ?_)
          exact hC g hg hg1
      _ ≤ _ := by gcongr; nlinarith
  · refine (hE g hg hg1).trans ?_
    gcongr
    linarith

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

/-- **The amplitudes of the steps `j ≤ n` of a history against `ĝ_n`** ([WL] `eq:sup-amplitudes`):
for rates `c_τ, c_⋆ > 0` there is `A ≥ 0` such that on every tube setting and history, at the steps
`j ≤ n ≤ k`, `ρ(g_j) ≤ C_ρ A ĝ_n` and `𝔞_j ≤ (C_τ² + C_ρ) A ĝ_n` for all constants with the rate
`c_τ`, and `R_j³ 𝔢̄(g_j) ≤ A ĝ_n`. -/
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
  have hp₀ : 1 / 2 < PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  have hpstar : 1 < 2 * PC.p₁ - 14 * PC.r := by
    have : (0 : ℝ) ≤ PC.r := Nat.cast_nonneg _
    linarith [hPC.four_mul_r_add_one_lt]
  obtain ⟨A, hA0, hA⟩ := exists_amplitudes_le PC.A₁_pos hp₀ hcτ hcstar hpstar
  obtain ⟨B, hB0, hB⟩ := exists_one_add_log_rpow_mul_sqrt_le (p := (PC.r : ℝ) * (3 : ℕ))
    (by positivity)
  refine ⟨4 * A + 4 * L ^ 3 * B * A, by positivity, fun S x hx n hn j hj ↦ ⟨fun P hP ↦ ?_, ?_⟩⟩
  · have h : ∀ i ≤ j, (S.parameterSystem x).coupling i ≤ 2 * S.ref n := fun i hi ↦
      (S.coupling_bounds_of_isHistory hx ((hi.trans hj).trans hn)).2.2.trans
        (by gcongr; exact S.ref_le_ref (hi.trans hj))
    have hb : ∀ i ≤ j, P.rho ((S.parameterSystem x).coupling i) ≤
        P.Cρ * (2 * A * S.ref n) ∧ P.tau ((S.parameterSystem x).coupling i) ^ 2 ≤
        P.Cτ ^ 2 * (2 * A * S.ref n) := fun i hi ↦ by
      obtain ⟨h0, h1, -⟩ := S.coupling_bounds_of_isHistory hx ((hi.trans hj).trans hn)
      have := P.Cρ_nonneg
      have h2 : A * (S.parameterSystem x).coupling i ≤ 2 * A * S.ref n := by
        nlinarith [h i hi]
      exact ⟨((hA _ h0 h1).1 P hP).1.trans (by gcongr), ((hA _ h0 h1).1 P hP).2.trans (by gcongr)⟩
    have hρ := P.Cρ_nonneg
    have hu := (S.ref_pos n).le
    have hle : 4 * A * S.ref n ≤ (4 * A + 4 * L ^ 3 * B * A) * S.ref n := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    have hle' : 2 * A * S.ref n ≤ (4 * A + 4 * L ^ 3 * B * A) * S.ref n :=
      le_trans (by linarith [mul_nonneg hA0 hu]) hle
    refine ⟨(hb j le_rfl).1.trans (mul_le_mul_of_nonneg_left hle' hρ), max_le ?_ ?_⟩
    · exact (hb (j - 1) (Nat.sub_le _ _)).2.trans
        (mul_le_mul (le_add_of_nonneg_right hρ) hle' (by positivity) (by positivity))
    · calc 2 * P.rho ((S.parameterSystem x).coupling j) ≤ P.Cρ * (4 * A * S.ref n) := by
            linarith [(hb j le_rfl).1]
        _ ≤ _ := by
            gcongr
            exact le_add_of_nonneg_left (sq_nonneg _)
  · obtain ⟨h0, h1, h2⟩ := S.coupling_bounds_of_isHistory hx (hj.trans hn)
    have hu := S.ref_pos j
    have hu1 := (S.ref_lt_one j).le
    have hl := one_le_one_add_log_zpow hu hu1
    set l := Real.log (S.ref j ^ (-2 : ℤ)) with hl_def
    have hR : (S.cubeSystem.R j : ℝ) ≤ L * (1 + l) ^ (PC.r : ℝ) :=
      (S.R_le_mul_log_rpow j).trans (by gcongr <;> linarith)
    have hs : S.ref j * S.ref j ≤ √(S.ref j) * S.ref j :=
      mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith)) hu.le
    calc _ ≤ (L * (1 + l) ^ (PC.r : ℝ)) ^ 3 * (A * (2 * S.ref j) ^ 2) := by
          refine mul_le_mul (by gcongr) (((hA _ h0 h1).2).trans (by gcongr))
            (rAmplitude_nonneg _ _ _) (by positivity)
      _ = 4 * L ^ 3 * A * ((1 + l) ^ ((PC.r : ℝ) * (3 : ℕ)) * (S.ref j * S.ref j)) := by
          rw [Real.rpow_mul (by linarith), Real.rpow_natCast _ 3]
          ring
      _ ≤ 4 * L ^ 3 * A * ((1 + l) ^ ((PC.r : ℝ) * (3 : ℕ)) * (√(S.ref j) * S.ref j)) := by
          gcongr
      _ = 4 * L ^ 3 * A * (((1 + l) ^ ((PC.r : ℝ) * (3 : ℕ)) * √(S.ref j)) * S.ref j) := by
          ring
      _ ≤ 4 * L ^ 3 * A * (B * S.ref n) := by
          gcongr
          · exact hB _ hu hu1
          · exact S.ref_le_ref hj
      _ ≤ (4 * A + 4 * L ^ 3 * B * A) * S.ref n := by
          have := mul_nonneg hA0 (S.ref_pos n).le
          linarith

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
