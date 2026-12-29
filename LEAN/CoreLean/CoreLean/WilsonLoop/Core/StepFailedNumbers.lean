module

public import CoreLean.WilsonLoop.Core.SmallSystems
public import CoreLean.WilsonLoop.Core.StepRelativeRate

/-!
# The numbers of the failed tests for small couplings

The conditions "`γ` is small" of `lem:component-configurations`(iii) and `lem:step-component-factor` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`). With `S = LMR_{n+1}` they follow from `S²ε_n ≤ τ` and
`S⁴e^{-cS} ≤ τε_n²`, which hold for small couplings because `S` is between a multiple of `ℓ²` and one of `ℓ^r`, `ℓ = log ĝ_n^{-2}`.

## Main statements

* `CoreLean.WilsonLoop.forSmall_collar`: the two estimates.
* `CoreLean.WilsonLoop.forSmall_failedTestNumbers`: the conditions on the numbers at the failed tests.
* `CoreLean.WilsonLoop.forSmall_gain`: the lower bound of the number `g_n`.
-/

@[expose] public section

open Finset Filter

open scoped Matrix.Norms.L2Operator ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The side of a cube of `𝗋_{n+1}` against the threshold `ε_n`**: for small couplings `S²ℓ_n^{2ν}ε_n` and `S⁴e^{-cS}/ε_n²` are at most `τ`, for `S = LMR_{n+1}`. -/
theorem forSmall_collar (D : ThresholdData) (hp₀ : 0 < D.p₀) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) {ν : ℝ} (hν : 0 ≤ ν) : ForSmall D fun s C =>
    C.L = L → C.M = M → ∀ n < C.k, 1 ≤ logInv (s.ĝ n) ^ ν ∧ ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 2 * (logInv (s.ĝ n) ^ ν) ^ 2 * s.ε n ≤ τ ∧
      ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) ^ 4 * Real.exp (-(c * (C.L * C.M * C.R (n + 1) : ℕ))) ≤ τ * s.ε n ^ 2 := by
  have hA₀ := D.A₀_pos
  have hr := D.two_le_r
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hK1 : 0 < (L * M * L : ℝ) ^ 2 * D.A₀ := by positivity
  have hK2 : 0 < 24 * (2 / c) ^ 4 := by positivity
  have hcR : 0 < c / 2 * (L * M) := by positivity
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (max 2 (8 / (c / 2 * (L * M))))).and ((eventually_radius_le (2 * D.r + 2 * ν + D.p₀) (div_pos hτ hK1)).and
    (eventually_radius_le 0 (div_pos (mul_pos hτ (pow_pos hA₀ 2)) hK2))))
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs hCL hCM n hn ↦ ?_⟩
  have hx := hs.ĝ_pos n hn.le
  obtain ⟨h1, h2, h3⟩ := H _ hx ((hs.ĝ_le n hn.le).trans hγ5)
  obtain ⟨h1', -, -⟩ := H _ (hs.ĝ_pos (n + 1) hn) ((hs.ĝ_le (n + 1) hn).trans hγ5)
  have h4 := (hs.exp_collar_le hcR hn ((le_max_left _ _).trans h1') ((le_max_right _ _).trans h1')).2
  have hR := hs.R_le hn (by linarith only [(le_max_left _ _).trans h1'] : 1 ≤ logInv (s.ĝ (n + 1)))
  have hℓℓ := hs.logInv_le n.le_succ hn
  have hε : s.ε n = D.A₀ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := hs.ε_eq n hn.le
  have hexp := eq_exp_logInv hx
  have hℓ' : (0 : ℝ) ≤ logInv (s.ĝ (n + 1)) := by linarith only [(le_max_left _ _).trans h1']
  have hS : ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) = L * M * C.R (n + 1) := by rw [hCL, hCM]; push_cast; ring
  rw [← hexp] at h2 h3
  rw [hCL] at hR
  generalize s.ĝ n = x at *
  have hR2 : (C.R (n + 1) : ℝ) ≤ L * logInv x ^ D.r := hR.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hℓ' hℓℓ (by linarith only [hr])) hL'.le)
  have hℓ1 : (1 : ℝ) ≤ logInv x := by linarith only [(le_max_left _ _).trans h1]
  have hℓ0 : (0 : ℝ) < logInv x := one_pos.trans_le hℓ1
  have hx2 : Real.exp (-1 * logInv x) = x ^ 2 := by
    nth_rewrite 2 [hexp]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  generalize logInv x = ℓ at *
  rw [hS]
  have hε0 : 0 ≤ s.ε n := by rw [hε]; positivity
  refine ⟨Real.one_le_rpow hℓ1 hν, ?_, ?_⟩
  · have h5 : (L * M * C.R (n + 1) : ℝ) ≤ L * M * L * ℓ ^ D.r := by
      calc (L * M * C.R (n + 1) : ℝ) ≤ L * M * (L * ℓ ^ D.r) := mul_le_mul_of_nonneg_left hR2 (by positivity)
        _ = _ := by ring
    calc (L * M * C.R (n + 1) : ℝ) ^ 2 * (ℓ ^ ν) ^ 2 * s.ε n ≤ (L * M * L * ℓ ^ D.r) ^ 2 * (ℓ ^ ν) ^ 2 * s.ε n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 2) (sq_nonneg _)) hε0
      _ = (L * M * L : ℝ) ^ 2 * D.A₀ * (x * ℓ ^ (2 * D.r + 2 * ν + D.p₀)) := by
          rw [hε, Real.rpow_add hℓ0, Real.rpow_add hℓ0, mul_comm 2 D.r, mul_comm 2 ν, Real.rpow_mul hℓ0.le, Real.rpow_mul hℓ0.le, Real.rpow_two, Real.rpow_two]
          ring
      _ ≤ τ := (le_div_iff₀' hK1).1 h2
  · set S : ℝ := L * M * C.R (n + 1) with hSd
    have hS0 : 0 ≤ S := by positivity
    have h5 : S ^ 4 ≤ 24 * (2 / c) ^ 4 * Real.exp (c / 2 * S) := by
      have h6 := Real.pow_div_factorial_le_exp (c / 2 * S) (by positivity) 4
      have h7 : S ^ 4 = 24 * (2 / c) ^ 4 * ((c / 2 * S) ^ 4 / (Nat.factorial 4 : ℕ)) := by
        rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]]
        field_simp
      rw [h7]
      exact mul_le_mul_of_nonneg_left h6 hK2.le
    have h8 : Real.exp (-(c / 2 * S)) ≤ x ^ 2 * x ^ 2 := by
      rw [← hx2, hSd, ← mul_assoc]
      exact h4
    rw [Real.rpow_zero, mul_one] at h3
    have h9 : 24 * (2 / c) ^ 4 * x ≤ τ * D.A₀ ^ 2 := (le_div_iff₀' hK2).1 h3
    have hx1 : x ≤ 1 := by rw [hexp]; exact Real.exp_le_one_iff.2 (by linarith only [hℓ0])
    have h10 : 1 ≤ ℓ ^ D.p₀ := Real.one_le_rpow hℓ1 hp₀.le
    calc S ^ 4 * Real.exp (-(c * S)) ≤ 24 * (2 / c) ^ 4 * Real.exp (c / 2 * S) * Real.exp (-(c * S)) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = 24 * (2 / c) ^ 4 * Real.exp (-(c / 2 * S)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ 24 * (2 / c) ^ 4 * (x ^ 2 * x ^ 2) := mul_le_mul_of_nonneg_left h8 hK2.le
      _ = 24 * (2 / c) ^ 4 * x * x * x ^ 2 := by ring
      _ ≤ τ * D.A₀ ^ 2 * 1 * x ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul h9 hx1 hx.le (by positivity)) (sq_nonneg x)
      _ ≤ τ * D.A₀ ^ 2 * (ℓ ^ D.p₀) ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ h10) (by positivity)) (sq_nonneg x)
      _ = τ * s.ε n ^ 2 := by rw [hε]; ring

/-- The thresholds `ϑ_j` are proportional to the thresholds `ε_j` (Core, `def:admissible`(iv)). -/
theorem forSmall_ϑ_eq (D : ThresholdData) : ForSmall D fun s C => ∀ j ≤ C.k, s.ϑ j = D.A₁ / D.A₀ * s.ε j :=
  ⟨1 / 2, by norm_num, by norm_num, fun _ _ _ _ _ hs ↦ hs.ϑ_eq⟩

/-- **The conditions on the numbers at the failed tests hold for small couplings** (Core, `lem:component-configurations`(iii)), with a bound `η` of the plaquettes of `V_n` which is at least
`ε_n/B₃` and at most a multiple of `ℓ_n^ν ε_n`; the constants which do not depend on the couplings are fixed first. -/
theorem forSmall_failedTestNumbers {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (Q : LocalisedBackgroundConstants) {r B₃ a₁ c₀ Cα δ γ₀ C₄ a cη : ℝ} (hr : 0 < r) (hB₃ : 0 < B₃) (ha₁ : 0 < a₁) (hCα : 0 ≤ Cα) (hδ : 0 < δ) (hγ₀ : 0 < γ₀) (hC₄ : 0 ≤ C₄) (ha : 0 < a) (hcη : 0 < cη) {ν : ℝ} (hν : 0 ≤ ν) :
    ForSmall D fun s C => C.L = L → C.M = M → ∀ κ : DensityConstants C G, κ.r = r → κ.minimiser.B₃ = B₃ → a₁ ≤ κ.a₁v → (∀ j ≤ C.k, κ.ε j = ENNReal.ofReal (s.ε j)) → (∀ j ≤ C.k, κ.ϑ j = ENNReal.ofReal (s.ϑ j)) →
      κ.minimiser.IsLayerComparisonConstants κ.hr κ.hG κ.eMc c₀ Cα δ → κ.minimiser.IsDeviationActionBound κ.hr κ.hG Q γ₀ C₄ a C.eM → κ.historyTests.MinimiserSetting κ.minimiser κ.hr κ.hG κ.eMc →
      κ.minimiser.IsLocalisedBackgroundConstants κ.hr κ.hG κ.eMc Q → κ.𝔱 = TransportRule.mean C.toScales κ.hr κ.hG → 0 < κ.κs → summationR1 C.L (1 / 2) Q.δ₂ ≤ 27 * (C.M : ℝ) → 2 * a ≤ c₀ →
      ∀ n < C.k, ∀ η : ℝ, s.ε n ≤ B₃ * η → η ≤ cη * (logInv (s.ĝ n) ^ ν * s.ε n) → FailedTestNumbers κ Q c₀ Cα δ γ₀ C₄ a η n := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hδ₂ := Q.δ₂_pos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hdE : 0 < deviationEps L B₃ a := by unfold deviationEps; positivity
  have hc₂ := regAvgSmallConst_pos (G := G) hr hL
  -- the constants of the conditions
  set K₄ : ℝ := Q.K₃ * (4 * Q.Cc * Q.Cs * (B₃ * deviationEps L B₃ a)) with hK₄
  set K₅ : ℝ := 8 * N * C₄ * 1296 * deviationBStar N L B₃ a ^ 2 / (γ₀ * (D.A₁ / D.A₀) ^ 2) with hK₅
  set K₆ : ℝ := (L : ℝ) ^ 2 * (B₃ * (2 * (30 * (Real.sqrt N * cη)))) with hK₆
  set K₈ : ℝ := 2592 * Cα * (B₃ + Cα) * (2 * a) ^ 2 with hK₈
  obtain ⟨τ, ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, h9, h10, hτ⟩ := ((((((eventually_mul_le_nhdsGT 1 one_pos).and (eventually_mul_le_nhdsGT (30 * (Real.sqrt N * cη)) ha)).and
    ((eventually_mul_le_nhdsGT 4 (show 0 < 100 * (L : ℝ) ^ 2 * B₃ * deviationEps L B₃ a by positivity)).and (eventually_mul_le_nhdsGT K₄ (div_pos hA₁ hA₀)))).and
    (((eventually_mul_le_nhdsGT K₅ (Real.exp_pos (-(3 / 2 * Q.δ₂)))).and (eventually_mul_le_nhdsGT K₆ (half_pos hc₂))).and
    ((eventually_mul_le_nhdsGT 2 (mul_pos ha₁ hB₃)).and (eventually_mul_le_nhdsGT (81 * (2 ^ 27 * N) ^ 2 * K₆ ^ 4 / 2 + K₈) (show 0 < 1 / (8 * B₃ ^ 2) by positivity))))).and
    ((eventually_mul_le_nhdsGT K₈ (show 0 < γ₀ * (D.A₁ / D.A₀) ^ 2 / (16 * N) by positivity)).and ((eventually_mul_le_nhdsGT 0 one_pos).and self_mem_nhdsWithin)))).exists
  replace hτ : 0 < τ := hτ
  rw [one_mul] at h1
  have hc : 0 < min (min δ (Q.δ₂ / 8)) (Q.δ₂ / 2 / (L * M)) := lt_min (lt_min hδ (by positivity)) (by positivity)
  refine ((forSmall_basic D hp₀ hq₀ hq₁ one_pos 96).and ((forSmall_collar D hp₀ hL hM hc hτ hν).and (forSmall_ϑ_eq D))).mono fun s C ⟨⟨b1, b2, b3, b4, b5⟩, H, b6⟩ hCL hCM κ hκr hκB hκa hκε hκϑ x1 x2 x3 x4 x5 x6 x7 x8 n hn η hη1 hη2 ↦ ?_
  obtain ⟨ew, e1', e2⟩ := H hCL hCM n hn
  have hε0 := (b1 n hn.le).2.2.1
  have hε1 := (b1 (n + 1) hn).2.2.1
  have hϑ0 := (b1 n hn.le).2.2.2.1
  have hεle := (b2 n hn.le).2.1
  have hR := b5 (n + 1) hn
  have hmono := b3 n (n + 1) n.le_succ hn
  have hdouble := b4 n hn
  have hϑε := b6 n hn.le
  have t1 : (κ.ε n).toReal = s.ε n := by rw [hκε n hn.le, ENNReal.toReal_ofReal hε0.le]
  have t2 : (κ.ε (n + 1)).toReal = s.ε (n + 1) := by rw [hκε (n + 1) hn, ENNReal.toReal_ofReal hε1.le]
  have t3 : (κ.ϑ n).toReal = s.ϑ n := by rw [hκϑ n hn.le, ENNReal.toReal_ofReal hϑ0.le]
  set S : ℝ := ((C.L * C.M * C.R (n + 1) : ℕ) : ℝ) with hS
  have hSe : S = L * M * C.R (n + 1) := by rw [hS, hCL, hCM]; push_cast; ring
  have hS96 : 96 ≤ S := by
    have h11 : 1 * 1 * 96 ≤ C.L * C.M * C.R (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul (hCL ▸ hL) (hCM ▸ hM)) hR
    calc (96 : ℝ) = ((1 * 1 * 96 : ℕ) : ℝ) := by norm_num
      _ ≤ S := Nat.cast_le.2 h11
  have hS0 : 0 < S := by linarith only [hS96]
  have hS1 : 1 ≤ S := by linarith only [hS96]
  set x := s.ε n with hx
  set x' := s.ε (n + 1) with hx'
  generalize logInv (s.ĝ n) ^ ν = w at *
  have hw0 : 0 < w := one_pos.trans_le ew
  have e1 : S ^ 2 * x ≤ τ := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg S) (one_le_pow₀ ew)) hε0.le).trans e1'
  -- the powers of the side
  have p1 : S * x ≤ τ := (mul_le_mul_of_nonneg_right (le_self_pow₀ hS1 two_ne_zero) hε0.le).trans e1
  have p0 : x ≤ τ := (le_mul_of_one_le_left hε0.le hS1).trans p1
  have p1w : S * (w * x) ≤ τ := by
    have h11 : 1 * (S * (w * x)) ≤ S * w * (S * (w * x)) := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hS1 ew) (by positivity)
    calc S * (w * x) = 1 * (S * (w * x)) := (one_mul _).symm
      _ ≤ S ^ 2 * w ^ 2 * x := h11.trans_eq (by ring)
      _ ≤ τ := e1'
  have p4 : (S * (w * x)) ^ 4 ≤ τ * x ^ 2 := by
    calc (S * (w * x)) ^ 4 = (S ^ 2 * w ^ 2 * x) ^ 2 * x ^ 2 := by ring
      _ ≤ τ ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e1' 2) (sq_nonneg x)
      _ ≤ τ * x ^ 2 := mul_le_mul_of_nonneg_right (pow_le_of_le_one hτ.le h1 two_ne_zero) (sq_nonneg x)
  have hexp : ∀ {q : ℝ}, min (min δ (Q.δ₂ / 8)) (Q.δ₂ / 2 / (L * M)) ≤ q → S ^ 4 * Real.exp (-(q * S)) ≤ τ * x ^ 2 := fun hq ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hq hS0.le))) (by positivity)).trans e2
  have hloss : configLoss κ Cα δ (2 * a) n ≤ K₈ * τ * x ^ 2 := by
    have h11 := mul_le_mul_of_nonneg_left (hexp ((min_le_left _ _).trans (min_le_left _ _))) (show 0 ≤ K₈ by positivity)
    unfold configLoss
    rw [hκB, ← hS, neg_mul]
    calc 2592 * Cα * (B₃ + Cα) * S ^ 4 * (2 * a) ^ 2 * Real.exp (-(δ * S)) = K₈ * (S ^ 4 * Real.exp (-(δ * S))) := by rw [hK₈]; ring
      _ ≤ _ := h11.trans_eq (by ring)
  have hη0 : 0 ≤ η := (pos_of_mul_pos_right (hε0.trans_le hη1) hB₃.le).le
  have hη6 : (C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * (2 * (30 * S * (Real.sqrt N * η)))) ≤ K₆ * (S * (w * x)) := by
    rw [hκB, hCL, hK₆]
    calc (L : ℝ) ^ 2 * (B₃ * (2 * (30 * S * (Real.sqrt N * η)))) = (L : ℝ) ^ 2 * (B₃ * (2 * (30 * S * Real.sqrt N))) * η := by ring
      _ ≤ (L : ℝ) ^ 2 * (B₃ * (2 * (30 * S * Real.sqrt N))) * (cη * (w * x)) := mul_le_mul_of_nonneg_left hη2 (by positivity)
      _ = _ := by ring
  have hx'2 : x ^ 2 ≤ x' ^ 2 := pow_le_pow_left₀ hε0.le hmono 2
  have hK₆0 : 0 ≤ K₆ := by positivity
  exact {
    comparison := x1
    deviationAction := x2
    setting := x3
    localised := x4
    mean := x5
    κs_pos := x6
    fifty_le_R := by omega
    LR_le := by
      have h11 := Nat.mul_le_mul C.L_pos hR
      omega
    summation := x7
    ε_pos := t1 ▸ hε0
    ε_succ_pos := t2 ▸ hε1
    ϑ_pos := t3 ▸ hϑ0
    η_nonneg := hη0
    η_le := by
      have h11 := mul_le_mul_of_nonneg_left p1w (show 0 ≤ 30 * (Real.sqrt N * cη) by positivity)
      calc 30 * S * (Real.sqrt N * η) = 30 * S * Real.sqrt N * η := by ring
        _ ≤ 30 * S * Real.sqrt N * (cη * (w * x)) := mul_le_mul_of_nonneg_left hη2 (by positivity)
        _ = 30 * (Real.sqrt N * cη) * (S * (w * x)) := by ring
        _ ≤ a := h11.trans h2
    a_le := x8
    ε_le := by
      rw [t1, hκB, hCL]
      linarith only [h3, p0]
    cube_le := by
      rw [t3, hκB, hCL, hϑε, LocalisedBackgroundConstants.ρ]
      have h11 : Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) ≤ τ * x := by
        have h12 : Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) ≤ Real.exp (-(min (min δ (Q.δ₂ / 8)) (Q.δ₂ / 2 / (L * M)) * S)) := by
          refine Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_right _ _) hS0.le).trans ?_))
          have h13 : Q.δ₂ / 2 / (L * M) * S = Q.δ₂ / 2 * C.R (n + 1) := by
            rw [hSe]
            field_simp
          rw [h13]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))) (by positivity)
        calc _ ≤ _ := h12
          _ ≤ S ^ 4 * Real.exp (-(min (min δ (Q.δ₂ / 8)) (Q.δ₂ / 2 / (L * M)) * S)) := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hS1)
          _ ≤ τ * x ^ 2 := e2
          _ ≤ τ * x := mul_le_mul_of_nonneg_left (pow_le_of_le_one hε0.le hεle two_ne_zero) hτ.le
      have hK₄0 : 0 ≤ K₄ := mul_nonneg Q.K₃_nonneg (mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg (by positivity))
      calc Q.K₃ * (4 * Q.Cc * Q.Cs * (B₃ * deviationEps L B₃ a) * Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ)))) =
            K₄ * Real.exp (-(Q.δ₂ / 2 * ((C.M₂ * C.R (n + 1) : ℕ) : ℝ))) := by rw [hK₄]; ring
        _ ≤ K₄ * (τ * x) := mul_le_mul_of_nonneg_left h11 hK₄0
        _ = K₄ * τ * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 hε0.le
    radius_le := by
      have h11 : 8 * N * C₄ * (deviationBondCount C.L C.M (C.R (n + 1)) : ℝ) * deviationBStar N C.L κ.minimiser.B₃ a ^ 2 / (γ₀ * (κ.ϑ n).toReal ^ 2) ≤ Real.exp (Q.δ₂ / 2 * (S / 4 - 3)) := by
        have h12 : (deviationBondCount C.L C.M (C.R (n + 1)) : ℝ) = 1296 * S ^ 4 := by
          rw [deviationBondCount, hS]
          push_cast
          ring
        have h13 : 8 * N * C₄ * (deviationBondCount C.L C.M (C.R (n + 1)) : ℝ) * deviationBStar N C.L κ.minimiser.B₃ a ^ 2 / (γ₀ * (κ.ϑ n).toReal ^ 2) = K₅ * (S ^ 4 / x ^ 2) := by
          rw [h12, t3, hκB, hϑε, hK₅, hCL]
          field_simp
        have h14 : S ^ 4 / x ^ 2 ≤ τ * Real.exp (Q.δ₂ / 8 * S) := by
          have h15 := hexp ((min_le_left _ _).trans (min_le_right _ _))
          rw [div_le_iff₀ (by positivity)]
          calc S ^ 4 = S ^ 4 * Real.exp (-(Q.δ₂ / 8 * S)) * Real.exp (Q.δ₂ / 8 * S) := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ ≤ τ * x ^ 2 * Real.exp (Q.δ₂ / 8 * S) := mul_le_mul_of_nonneg_right h15 (Real.exp_pos _).le
            _ = _ := by ring
        have hK₅0 : 0 ≤ K₅ := by positivity
        rw [h13]
        calc K₅ * (S ^ 4 / x ^ 2) ≤ K₅ * (τ * Real.exp (Q.δ₂ / 8 * S)) := mul_le_mul_of_nonneg_left h14 hK₅0
          _ = K₅ * τ * Real.exp (Q.δ₂ / 8 * S) := by ring
          _ ≤ Real.exp (-(3 / 2 * Q.δ₂)) * Real.exp (Q.δ₂ / 8 * S) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ = _ := by
              rw [← Real.exp_add]
              congr 1
              ring
      have h16 : κ.minimiser.testRadius Q γ₀ C₄ a κ.historyTests n ≤ S / 4 - 3 := by
        refine max_le (by linarith only [hS96]) ?_
        have h17 : Real.log (8 * N * C₄ * (deviationBondCount C.L C.M (C.R (n + 1)) : ℝ) * deviationBStar N C.L κ.minimiser.B₃ a ^ 2 / (γ₀ * (κ.ϑ n).toReal ^ 2)) ≤ Q.δ₂ / 2 * (S / 4 - 3) := by
          rcases eq_or_lt_of_le (show 0 ≤ 8 * N * C₄ * (deviationBondCount C.L C.M (C.R (n + 1)) : ℝ) * deviationBStar N C.L κ.minimiser.B₃ a ^ 2 / (γ₀ * (κ.ϑ n).toReal ^ 2) by positivity) with h18 | h18
          · rw [← h18, Real.log_zero]
            exact mul_nonneg (by positivity) (by linarith only [hS96])
          · exact (Real.log_le_iff_le_exp h18).2 h11
        calc 2 / Q.δ₂ * _ ≤ 2 / Q.δ₂ * (Q.δ₂ / 2 * (S / 4 - 3)) := mul_le_mul_of_nonneg_left h17 (by positivity)
          _ = _ := by field_simp
      linarith only [h16]
    average_le := by
      refine (hη6.trans ((mul_le_mul_of_nonneg_left p1w hK₆0).trans h6)).trans_eq ?_
      rw [hκr, hCL]
    ε_succ_le := by
      rw [t2, hκB, div_le_iff₀ hB₃]
      calc x' ≤ 2 * x := hdouble
        _ ≤ 2 * τ := mul_le_mul_of_nonneg_left p0 zero_le_two
        _ ≤ a₁ * B₃ := h7
        _ ≤ _ := mul_le_mul_of_nonneg_right hκa hB₃.le
    loss_plaquette := by
      rw [t2]
      have h11 : ((C.L : ℝ) ^ 2 * (κ.minimiser.B₃ * (2 * (30 * S * (Real.sqrt N * η))))) ^ 4 ≤ K₆ ^ 4 * (τ * x ^ 2) := by
        refine (pow_le_pow_left₀ (by rw [hκB]; positivity) hη6 4).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left p4 (by positivity)
      rw [hκB] at h11 ⊢
      calc 81 * (2 ^ 27 * N) ^ 2 * ((C.L : ℝ) ^ 2 * (B₃ * (2 * (30 * S * (Real.sqrt N * η))))) ^ 4 / 2 + configLoss κ Cα δ (2 * a) n
          ≤ 81 * (2 ^ 27 * N) ^ 2 * (K₆ ^ 4 * (τ * x ^ 2)) / 2 + K₈ * τ * x ^ 2 := add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h11 (by positivity)) zero_le_two) hloss
        _ = (81 * (2 ^ 27 * N) ^ 2 * K₆ ^ 4 / 2 + K₈) * τ * x ^ 2 := by ring
        _ ≤ 1 / (8 * B₃ ^ 2) * x' ^ 2 := mul_le_mul h8 hx'2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    loss_deviation := by
      rw [t3, hϑε]
      calc _ ≤ K₈ * τ * x ^ 2 := hloss
        _ ≤ γ₀ * (D.A₁ / D.A₀) ^ 2 / (16 * N) * x ^ 2 := mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
        _ = _ := by ring
    action_le := by
      refine (min_le_left _ _).trans ?_
      rw [t2, hκB, div_le_iff₀ (by positivity)]
      have h11 : x' ^ 2 ≤ 4 * x ^ 2 := (pow_le_pow_left₀ hε1.le hdouble 2).trans_eq (by ring)
      have h12 : x ^ 2 ≤ (B₃ * η) ^ 2 := pow_le_pow_left₀ hε0.le hη1 2
      calc x' ^ 2 ≤ 4 * x ^ 2 := h11
        _ ≤ 4 * (B₃ * η) ^ 2 := mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = _ := by ring }

/-- **The gain of a failed test is large against the cost of the gauge fixing** (Core, after `lem:step-relative-factor`): `g_n ≥ ⅓c_fA₁²ℓ_n^{2p₀}` for small couplings when `2p₀ > 4r`. -/
theorem forSmall_gain {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (D : ThresholdData) (hp : 4 * D.r < 2 * D.p₀) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) {cf : ℝ} (hcf : 0 < cf) :
    ForSmall D fun s C => C.L = L → C.M = M → ∀ n < C.k, 1 / 3 * cf * D.A₁ ^ 2 * logInv (s.ĝ n) ^ (2 * D.p₀) ≤ stepGain C hG cf (s.g n) (s.ε n) (s.ϑ n) n := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hr := D.two_le_r
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  set d := Module.finrank ℝ (GaugeGroup.LieSpace hG) with hd
  set K : ℝ := 4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ d * D.A₀ ^ d with hK
  have hK0 : 0 < K := by have := Real.pi_pos; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = (2 * D.p₀ - 4 * D.r) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith only [hp]
  have hp₀ : 0 < D.p₀ := by linarith only [hp, hr]
  set B : ℝ := |Real.log K| + D.p₀ * d / η with hB
  have hB0 : 0 ≤ B := by positivity
  set K' : ℝ := (L : ℝ) ^ 4 * (5 * (M * L)) ^ 4 * B with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hlim : ∀ᶠ ℓ : ℝ in atTop, K' * ℓ ^ (-η) ≤ 1 / 3 * cf * D.A₁ ^ 2 := by
    have h1 := (tendsto_rpow_neg_atTop hη0).const_mul K'
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by positivity)
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually ((eventually_ge_atTop 1).and hlim)
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs hCL hCM n hn ↦ ?_⟩
  have hx := hs.ĝ_pos n hn.le
  obtain ⟨h1, h2⟩ := H _ hx ((hs.ĝ_le n hn.le).trans hγ5)
  obtain ⟨h1', -⟩ := H _ (hs.ĝ_pos (n + 1) hn) ((hs.ĝ_le (n + 1) hn).trans hγ5)
  have hR := hs.R_le hn h1'
  have hℓℓ := hs.logInv_le n.le_succ hn
  have hg1 := hs.ĝ_le_g n hn.le
  have hg2 := hs.g_le_ĝ n hn.le
  have hg0 := hx.trans_le hg1
  have hε : s.ε n = D.A₀ * s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := hs.ε_eq n hn.le
  have hϑ : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn.le
  rw [hCL] at hR
  have hℓ0 : (0 : ℝ) < logInv (s.ĝ n) := one_pos.trans_le h1
  have hR2 : (C.R (n + 1) : ℝ) ≤ L * logInv (s.ĝ n) ^ D.r :=
    hR.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans h1') hℓℓ (by linarith only [hr])) hL'.le)
  unfold stepGain CoreTerm.gaugeCost
  rw [hCL, hCM, ← hd]
  generalize s.ĝ n = x at *
  generalize s.g n = g at *
  generalize logInv x = ℓ at *
  have hℓp : 0 < ℓ ^ D.p₀ := Real.rpow_pos_of_pos hℓ0 _
  have hε0 : 0 < s.ε n := by rw [hε]; positivity
  -- the gain
  have h3 : 2 / 3 * D.A₁ ^ 2 * ℓ ^ (2 * D.p₀) ≤ (s.ϑ n / g) ^ 2 := by
    have h4 : g ^ 2 ≤ 3 / 2 * x ^ 2 := by
      calc g ^ 2 ≤ (Real.sqrt (3 / 2) * x) ^ 2 := pow_le_pow_left₀ hg0.le hg2 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have h5 : s.ϑ n = D.A₁ * x * ℓ ^ D.p₀ := by rw [hϑ, hε]; field_simp
    rw [h5, div_pow, le_div_iff₀ (by positivity), mul_comm 2 D.p₀, Real.rpow_mul hℓ0.le, Real.rpow_two]
    calc 2 / 3 * D.A₁ ^ 2 * (ℓ ^ D.p₀) ^ 2 * g ^ 2 ≤ 2 / 3 * D.A₁ ^ 2 * (ℓ ^ D.p₀) ^ 2 * (3 / 2 * x ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  -- the logarithm of the cost of a point
  have h6 : Real.log (4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ d * (s.ε n / g) ^ d) ≤ B * ℓ ^ η := by
    have h7 : s.ε n / g ≤ D.A₀ * ℓ ^ D.p₀ := by
      rw [div_le_iff₀ hg0, hε]
      calc D.A₀ * x * ℓ ^ D.p₀ = D.A₀ * ℓ ^ D.p₀ * x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hg1 (by positivity)
    have hC : 0 < 4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ d := by have := Real.pi_pos; positivity
    have h8 : 4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ d * (s.ε n / g) ^ d ≤ K * (ℓ ^ D.p₀) ^ d := by
      rw [hK, mul_assoc _ (D.A₀ ^ d), ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hε0.le hg0.le) h7 d) hC.le
    have h9 : 1 ≤ ℓ ^ η := Real.one_le_rpow h1 hη0.le
    calc _ ≤ Real.log (K * (ℓ ^ D.p₀) ^ d) := Real.log_le_log (mul_pos hC (pow_pos (div_pos hε0 hg0) d)) h8
      _ = Real.log K + D.p₀ * d * Real.log ℓ := by
          rw [Real.log_mul hK0.ne' (pow_pos hℓp d).ne', Real.log_pow, Real.log_rpow hℓ0]
          ring
      _ ≤ |Real.log K| * ℓ ^ η + D.p₀ * d * (ℓ ^ η / η) :=
          add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h9)) (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hℓ0.le hη0) (by positivity))
      _ = _ := by rw [hB]; ring
  -- the number of the points
  have h10 : ((L ^ 4 - 1 : ℕ) : ℝ) * ((5 * (M * C.R (n + 1))) ^ 4 : ℕ) ≤ (L : ℝ) ^ 4 * (5 * (M * L)) ^ 4 * ℓ ^ (4 * D.r) := by
    have h11 : ((L ^ 4 - 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ 4 := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.2 (Nat.sub_le _ _)
    have h12 : (((5 * (M * C.R (n + 1))) ^ 4 : ℕ) : ℝ) ≤ (5 * (M * L)) ^ 4 * ℓ ^ (4 * D.r) := by
      rw [mul_comm 4 D.r, Real.rpow_mul hℓ0.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, ← mul_pow]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      calc (5 * (M * C.R (n + 1)) : ℝ) ≤ 5 * (M * (L * ℓ ^ D.r)) := by gcongr
        _ = _ := by ring
    calc _ ≤ (L : ℝ) ^ 4 * ((5 * (M * L)) ^ 4 * ℓ ^ (4 * D.r)) := mul_le_mul h11 h12 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have h13 : ((L ^ 4 - 1 : ℕ) : ℝ) * ((5 * (M * C.R (n + 1))) ^ 4 : ℕ) * Real.log (4 * Real.exp (1 / 2) * (Real.pi * Real.sqrt N / 2) ^ d * (s.ε n / g) ^ d) ≤
      1 / 3 * cf * D.A₁ ^ 2 * ℓ ^ (2 * D.p₀) := by
    have h14 : ℓ ^ (4 * D.r) * ℓ ^ η = ℓ ^ (-η) * ℓ ^ (2 * D.p₀) := by
      rw [← Real.rpow_add hℓ0, ← Real.rpow_add hℓ0]
      congr 1
      rw [hη]
      ring
    calc _ ≤ ((L ^ 4 - 1 : ℕ) : ℝ) * ((5 * (M * C.R (n + 1))) ^ 4 : ℕ) * (B * ℓ ^ η) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ ≤ (L : ℝ) ^ 4 * (5 * (M * L)) ^ 4 * ℓ ^ (4 * D.r) * (B * ℓ ^ η) := mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = K' * (ℓ ^ (4 * D.r) * ℓ ^ η) := by rw [hK']; ring
      _ = K' * ℓ ^ (-η) * ℓ ^ (2 * D.p₀) := by rw [h14]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hℓ0.le _)
  have h15 := mul_le_mul_of_nonneg_left h3 hcf.le
  linarith only [h13, h15]

end CoreLean.WilsonLoop

end

end
