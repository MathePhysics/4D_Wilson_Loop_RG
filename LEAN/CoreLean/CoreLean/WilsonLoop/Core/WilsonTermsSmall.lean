module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.WilsonTerms

/-!
# The bound of the Wilson terms tends to zero with the coupling

"The numbers" at the end of the proof of `prop:wilson-terms` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): each of the four numbers whose sum is `η_W`
(`wilsonTermsBound`) tends to zero with the last coupling, uniformly in the admissible systems and
in the orders.

With `x = log ĝ_n⁻²`, `(M R_{h+1})⁴ N` is at most a constant times `x^{4r+1}`.  So the first and the
third number are thresholds `c ĝ_n x^p`; the fourth is one, as `e^{-cMR_n}` is smaller than `ĝ_n³`.
In the second the powers of the coupling cancel, and `L^{-2N} ≤ x^{-2(p₀ + q₁ + 7r + 1)}` leaves a
negative power of `x`.

## Main statements

In the namespace `CoreLean.WilsonLoop.AdmissibleConstants`:

* `eventually_R_oldOrder_succ_le`: `R_{h+1} ≤ 2^r L x^r` at small couplings.
* `wilsonTermsBound_le`: the four numbers at one coupling.
* `exists_wilsonTermsBound_le`: `η_W` is small at small couplings;
  `exists_wilsonTermsBound_le_of_threshold`: the same for a threshold with another power of `ℓ`.

## References

* Core, `prop:wilson-terms`, `def:admissible` and the remark after it, `lem:component-sizes`(iv).
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **`R_{h+1} ≤ 2^r L (log ĝ_n⁻²)^r`** for the old order `h = n - N(n) < n` (Core,
`prop:wilson-terms`, "The numbers"), at every order of every admissible system with a small last
coupling: `log ĝ_{h+1}⁻² ≤ 2 log ĝ_n⁻²`, since `N(n)` is small against `log ĝ_n⁻²`. -/
theorem eventually_R_oldOrder_succ_le (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, n - S.depth a ĝ n < n →
        (S.R (n - S.depth a ĝ n + 1) : ℝ) ≤
          2 ^ a.r * L * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by
  have hr : 0 ≤ a.r := two_pos.le.trans a.two_le_r
  filter_upwards [a.eventually_mul_depth_le_rpow hL 2 one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hN hx S ĝ h hg hSL n hn hold
  have hN := hN h hg hSL n hn
  have hx := hx h hg n hn
  rw [Real.rpow_one] at hN
  set l := n - S.depth a ĝ n + 1 with hl
  have hln : l ≤ n := hold
  have hy := hx.trans (h.log_ref_anti hln hn)
  have hsub : ((n - l : ℕ) : ℝ) ≤ S.depth a ĝ n := by
    exact_mod_cast (by omega : n - l ≤ S.depth a ĝ n)
  have h2 := h.isCouplingSequence_ref.log_le_two_mul_log a.β₀_pos.le a.β₀_le hln hn
    (h.ref_pos (hln.trans hn)) (h.ref_pos hn) (by linarith) (by nlinarith)
  calc (S.R l : ℝ) ≤ S.L * Real.log (ĝ l ^ (-2 : ℤ)) ^ a.r :=
        h.R_le_mul_log_rpow (hln.trans hn) (Real.one_le_rpow hy hr)
    _ ≤ S.L * (2 * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.r := by gcongr
    _ = _ := by
        rw [Real.mul_rpow zero_le_two (by linarith), hSL]
        ring

/-- **The four numbers of `prop:wilson-terms` at one coupling** `t ≤ g`, with `x ≥ 1` in the place
of `log t⁻²`: if `R' ≤ K₁x^r` and `N ≤ x` for the length `R'` and the depth `N`, `x^ν ≤ L^N`, and
`e^{-cMR} ≤ t³`, then `η_W` is at most three thresholds and a power of `x`. -/
theorem wilsonTermsBound_le {C : CubeSystem} {P : ROperationParams} {n : ℕ}
    {C₀ c g ε t x r p₀ p₁ ν K₁ E A₁ : ℝ} (hC₀ : 0 ≤ C₀) (ht : 0 < t) (htg : t ≤ g) (hx : 1 ≤ x)
    (hE : 0 ≤ E) (hA₁ : 0 ≤ A₁) (hp : p₁ ≤ p₀)
    (hR : (C.R (P.oldOrder n + 1) : ℝ) ≤ K₁ * x ^ r) (hN : (P.depth : ℝ) ≤ x)
    (hL : x ^ ν ≤ (C.L : ℝ) ^ P.depth) (hδ : P.δ' n = A₁ * t * x ^ p₁)
    (hε : ε = E * t * x ^ p₀) (hexp : Real.exp (-(c * (C.M * C.R n))) ≤ t ^ 3) :
    wilsonTermsBound C P n C₀ c g ε ≤
      C₀ * (C.M * K₁) ^ 4 * A₁ ^ 3 / P.aStar * t * x ^ (4 * r + 1 + 3 * p₁) +
      C₀ * (C.L * C.M * K₁) ^ 4 * (C.M ^ 7 * E) * (A₁ + C.M ^ 7 * E) *
        x ^ (4 * r + 1 + 2 * p₀ - 2 * ν) +
      C₀ * (C.M * K₁) ^ 4 * (C.M ^ 6 * E) * A₁ ^ 2 * t * x ^ (4 * r + 1 + p₀ + 2 * p₁) +
      C₀ * (C.M * K₁) ^ 4 * P.aStar * t * x ^ (4 * r + 1) := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have ha := P.aStar_pos
  have hM : (0 : ℝ) ≤ C.M := Nat.cast_nonneg _
  have hCL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hg : 0 < g := ht.trans_le htg
  have h4 : (x ^ r) ^ 4 * x = x ^ (4 * r + 1) := by
    rw [Real.rpow_add_one hx₀.ne', ← Real.rpow_natCast (x ^ r), ← Real.rpow_mul hx₀.le]
    norm_num [mul_comm]
  -- the volume factor
  have hV (b : ℝ) (hb : 0 ≤ b) : (b * C.R (P.oldOrder n + 1)) ^ 4 * P.depth ≤
      (b * K₁) ^ 4 * x ^ (4 * r + 1) := by
    calc (b * C.R (P.oldOrder n + 1)) ^ 4 * P.depth ≤ (b * (K₁ * x ^ r)) ^ 4 * x := by gcongr
      _ = (b * K₁) ^ 4 * ((x ^ r) ^ 4 * x) := by ring
      _ = _ := by rw [h4]
  have hV₁ := hV _ hM
  have hV₂ := hV _ (mul_nonneg hCL.le hM)
  have hgt : 1 / g ^ 2 ≤ 1 / t ^ 2 := by gcongr
  have hδ₀ := P.δ'_pos n
  have hε₀ : 0 ≤ ε := by rw [hε]; positivity
  have hd2 : (x ^ p₁) ^ 2 = x ^ (2 * p₁) := by
    rw [← Real.rpow_natCast (x ^ p₁), ← Real.rpow_mul hx₀.le, mul_comm]; norm_num
  have hd3 : (x ^ p₁) ^ 3 = x ^ (3 * p₁) := by
    rw [← Real.rpow_natCast (x ^ p₁), ← Real.rpow_mul hx₀.le, mul_comm]; norm_num
  have he2 : (x ^ p₀) ^ 2 = x ^ (2 * p₀) := by
    rw [← Real.rpow_natCast (x ^ p₀), ← Real.rpow_mul hx₀.le, mul_comm]; norm_num
  have hl2 : x ^ (2 * ν) ≤ (C.L : ℝ) ^ (2 * P.depth) := by
    calc x ^ (2 * ν) = (x ^ ν) ^ 2 := by
          rw [← Real.rpow_natCast (x ^ ν), ← Real.rpow_mul hx₀.le, mul_comm]; norm_num
      _ ≤ ((C.L : ℝ) ^ P.depth) ^ 2 := by gcongr
      _ = _ := by rw [← pow_mul, mul_comm]
  unfold wilsonTermsBound
  gcongr ?_ + ?_ + ?_ + ?_
  · calc C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * P.δ' n ^ 3 / (g ^ 2 * P.aStar)
        = C₀ * ((C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth) * P.δ' n ^ 3 / P.aStar *
            (1 / g ^ 2) := by field_simp
      _ ≤ C₀ * ((C.M * K₁) ^ 4 * x ^ (4 * r + 1)) * P.δ' n ^ 3 / P.aStar * (1 / t ^ 2) := by
          gcongr
      _ = C₀ * (C.M * K₁) ^ 4 * A₁ ^ 3 / P.aStar * t * (x ^ (4 * r + 1) * (x ^ p₁) ^ 3) := by
          rw [hδ]; field_simp
      _ = _ := by rw [hd3, ← Real.rpow_add hx₀]
  · have hsum : P.δ' n + C.M ^ 7 * ε ≤ (A₁ + C.M ^ 7 * E) * t * x ^ p₀ := by
      rw [hδ, hε]
      calc A₁ * t * x ^ p₁ + C.M ^ 7 * (E * t * x ^ p₀)
          ≤ A₁ * t * x ^ p₀ + C.M ^ 7 * (E * t * x ^ p₀) := by gcongr
        _ = _ := by ring
    calc C₀ * (C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (C.M ^ 7 * ε) *
          (P.δ' n + C.M ^ 7 * ε) / (g ^ 2 * (C.L : ℝ) ^ (2 * P.depth))
        = C₀ * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth) * (C.M ^ 7 * ε) *
          (P.δ' n + C.M ^ 7 * ε) * (1 / g ^ 2) * (1 / (C.L : ℝ) ^ (2 * P.depth)) := by field_simp
      _ ≤ C₀ * ((C.L * C.M * K₁) ^ 4 * x ^ (4 * r + 1)) * (C.M ^ 7 * ε) *
          ((A₁ + C.M ^ 7 * E) * t * x ^ p₀) * (1 / t ^ 2) * (1 / x ^ (2 * ν)) := by gcongr
      _ = C₀ * (C.L * C.M * K₁) ^ 4 * (C.M ^ 7 * E) * (A₁ + C.M ^ 7 * E) *
          (x ^ (4 * r + 1) * (x ^ p₀) ^ 2 / x ^ (2 * ν)) := by rw [hε]; field_simp
      _ = _ := by rw [he2, ← Real.rpow_add hx₀, ← Real.rpow_sub hx₀]
  · calc C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (C.M ^ 6 * ε) * P.δ' n ^ 2 / g ^ 2
        = C₀ * ((C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth) * (C.M ^ 6 * ε) * P.δ' n ^ 2 *
            (1 / g ^ 2) := by field_simp
      _ ≤ C₀ * ((C.M * K₁) ^ 4 * x ^ (4 * r + 1)) * (C.M ^ 6 * ε) * P.δ' n ^ 2 *
            (1 / t ^ 2) := by gcongr
      _ = C₀ * (C.M * K₁) ^ 4 * (C.M ^ 6 * E) * A₁ ^ 2 * t *
            (x ^ (4 * r + 1) * x ^ p₀ * (x ^ p₁) ^ 2) := by rw [hδ, hε]; field_simp
      _ = _ := by rw [hd2, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
  · calc C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * P.aStar /
          (g ^ 2 * Real.exp (c * (C.M * C.R n)))
        = C₀ * ((C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth) * P.aStar * (1 / g ^ 2) *
            Real.exp (-(c * (C.M * C.R n))) := by rw [Real.exp_neg]; field_simp
      _ ≤ C₀ * ((C.M * K₁) ^ 4 * x ^ (4 * r + 1)) * P.aStar * (1 / t ^ 2) * t ^ 3 := by gcongr
      _ = _ := by field_simp

/-- `η_W` increases with the bound of the plaquettes. -/
theorem _root_.CoreLean.WilsonLoop.wilsonTermsBound_mono (C : CubeSystem) (P : ROperationParams) (n : ℕ) {C₀ c g ε ε' : ℝ}
    (hC₀ : 0 ≤ C₀) (hε : 0 ≤ ε) (h : ε ≤ ε') : wilsonTermsBound C P n C₀ c g ε ≤ wilsonTermsBound C P n C₀ c g ε' := by
  have hδ := (P.δ'_pos n).le
  have ha := P.aStar_pos.le
  have hε' := hε.trans h
  unfold wilsonTermsBound
  gcongr

/-- **`η_W` tends to zero with `γ` for every threshold in the place of `δ'_n` which is `A ĝ_n ℓ^p`**
(Core, `prop:wilson-terms`, "The error"), if `4r + 1 + 2q < 2(p₀ + q₁ + 7r + 1)` for an exponent
`q ≥ p, p₀`. For `p = p₁` it is the threshold of the operation, for `p = p₀ + 3r` the bound of the
last assertion. -/
theorem exists_wilsonTermsBound_le_of_threshold (hL : 1 < L) (M : ℕ) {C₀ c B η A p q : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hB : 0 ≤ B) (hη : 0 < η) (hA : 0 ≤ A) (hpq : p ≤ q)
    (hq₀ : a.p₀ ≤ q) (hqs : 4 * a.r + 1 + 2 * q < 2 * a.depthExponent) (aStar : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
        P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = couplingThreshold A p (ĝ n) →
        wilsonTermsBound S.toCubeSystem P n C₀ c (S.coupling n) (B * S.ε n) ≤ η := by
  have hr := a.two_le_r
  have hη4 : 0 < η / 4 := by positivity
  set K₁ : ℝ := 2 ^ a.r * L with hK₁
  set E := B * a.A₀ with hE
  have hE₀ : 0 ≤ E := mul_nonneg hB a.A₀_pos.le
  set s := 4 * a.r + 1 + 2 * q - 2 * a.depthExponent with hs
  have hs₀ : s < 0 := by
    rw [hs]
    linarith only [hqs]
  have hthr (A p : ℝ) : ∀ᶠ g in 𝓝[>] (0 : ℝ), couplingThreshold A p g ≤ η / 4 :=
    (tendsto_couplingThreshold A p).eventually (ge_mem_nhds hη4)
  have hpow : ∀ᶠ x : ℝ in atTop, C₀ * (L * M * K₁) ^ 4 * (M ^ 7 * E) * (A + M ^ 7 * E) *
      x ^ s ≤ η / 4 := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.2 hs₀)).const_mul
      (C₀ * (L * M * K₁) ^ 4 * (M ^ 7 * E) * (A + M ^ 7 * E))
    rw [mul_zero, neg_neg] at h
    exact h.eventually (ge_mem_nhds hη4)
  obtain ⟨γ₀, hγ₀, hR, hN, hx, h⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_R_oldOrder_succ_le hL).and ((a.eventually_mul_depth_le_rpow hL 1 one_pos).and
      ((a.eventually_forall_log_ref ((eventually_ge_atTop 1).and hpow)).and
      (a.eventually_forall_ref
        (((hthr (C₀ * (M * K₁) ^ 4 * A ^ 3 / aStar) (4 * a.r + 1 + 3 * p)).and
          (hthr (C₀ * (M * K₁) ^ 4 * (M ^ 6 * E) * A ^ 2)
            (4 * a.r + 1 + q + 2 * p))).and
          ((hthr (C₀ * (M * K₁) ^ 4 * aStar) (4 * a.r + 1)).and
          (eventually_mul_exp_le_couplingThreshold 1 0 one_pos (by positivity : 0 < c / 3)
            (one_lt_two.trans_le hr))))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P hPa n hn hold hdep hδ ↦ ?_⟩
  obtain ⟨⟨h₁, h₃⟩, h₄, h₅⟩ := h hS hg n hn
  obtain ⟨hx₁, h₂⟩ := hx hS hg n hn
  have hN := hN hS hg hSL n hn
  rw [one_mul, Real.rpow_one] at hN
  rw [OperationParams.oldOrder, hdep] at hold
  have hR := hR hS hg hSL n hn hold
  have ht := hS.ref_pos hn
  have hM₁ : (1 : ℝ) ≤ S.M := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos S.L_pos _).ne'
  have hexp : Real.exp (-(c * (S.M * S.R n))) ≤ ĝ n ^ 3 := by
    have h := h₅ _ ((hS.log_rpow_le_R hn).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₁))
    rw [couplingThreshold, Real.rpow_zero, one_mul, one_mul, mul_one] at h
    calc Real.exp (-(c * (S.M * S.R n))) = Real.exp (-(c / 3 * (S.M * S.R n))) ^ 3 := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ _ := by gcongr
  have hLN : Real.log (ĝ n ^ (-2 : ℤ)) ^ a.depthExponent ≤ (S.L : ℝ) ^ P.depth := by
    have h := CubeSystem.zpow_neg_depthPrime_le (C := S.toCubeSystem) (a := a) (ĝ := ĝ) (j := n)
      (CubeSystem.exists_zpow_neg_le _ _ (by linarith))
    refine ((CubeSystem.zpow_neg_le_rpow_neg_iff (by linarith)).1 h).trans ?_
    rw [hdep]
    exact pow_le_pow_right₀ (by exact_mod_cast S.L_pos) CubeSystem.depthPrime_le_depth
  have H := wilsonTermsBound_le (C := S.toCubeSystem) (P := P) (n := n) (c := c)
    (ε := E * ĝ n * Real.log (ĝ n ^ (-2 : ℤ)) ^ q) (E := E) hC₀ ht (hS.ref_le_coupling n hn) hx₁ hE₀ hA hpq
    (by rwa [OperationParams.oldOrder, hdep]) (hdep ▸ hN) hLN (hδ.trans (by rw [couplingThreshold])) rfl hexp
  have hε : B * S.ε n ≤ E * ĝ n * Real.log (ĝ n ^ (-2 : ℤ)) ^ q := by
    rw [hS.ε_eq n hn, couplingThreshold, hE]
    refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ hq₀) (mul_nonneg hE₀ ht.le))
  refine (wilsonTermsBound_mono _ P n hC₀ (mul_nonneg hB (S.ε_pos n hn).le) hε).trans ?_
  rw [hPa, hSL, hSM] at H
  simp only [couplingThreshold] at h₁ h₃ h₄
  linarith only [H, h₁, h₂, h₃, h₄]

/-- **`η_W` tends to zero with `γ`** (Core, `prop:wilson-terms`, "each of which tends to zero with
`γ`"): for constants `a` of an admissible system with `q₁ ≥ 0`, the blocking factor `L`, the block
size `M`, the constant `a_⋆`, numbers `C₀ ≥ 0`, `c > 0` and `B ≥ 0`, and a bound `η > 0` there is
`γ₀ > 0`, such that `η_W ≤ η` at the bound `B ε_n` of the plaquettes, at every order `n` of every
admissible system with `ĝ_k ≤ γ₀`, for the operation with the threshold `δ'_n` and the depth of
`def:admissible`.  As the four numbers are nonnegative, each of them is at most `η`.  (The proof of
`prop:wilson-terms` uses `B = 5`.) -/
theorem exists_wilsonTermsBound_le (hq : 0 ≤ a.q₁) (hL : 1 < L) (M : ℕ) {C₀ c B η : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hB : 0 ≤ B) (hη : 0 < η) (aStar : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
        P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
        wilsonTermsBound S.toCubeSystem P n C₀ c (S.coupling n) (B * S.ε n) ≤ η := by
  exact a.exists_wilsonTermsBound_le_of_threshold hL M hC₀ hc hB hη a.A₁_pos.le a.p₁_lt_p₀.le le_rfl
    (by rw [depthExponent]; linarith only [a.two_le_r, hq]) aStar

end CoreLean.WilsonLoop.AdmissibleConstants
