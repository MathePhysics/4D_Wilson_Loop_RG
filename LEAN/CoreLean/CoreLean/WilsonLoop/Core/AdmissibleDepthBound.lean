module

public import CoreLean.WilsonLoop.Core.AdmissibleDepth
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The depth of the operation is small against the logarithm of the coupling

The remark after Core `def:admissible` (`Continuum Limit Drafts/BALABAN_CORE.tex`) defines the depth
`N(n) = max (N₀(n) + 1, N'(n))` of the operation of the order `n`.  With `x = log ĝ_n⁻²`, the start
has `L^{N₀-1} = R_{n-N₀+1}`, which is at most `L (x + log (2 N₀))^r`, and `N'` is the least number
with `L^{N'} ≥ x^ν`.  So `N(n) ≤ C (1 + log x)` at small couplings (the proof of
`lem:last-tests-conditions`; `lem:component-sizes`(iv)).

## Main statements

* `ParameterSystem.IsAdmissible.log_ref_le_add`: `log ĝ_l⁻² ≤ log ĝ_n⁻² + log (2 (n - l))`.
* `AdmissibleConstants.eventually_pow_depth_le`: `L^{N(n)} ≤ 2^r L³ x^{r + |ν|}` at small couplings.
* `AdmissibleConstants.exists_eventually_pow_depth_succ_le` bounds `K^{N(n)+1}` by a power of
  `x` for each fixed `K ≥ 1`.
* `AdmissibleConstants.eventually_mul_depth_le_rpow`: `c N(n) ≤ x^q` at small couplings, for every
  `c` and every `q > 0`.
* `AdmissibleConstants.eventually_R_oldOrder_succ_le_mul` gives `R_{h+1} ≤ L R_n` for the old
  order `h = n - N(n) < n` at small couplings.

## Implementation notes

For a tube of [WL] the bound is `ParameterConstants.TubeSetting.pow_depth_cubeSystem_le`, from the
depth of the stopping data.  Here it is proved for every admissible system.

## References

* Core `def:admissible` (the remark after it), `lem:last-tests-conditions`,
  `lem:component-sizes`(i), (iv), `cor:label-data-orders`(iii), `prop:wilson-local-complex`.
  [WL] `lem:depth`(ii).
-/

@[expose] public section

open Filter

open scoped Topology

namespace CoreLean

namespace WilsonLoop

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {P : ParameterSystem} {ĝ : ℕ → ℝ} (h : P.IsAdmissible a ĝ)
  {l n : ℕ}
include h

/-- **`log ĝ_l⁻² ≤ log ĝ_n⁻² + log (2 (n - l))`** for `l < n ≤ k` (Core, the proof of
`lem:last-tests-conditions`), as `ĝ_n ≤ (1 + β₀) (n - l)^{1/2} ĝ_l` and `(1 + β₀)² ≤ 2`. -/
theorem log_ref_le_add (hln : l < n) (hn : n ≤ P.k) :
    Real.log (ĝ l ^ (-2 : ℤ)) ≤ Real.log (ĝ n ^ (-2 : ℤ)) + Real.log (2 * (n - l : ℕ)) := by
  have hgl := h.ref_pos (hln.le.trans hn)
  have hgn := h.ref_pos hn
  have hs : (0 : ℝ) < (n - l : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hln
  have hsq : ĝ n ^ 2 ≤ 2 * (n - l : ℕ) * ĝ l ^ 2 :=
    calc ĝ n ^ 2 ≤ ((1 + a.β₀) * √((n : ℝ) - l) * ĝ l) ^ 2 := by
          gcongr
          exact h.isCouplingSequence_ref.le_mul_sqrt_mul l n hln hn
      _ = (1 + a.β₀) ^ 2 * (n - l : ℕ) * ĝ l ^ 2 := by
          rw [← Nat.cast_sub hln.le, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ 2 * (n - l : ℕ) * ĝ l ^ 2 := by
          gcongr
          nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2, a.β₀_le, a.β₀_pos]
  rw [← Real.log_mul (zpow_pos hgn _).ne' (by positivity)]
  refine Real.log_le_log (zpow_pos hgl _) ?_
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, inv_mul_eq_div,
    inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
  exact hsq

end ParameterSystem.IsAdmissible

/-- **A power of `L` is at most a power of a logarithm for few exponents only**: for all large `x`
and every `t` with `L^t ≤ L (x + 2 t)^r`, `2 t ≤ x²`. -/
theorem eventually_forall_two_mul_le_sq {L : ℕ} (hL : 1 < L) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ x : ℝ in atTop, ∀ t : ℕ, (L : ℝ) ^ t ≤ L * (x + 2 * t) ^ r → 2 * (t : ℝ) ≤ x ^ 2 := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hlim : ∀ᶠ y : ℝ in atTop, L * 4 ^ r * y ^ r < (L : ℝ) ^ y := by
    have h := (isLittleO_rpow_exp_pos_mul_atTop r (Real.log_pos hL')).bound
      (c := (2 * (L * 4 ^ r))⁻¹) (by positivity)
    filter_upwards [h, eventually_ge_atTop 0] with y hy hy0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← Real.rpow_def_of_pos (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hy
    have : 0 < (L : ℝ) ^ y := by positivity
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlim
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * T)] with x hx hxT t ht
  by_contra hlt
  have hlt := not_le.1 hlt
  have hxx : x ≤ x ^ 2 := by nlinarith
  have h := hT t (by linarith)
  rw [Real.rpow_natCast] at h
  refine absurd (ht.trans ?_) (not_le.2 h)
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  gcongr
  linarith

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- A property of all large numbers holds at the logarithms `log ĝ_n⁻²` of every order of every
admissible system with a small last coupling (`eventually_forall_ref`). -/
theorem eventually_forall_log_ref {Q : ℝ → Prop} (hQ : ∀ᶠ x in atTop, Q x) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, Q (Real.log (ĝ n ^ (-2 : ℤ))) :=
  a.eventually_forall_ref (Q := fun g ↦ Q (Real.log (g ^ (-2 : ℤ))))
    ((Real.tendsto_log_zpow_nhdsGT_zero_atTop (by norm_num)).eventually hQ)

/-- **`L^{N(n)} ≤ 2^r L³ x^{r + |ν|}`, `x = log ĝ_n⁻²`**, for the depth `N(n)` of the operation at
every order of every admissible system with the blocking factor `L` and a small last coupling (Core,
the proof of `lem:last-tests-conditions`; [WL] `lem:depth`(ii)). -/
theorem eventually_pow_depth_le (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, (L : ℝ) ^ S.depth a ĝ n ≤
        2 ^ a.r * L ^ 3 * Real.log (ĝ n ^ (-2 : ℤ)) ^ (a.r + |a.depthExponent|) := by
  have hr : 0 ≤ a.r := two_pos.le.trans a.two_le_r
  filter_upwards [a.eventually_forall_log_ref
    ((eventually_ge_atTop 1).and (eventually_forall_two_mul_le_sq hL hr))]
    with γ hγ S ĝ h hg hSL n hn
  subst hSL
  obtain ⟨hx, hsq⟩ := hγ h hg n hn
  set x := Real.log (ĝ n ^ (-2 : ℤ)) with hxdef
  have hx0 : 0 < x := one_pos.trans_le hx
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast hL.le
  have h2r : (1 : ℝ) ≤ 2 ^ a.r := Real.one_le_rpow one_le_two hr
  have hxr : 1 ≤ x ^ a.r := Real.one_le_rpow hx hr
  have hxν : 1 ≤ x ^ |a.depthExponent| := Real.one_le_rpow hx (abs_nonneg _)
  rw [Real.rpow_add hx0]
  rw [CubeSystem.depth_eq_max]
  rcases max_cases (S.depthStart n + 1) (S.depthPrime a ĝ n) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he]
  · by_cases hex : ∃ N₀, S.IsDepthStart n N₀
    · obtain ⟨h2, hle, hR⟩ := CubeSystem.isDepthStart_depthStart hex
      set N₀ := S.depthStart n
      have hlt : n + 1 - N₀ < n := by omega
      have hy := hx.trans (h.log_ref_anti hlt.le hn)
      have hRle := h.R_le_mul_log_rpow (hlt.le.trans hn) (Real.one_le_rpow hy hr)
      rw [← hR, Nat.cast_pow] at hRle
      have hcast : n - (n + 1 - N₀) = N₀ - 1 := by omega
      have ht : 2 * ((N₀ - 1 : ℕ) : ℝ) ≤ x ^ 2 := by
        refine hsq _ (hRle.trans ?_)
        gcongr
        refine (h.log_ref_le_add hlt hn).trans ?_
        rw [hcast]
        gcongr
        exact Real.log_le_self (by positivity)
      have hyx := h.isCouplingSequence_ref.log_le_two_mul_log a.β₀_pos.le a.β₀_le hlt.le hn
        (h.ref_pos (hlt.le.trans hn)) (h.ref_pos hn) hx0.le (by rwa [hcast])
      calc (S.L : ℝ) ^ (N₀ + 1) = S.L ^ 2 * S.L ^ (N₀ - 1) := by
            rw [← pow_add]
            congr 1
            omega
        _ ≤ S.L ^ 2 * (S.L * (2 * x) ^ a.r) := by
            gcongr
            exact hRle.trans (by gcongr)
        _ = 2 ^ a.r * S.L ^ 3 * (x ^ a.r * 1) := by
            rw [Real.mul_rpow zero_le_two hx0.le]
            ring
        _ ≤ _ := by gcongr
    · have h0 : S.depthStart n = 0 := Nat.sInf_eq_zero.2
        (Or.inr (Set.eq_empty_iff_forall_notMem.2 fun m hm ↦ hex ⟨m, hm⟩))
      rw [h0, zero_add, pow_one]
      calc (S.L : ℝ) ≤ S.L ^ 3 := le_self_pow₀ hL1 (by norm_num)
        _ = 1 * S.L ^ 3 * (1 * 1) := by ring
        _ ≤ _ := by gcongr
  · have hle : (S.L : ℝ) ^ S.depthPrime a ĝ n ≤ S.L * x ^ |a.depthExponent| := by
      obtain ⟨m, hm, hm'⟩ := exists_le_pow_le_mul hxν (by exact_mod_cast hL : (1 : ℝ) < S.L)
      refine (pow_le_pow_right₀ hL1 (CubeSystem.depthPrime_le (N := m)
        ((CubeSystem.zpow_neg_le_rpow_neg_iff hx0).2 (le_trans ?_ hm)))).trans hm'
      exact Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
    refine hle.trans ?_
    calc S.L * x ^ |a.depthExponent| ≤ S.L ^ 3 * x ^ |a.depthExponent| := by
          gcongr
          exact le_self_pow₀ hL1 (by norm_num)
      _ = 1 * S.L ^ 3 * (1 * x ^ |a.depthExponent|) := by ring
      _ ≤ _ := by gcongr

/-- The factor from the complex moves grows at most as a power of the logarithm
(Core, `prop:wilson-local-complex`). Choose the exponent large enough to bound the powers
in the depth and the volume as well. -/
theorem exists_eventually_pow_depth_succ_le (hL : 1 < L) {K : ℝ} (hK : 1 ≤ K) :
    ∃ s ≥ a.depthExponent, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄,
      S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
        K ^ (S.depth a ĝ n + 1) ≤ (Real.log (ĝ n ^ (-2 : ℤ)) ^ s) ^ 2 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K (Nat.one_lt_cast.mpr hL : (1 : ℝ) < L)
  have hr := a.two_le_r
  set s := (a.r + |a.depthExponent| + 1) * (m + 1 : ℕ) with hs
  have hs' : a.r + |a.depthExponent| + 1 ≤ s := by
    rw [hs]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_pos m)
  refine ⟨s, by linarith [le_abs_self a.depthExponent], ?_⟩
  filter_upwards [a.eventually_pow_depth_le hL, a.eventually_forall_log_ref
    ((eventually_ge_atTop K).and (eventually_ge_atTop (2 ^ a.r * (L : ℝ) ^ 3)))]
    with γ hpow hlog S ĝ hS hg hSL n hn
  obtain ⟨hKx, hLx⟩ := hlog hS hg n hn
  set x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx := hK.trans hKx
  have hx₀ := one_pos.trans_le hx
  have hbase : (L : ℝ) ^ S.depth a ĝ n ≤ x ^ (a.r + |a.depthExponent| + 1) := by
    rw [Real.rpow_add_one hx₀.ne', mul_comm]
    exact (hpow hS hg hSL n hn).trans (mul_le_mul_of_nonneg_right hLx (by positivity))
  rw [pow_succ, sq]
  have hxy := Real.self_le_rpow_of_one_le hx (show 1 ≤ s by linarith [abs_nonneg a.depthExponent])
  refine mul_le_mul ?_ (hKx.trans hxy) (by positivity) (by positivity)
  calc K ^ S.depth a ĝ n ≤ ((L : ℝ) ^ m) ^ S.depth a ĝ n := by gcongr
    _ = ((L : ℝ) ^ S.depth a ĝ n) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (x ^ (a.r + |a.depthExponent| + 1)) ^ (m + 1) := by
      exact (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hL.le)) (Nat.le_succ m)).trans
        (pow_le_pow_left₀ (by positivity) hbase _)
    _ = _ := by rw [hs, Real.rpow_mul_natCast hx₀.le]

/-- **`c N(n) ≤ (log ĝ_n⁻²)^q` at small couplings**, for every real `c` and every `q > 0`: the depth
of the operation is at most a logarithm of `log ĝ_n⁻²` (Core, the proof of
`lem:last-tests-conditions`). -/
theorem eventually_mul_depth_le_rpow (hL : 1 < L) (c : ℝ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k,
        c * (S.depth a ĝ n : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ q := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  filter_upwards [a.eventually_pow_depth_le hL, a.eventually_forall_log_ref
    ((eventually_gt_atTop 0).and (Real.eventually_add_mul_logb_le_rpow
      (|c| * Real.logb L (2 ^ a.r * L ^ 3)) L (|c| * (a.r + |a.depthExponent|)) hq))]
    with γ hγ hγ' S ĝ h hg hSL n hn
  obtain ⟨hx, hle⟩ := hγ' h hg n hn
  refine le_trans ?_ hle
  rw [mul_assoc |c|, ← mul_add]
  exact mul_le_mul (le_abs_self c)
    (Real.natCast_le_logb_add_mul_logb hL' (by positivity) hx (hγ h hg hSL n hn))
    (Nat.cast_nonneg _) (abs_nonneg c)

/-- **`R_{h+1} ≤ L R_n`** for the old order `h = n - N(n) < n` at small couplings (Core,
`cor:label-data-orders`(iii), "`R_j ≤ LR_n` by rounding the radii to powers of `L`";
`lem:component-sizes`(i)). -/
theorem eventually_R_oldOrder_succ_le_mul (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, n - S.depth a ĝ n < n →
        S.R (n - S.depth a ĝ n + 1) ≤ S.L * S.R n := by
  have hr : 0 < a.r := two_pos.trans_le a.two_le_r
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨η, hη⟩ : ∃ η, η = (L : ℝ) ^ a.r⁻¹ - 1 := ⟨_, rfl⟩
  have hη₀ : 0 < η := hη ▸ sub_pos.2 (Real.one_lt_rpow hL' (inv_pos.2 hr))
  have hηr : (1 + η) ^ a.r = L := by
    rw [hη, add_sub_cancel, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  filter_upwards [a.eventually_mul_depth_le_rpow hL (2 / η) one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hN hx S ĝ h hg hSL n hn hold
  have hN := hN h hg hSL n hn
  have hx := hx h hg n hn
  rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hη₀] at hN
  obtain ⟨l, hl⟩ : ∃ l, l = n - S.depth a ĝ n + 1 := ⟨_, rfl⟩
  have hln : l ≤ n := by omega
  rw [← hl]
  have hlog : Real.log (ĝ l ^ (-2 : ℤ)) ≤ (1 + η) * Real.log (ĝ n ^ (-2 : ℤ)) := by
    obtain rfl | hlt := hln.eq_or_lt
    · nlinarith
    · have h₁ := h.log_ref_le_add hlt hn
      have h₂ : (0 : ℝ) < (n - l : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      have h₃ := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (n - l : ℕ))
      have h₄ : ((n - l : ℕ) : ℝ) ≤ S.depth a ĝ n := by
        exact_mod_cast (by omega : n - l ≤ S.depth a ĝ n)
      linarith
  have hR : (S.R n : ℝ) = (S.L : ℝ) ^ S.eR n := by simp [CubeSystem.R]
  have key : (S.R l : ℝ) ≤ (S.L : ℝ) ^ (S.eR n + 1) := by
    refine h.R_le_pow (hln.trans hn) ?_
    calc Real.log (ĝ l ^ (-2 : ℤ)) ^ a.r ≤ ((1 + η) * Real.log (ĝ n ^ (-2 : ℤ))) ^ a.r := by
          have := hx.trans (h.log_ref_anti hln hn)
          gcongr
      _ = S.L * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by
          rw [Real.mul_rpow (by linarith) (by linarith), hηr, hSL]
      _ ≤ S.L * S.R n := by gcongr; exact h.log_rpow_le_R hn
      _ = _ := by rw [hR, pow_succ']
  rw [pow_succ', ← hR] at key
  exact_mod_cast key

end AdmissibleConstants

end WilsonLoop

end CoreLean
