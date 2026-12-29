module

public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.RareSteps

/-!
# The start and the logarithmic bound for the depth

## Main statements

* `AdmissibleConstants.eventually_depth_le_log` bounds both the depth and the preceding
  radius exponent by a constant times `1 + log ℓ_j`.
* `AdmissibleConstants.eventually_R_le_mul_of_sub_le` bounds the change of radius
  on intervals of the length of the depth or of `e_{j-1} + 1`.
* `AdmissibleConstants.eventually_R_oldOrder_succ_le_mul` gives `R_{h+1} ≤ L R_n` for the old
  order `h = n - N(n) < n`.
* `AdmissibleConstants.eventually_exists_isDepthStart_le` gives a start of at most
  `e_{j-1} + 2` when `e_{j-1} + 1 ≤ j`.
* `AdmissibleConstants.eventually_isDepthStart_depthStart` gives the existence of `N₀`.
* `AdmissibleConstants.eventually_depthStart_le` bounds the least start at every order.

## Implementation notes

The power bound for the depth also bounds `L^{e_{j-1}+1}`. The separation estimate
of part (i) then leaves only two candidates for the least start. We use the total
`CubeSystem.depth` even at orders without a start. In particular at zero, `j - 1`
is zero and no `m` satisfies `2 ≤ m ≤ j + 1`.

## References

Core `def:admissible`, `lem:component-sizes`(i), (iv) and `cor:label-data-orders`(iii).
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- **A start among the two candidates** in the proof of Core `lem:component-sizes`(iv).
Write `e = e_{j-1}`. If the radius drops by at most a factor of `L` in the preceding
`e` steps, then either `e + 1` or `e + 2` is a start. -/
theorem CubeSystem.exists_isDepthStart_le (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k)
    (he : 1 ≤ C.eR (j - 1)) (hej : C.eR (j - 1) + 1 ≤ j)
    (hR : C.R (j - (C.eR (j - 1) + 1)) ≤ C.L * C.R (j - 1)) :
    ∃ m ≤ C.eR (j - 1) + 2, C.IsDepthStart j m := by
  set e := C.eR (j - 1)
  have hlo : e ≤ C.eR (j - e) :=
    (Nat.pow_le_pow_iff_right C.one_lt_L).1
      (C.R_anti (show j - e ≤ j - 1 by omega) (by omega))
  rcases hlo.eq_or_lt with h | h
  · refine ⟨e + 1, by omega, by omega, by omega, CubeSystem.pow_eq_R_iff.2 ?_⟩
    rwa [Nat.add_sub_cancel, Nat.add_sub_add_right]
  · have hhi : C.eR (j - (e + 1)) ≤ e + 1 :=
      (Nat.pow_le_pow_iff_right C.one_lt_L).1 (by rw [pow_succ']; exact hR)
    have hstep := C.eR_succ_le (j - (e + 1)) (by omega)
    rw [show j - (e + 1) + 1 = j - e by omega] at hstep
    refine ⟨e + 2, le_rfl, by omega, by omega, CubeSystem.pow_eq_R_iff.2 ?_⟩
    rw [show j + 1 - (e + 2) = j - (e + 1) by omega]
    omega

/-- The power bound of Core `lem:component-sizes`(iv) for `e_{j-1} + 1`, including
`j = 0` with truncated subtraction. -/
private theorem ParameterSystem.IsAdmissible.pow_eR_pred_succ_le
    {S : ParameterSystem} {a : AdmissibleConstants} {ĝ : ℕ → ℝ} (h : S.IsAdmissible a ĝ)
    {j : ℕ} (hj : j ≤ S.k) (hx : 1 ≤ Real.log (ĝ j ^ (-2 : ℤ))) :
    (S.L : ℝ) ^ (S.eR (j - 1) + 1) ≤
      2 ^ a.r * S.L ^ 3 * Real.log (ĝ j ^ (-2 : ℤ)) ^ (a.r + |a.depthExponent|) := by
  set x := Real.log (ĝ j ^ (-2 : ℤ))
  have hr : 0 ≤ a.r := two_pos.le.trans a.two_le_r
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.one_lt_L.le
  have he : S.eR (j - 1) ≤ S.eR j + 1 := by
    cases j with
    | zero => exact Nat.le_succ _
    | succ j => exact S.eR_le_succ j hj
  calc
    (S.L : ℝ) ^ (S.eR (j - 1) + 1) ≤ S.L ^ (S.eR j + 2) :=
      pow_le_pow_right₀ hL (Nat.succ_le_succ he)
    _ = (S.L : ℝ) ^ 2 * S.R j := by rw [CubeSystem.R, Nat.cast_pow, pow_add, mul_comm]
    _ ≤ (S.L : ℝ) ^ 2 * (S.L * x ^ a.r) :=
      mul_le_mul_of_nonneg_left (h.R_le_mul_log_rpow hj (Real.one_le_rpow hx hr)) (sq_nonneg _)
    _ = 1 * (S.L : ℝ) ^ 3 * x ^ a.r := by ring
    _ ≤ _ := by
      gcongr
      · exact Real.one_le_rpow one_le_two hr
      · exact le_add_of_nonneg_right (abs_nonneg _)

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- The constant `C_N` of Core `lem:component-sizes`(iv). It uses only `L`, `r`, and
`ν = p₀ + q₁ + 7r + 1`. In the Core, `N'` is the least integer and the bound
`N' ≤ 1 + ν log_L ℓ_j` holds for either sign of `ν`. We use `|ν|` because
`CubeSystem.depthPrime` is a natural number and hence bounded below by zero. -/
noncomputable def depthLogCoeff (L : ℕ) : ℝ :=
  max (Real.logb L (2 ^ a.r * L ^ 3)) ((a.r + |a.depthExponent|) / Real.log L)

/-- Positivity of the constant of Core `lem:component-sizes`(iv). -/
theorem depthLogCoeff_pos (hL : 1 < L) : 0 < a.depthLogCoeff L := by
  have hr : 0 < a.r := two_pos.trans_le a.two_le_r
  have hl := Real.log_pos (by exact_mod_cast hL : (1 : ℝ) < L)
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- **The depth and the preceding exponent grow at most logarithmically in `ℓ_j`**
(Core `lem:component-sizes`(iv)). This bounds even `e_{j-1} + 1` and the total depth
`max 1 N'` at orders without a start. At zero the exponent is `e₀`. -/
theorem eventually_depth_le_log (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ j ≤ S.k,
        (max (S.depth a ĝ j) (S.eR (j - 1) + 1) : ℕ) ≤
          a.depthLogCoeff L * (1 + Real.log (Real.log (ĝ j ^ (-2 : ℤ)))) := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  filter_upwards [a.eventually_pow_depth_le hL, a.eventually_forall_log_ref
    (eventually_ge_atTop 1)] with γ hN hγ S ĝ h hg hSL j hj
  subst hSL
  have hx := hγ h hg j hj
  set x := Real.log (ĝ j ^ (-2 : ℤ))
  have hp : (S.L : ℝ) ^ max (S.depth a ĝ j) (S.eR (j - 1) + 1) ≤
      2 ^ a.r * S.L ^ 3 * x ^ (a.r + |a.depthExponent|) := by
    rcases max_choice (S.depth a ĝ j) (S.eR (j - 1) + 1) with he | he <;> rw [he]
    · exact hN h hg rfl j hj
    · exact h.pow_eR_pred_succ_le hj hx
  refine (Real.natCast_le_logb_add_mul_logb hL' (by positivity) (one_pos.trans_le hx) hp).trans ?_
  rw [mul_add, mul_one, Real.logb, Real.logb, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact add_le_add (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg hx))

/-- **At most one drop on a short interval** (Core, proof of `lem:component-sizes`(iv)).
This applies to the interval for the start as well as the full depth of the operation. -/
theorem eventually_R_le_mul_of_sub_le (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ S.k →
        j - i ≤ max (S.depth a ĝ j) (S.eR (j - 1) + 1) → S.R i ≤ S.L * S.R j := by
  set c := 1 - (L : ℝ) ^ (-a.r⁻¹)
  have hc : 0 < c := a.one_sub_rpow_neg_inv_pos hL
  have hsmall : ∀ᶠ x : ℝ in atTop, a.depthLogCoeff L * (1 + Real.log x) ≤ c * x := by
    filter_upwards [Real.eventually_add_mul_logb_le_rpow (a.depthLogCoeff L / c)
      (Real.exp 1) (a.depthLogCoeff L / c) one_pos] with x hx
    rw [Real.logb, Real.log_exp, div_one, Real.rpow_one] at hx
    rwa [← div_le_iff₀' hc, ← div_mul_eq_mul_div, mul_one_add]
  filter_upwards [a.eventually_depth_le_log hL, a.eventually_forall_log_ref hsmall]
    with γ hN hγ S ĝ h hg hSL i j hij hj hd
  subst hSL
  rcases hij.eq_or_lt with rfl | hij
  · exact Nat.le_mul_of_pos_left _ S.L_pos
  by_contra! hR
  refine (h.exp_lt_sub_of_mul_R_lt hij hj hR).not_ge ?_
  calc
    ((j - i : ℕ) : ℝ) ≤ (max (S.depth a ĝ j) (S.eR (j - 1) + 1) : ℕ) := by exact_mod_cast hd
    _ ≤ c * Real.log (ĝ j ^ (-2 : ℤ)) := (hN h hg rfl j hj).trans (hγ h hg j hj)
    _ ≤ c * Real.log (ĝ i ^ (-2 : ℤ)) :=
      mul_le_mul_of_nonneg_left (h.log_ref_anti hij.le hj) hc.le
    _ ≤ _ := by simpa using Real.add_one_le_exp (c * Real.log (ĝ i ^ (-2 : ℤ)) - 1)

/-- **`R_{h+1} ≤ L R_n`** for the old order `h = n - N(n) < n` at small couplings (Core,
`cor:label-data-orders`(iii), "`R_j ≤ LR_n` by rounding the radii to powers of `L`";
`lem:component-sizes`(i)). -/
theorem eventually_R_oldOrder_succ_le_mul (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, n - S.depth a ĝ n < n →
        S.R (n - S.depth a ĝ n + 1) ≤ S.L * S.R n := by
  filter_upwards [a.eventually_R_le_mul_of_sub_le hL] with γ hγ S ĝ h hg hSL n hn hold
  exact hγ h hg hSL (Nat.succ_le_of_lt hold) hn (le_trans (by omega) (le_max_left _ _))

/-- A start at most `e_{j-1} + 2` when the interval of the proof of
Core `lem:component-sizes`(iv) fits in the available orders. -/
theorem eventually_exists_isDepthStart_le (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ j ≤ S.k, S.eR (j - 1) + 1 ≤ j →
        ∃ m ≤ S.eR (j - 1) + 2, S.IsDepthStart j m := by
  filter_upwards [a.eventually_R_le_mul_of_sub_le hL, a.eventually_forall_log_ref
    (eventually_gt_atTop 1)] with γ hR hγ S ĝ h hg hSL j hj hej
  have he : 1 ≤ S.eR (j - 1) := by
    have hj' : j - 1 ≤ S.k := by omega
    exact (Nat.pow_le_pow_iff_right S.one_lt_L).1
      (by simpa [CubeSystem.R] using h.L_le_R_of_one_lt_log hj' (hγ h hg _ hj'))
  have hle := hR h hg hSL (Nat.sub_le j (S.eR (j - 1) + 1)) hj
    (le_trans (by omega) (le_max_right _ _))
  have hr := S.toCubeSystem.R_anti (Nat.sub_le j 1) hj
  exact S.toCubeSystem.exists_isDepthStart_le hj he hej (hle.trans (Nat.mul_le_mul_left _ hr))

/-- **Existence of the least start** (Core `lem:component-sizes`(iv)).
For small last coupling, `N₀` exists if `e_{j-1} + 1 ≤ j`. -/
theorem eventually_isDepthStart_depthStart (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ j ≤ S.k, S.eR (j - 1) + 1 ≤ j →
        S.IsDepthStart j (S.depthStart j) := by
  filter_upwards [a.eventually_exists_isDepthStart_le hL] with γ hγ S ĝ h hg hSL j hj hej
  obtain ⟨m, _, hs⟩ := hγ h hg hSL j hj hej
  exact CubeSystem.isDepthStart_depthStart ⟨m, hs⟩

/-- **The least start is at most `e_{j-1} + 2`** (Core `lem:component-sizes`(iv)).
This holds even at orders without a start, where `CubeSystem.depthStart` is zero. -/
theorem eventually_depthStart_le (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ j ≤ S.k, S.depthStart j ≤ S.eR (j - 1) + 2 := by
  filter_upwards [a.eventually_exists_isDepthStart_le hL] with γ hγ S ĝ h hg hSL j hj
  by_cases hej : S.eR (j - 1) + 1 ≤ j
  · obtain ⟨_, hm, hs⟩ := hγ h hg hSL j hj hej
    exact (CubeSystem.depthStart_le hs).trans hm
  rcases Nat.eq_zero_or_pos (S.depthStart j) with hz | hpos
  · exact hz.le.trans (Nat.zero_le _)
  · have hex : ∃ m, S.IsDepthStart j m := Nat.nonempty_of_pos_sInf hpos
    exact (CubeSystem.isDepthStart_depthStart hex).2.1.trans (by omega)

end AdmissibleConstants

end CoreLean.WilsonLoop
