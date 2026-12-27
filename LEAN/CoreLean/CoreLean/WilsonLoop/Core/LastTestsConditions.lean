module

public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Log.ZPowAsymptotics
public import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds

/-!
# Small couplings and the background of the box — Core §14

## Main definitions

* `ParameterSystem.IsBoxSmall` collects `7 ≤ R_n` and the two bounds of `eq:box-smallness`
  at one order. The Core's `L ≤ R_n` follows since `R_n` is a power of `L`.
* `AdmissibleConstants.boxCouplingBound` is a positive cutoff on the reference couplings
  that ensures these conditions at all orders for a given `c₁₀ > 0`.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.eventually_forall_ref` transfers a condition at small
  coupling to the reference couplings at every order of every admissible system.
* `CoreLean.WilsonLoop.AdmissibleConstants.exists_mul_ε_le` makes a given multiple of `ε_n` small at
  every order.
* `CoreLean.WilsonLoop.AdmissibleConstants.exists_box_chart_radius` puts the cut-offs of
  `prop:box-denominator` inside any prescribed positive radius at every order.
* `CoreLean.WilsonLoop.AdmissibleConstants.exists_box_background_conditions` proves the box part of
  `lem:last-tests-conditions`. A single positive bound on the last reference coupling gives
  `7 ≤ R_n`, `eq:box-smallness` and the exponential condition of `prop:box-background`(ii)
  simultaneously for every order of every admissible system with the given `L` and `M`.
* `CoreLean.WilsonLoop.ParameterSystem.IsAdmissible.box_smallness` gives the three bounds for
  part (i) alone at the positive cutoff `AdmissibleConstants.boxCouplingBound`.

## Implementation notes

Write `x = log g⁻²`. At small coupling `x^r ≥ 7`, so the lower bound in
`def:admissible`(iii) gives the three layers needed in `prop:box-background`(i), even
without the Core's standing assumption `L ≥ 49` from `sec:cluster-expansion` onwards.
The least power of `L` above `x^r` is at most `L x^r` for `x^r ≥ 1`.
Thus multiplying a threshold by the cube size costs at most an increase of `r` in the
logarithmic exponent and a factor `L`. In the other direction, `δ x^r ≥ x` eventually,
so the exponential in part (ii) is at most `g²`. Both estimates reduce to
`tendsto_couplingThreshold`, the latter with exponent `-p₀`. In particular these conditions
hold for every real `p₀`, without the restriction `0 ≤ p₀` used for the other tests.

## References

Core, `def:admissible`(iii)–(iv), `prop:box-background`, `eq:box-smallness`,
`lem:last-tests-conditions`, `prop:box-denominator`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Estimates at a single coupling -/

/-- The product in Core `eq:box-smallness` is small at any radius `R ≤ L (log g⁻²)^r`.
Here the coefficient and the threshold are arbitrary, as in the proof of
`lem:last-tests-conditions`. -/
theorem eventually_mul_R_mul_couplingThreshold_le (L r p : ℝ) {a c b : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ R : ℝ, R ≤ L * Real.log (g ^ (-2 : ℤ)) ^ r →
      a * R * couplingThreshold c p g ≤ b := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_couplingThreshold (a * L * c) (r + p)).eventually (ge_mem_nhds hb)]
    with g hg h R hR
  have hx := Real.log_zpow_neg_two_pos hg.1 hg.2
  calc a * R * couplingThreshold c p g
      ≤ a * (L * Real.log (g ^ (-2 : ℤ)) ^ r) * couplingThreshold c p g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR ha)
          (couplingThreshold_nonneg hc hg.1.le hx.le)
    _ = couplingThreshold (a * L * c) (r + p) g := by
        rw [couplingThreshold, couplingThreshold, Real.rpow_add hx]
        ring
    _ ≤ b := h

/-- **The exponential condition of Core `prop:box-background`(ii) at small coupling.**
For `r > 1` and `δ > 0`, every radius above `(log g⁻²)^r` gives exponential decay faster
than any threshold of `def:admissible`(iv), as used in `lem:last-tests-conditions`. -/
theorem eventually_mul_exp_le_couplingThreshold (C p : ℝ) {A δ r : ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (hr : 1 < r) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ R : ℝ, Real.log (g ^ (-2 : ℤ)) ^ r ≤ R →
      C * Real.exp (-(δ * R)) ≤ couplingThreshold A p g := by
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hr)).eventually_ge_atTop δ⁻¹
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2) (by norm_num)).eventually hpow,
    (tendsto_couplingThreshold |C| (-p)).eventually (ge_mem_nhds hA)]
    with g hg h hgA R hR
  set x := Real.log (g ^ (-2 : ℤ))
  have hx : 0 < x := Real.log_zpow_neg_two_pos hg.1 hg.2
  have hδR : x ≤ δ * R := by
    have hle : δ⁻¹ ≤ x ^ (r - 1) := h
    rw [Real.rpow_sub_one hx.ne', le_div_iff₀ hx, inv_mul_le_iff₀ hδ] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hR hδ.le)
  have hexp : Real.exp (-(δ * R)) ≤ g ^ 2 := by
    refine (Real.exp_le_exp.mpr (neg_le_neg hδR)).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (zpow_pos hg.1 _), zpow_neg, zpow_ofNat, inv_inv]
  have hle : |C| * g ≤ A * x ^ p := by
    rw [couplingThreshold, Real.rpow_neg hx.le, ← div_eq_mul_inv] at hgA
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx p)).mp hgA
  calc C * Real.exp (-(δ * R)) ≤ |C| * g ^ 2 :=
        mul_le_mul (le_abs_self C) hexp (Real.exp_pos _).le (abs_nonneg C)
    _ = |C| * g * g := by ring
    _ ≤ A * x ^ p * g := mul_le_mul_of_nonneg_right hle hg.1.le
    _ = couplingThreshold A p g := mul_right_comm _ _ _

/-! ### Cube sizes in an admissible system -/

/-- A cube size `R_n` greater than one is at least `L`, since it is a power of `L`
(Core, `def:admissible`(iii), `lem:last-tests-conditions`). -/
theorem CubeSystem.L_le_R_of_one_lt {C : CubeSystem} {n : ℕ} (hR : 1 < C.R n) :
    C.L ≤ C.R n := by
  apply Nat.le_self_pow
  intro he
  rw [CubeSystem.R, he, pow_zero] at hR
  exact lt_irrefl _ hR

/-- **`R_j ≥ L`** for an admissible system of parameters with `log γ^{-2} > 1` (Core, the proof of
`lem:relic-reach`(ii)). -/
theorem StepNumbers.IsAdmissible.L_le_R {s : StepNumbers} {D : ThresholdData} {C : CubeSystem}
    (h : s.IsAdmissible D C) (hγ : 1 < logInv D.γ) {j : ℕ} (hj : j ≤ C.k) : C.L ≤ C.R j := by
  have h₁ : 1 < logInv (s.ĝ j) ^ D.r :=
    Real.one_lt_rpow (hγ.trans_le (h.logInv_ge hj)) (two_pos.trans_le D.two_le_r)
  exact CubeSystem.L_le_R_of_one_lt (by exact_mod_cast h₁.trans_le (h.R_least j hj).1)

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ}
  (h : S.IsAdmissible a ĝ) {n : ℕ}
include h

/-- The least power in Core `def:admissible`(iii) is at least `L` once `log ĝ_n⁻² > 1`
(`lem:last-tests-conditions`). -/
theorem L_le_R_of_one_lt_log (hn : n ≤ S.k) (hx : 1 < Real.log (ĝ n ^ (-2 : ℤ))) :
    S.L ≤ S.R n := by
  have hR := (Real.one_lt_rpow hx (two_pos.trans_le a.two_le_r)).trans_le
    (h.log_rpow_le_R hn)
  apply CubeSystem.L_le_R_of_one_lt
  exact_mod_cast hR

/-- Rounding up to a power of `L` costs at most a factor `L` above one
(Core, `def:admissible`(iii), `lem:last-tests-conditions`). -/
theorem R_le_mul_log_rpow (hn : n ≤ S.k) (hx : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r) :
    (S.R n : ℝ) ≤ S.L * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by
  have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hx hL
  refine (h.R_le_pow hn hm'.le).trans ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)

end ParameterSystem.IsAdmissible

/-! ### Uniform bounds at every order -/

/-- **The size conditions of Core `prop:box-background`** at order `n`, including
`eq:box-smallness`. These conditions make sense for any system of parameters. -/
structure ParameterSystem.IsBoxSmall (S : ParameterSystem) (c₁₀ : ℝ) (n : ℕ) : Prop where
  /-- Three layers have width at least `20 M₂ a_n` in `prop:box-background`(i). -/
  seven_le_R : 7 ≤ S.R n
  /-- The first bound of `eq:box-smallness`. -/
  pow_sixteen_mul_ε_le : (S.M : ℝ) ^ 16 * S.ε n ≤ c₁₀
  /-- The second bound of `eq:box-smallness`. -/
  pow_five_mul_R_mul_ε_le : (S.M : ℝ) ^ 5 * S.R n * S.ε n ≤ c₁₀

/-- The scale bound of Core `prop:box-background` follows from the numerical bound on `R_n`.
This recovers the conclusion `L ≤ R_n` of `lem:last-tests-conditions`. -/
theorem ParameterSystem.IsBoxSmall.L_le_R {S : ParameterSystem} {c₁₀ : ℝ} {n : ℕ}
    (h : S.IsBoxSmall c₁₀ n) : S.L ≤ S.R n :=
  CubeSystem.L_le_R_of_one_lt (lt_of_lt_of_le (by norm_num) h.seven_le_R)

namespace AdmissibleConstants

variable (a : AdmissibleConstants) (L M : ℕ) {c₁₀ : ℝ}

/-- A condition at small positive reference coupling holds simultaneously at all
orders of every admissible system with small last coupling (Core `def:admissible`). -/
theorem eventually_forall_ref {Q : ℝ → Prop} (hQ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Q g) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, Q (ĝ n) := by
  filter_upwards [eventually_nhdsGT_forall_le.mpr hQ] with γ hγ S ĝ h hg n hn
  exact hγ _ (h.ref_pos hn) ((h.ref_mono hn le_rfl).trans hg)

/-- **Every multiple of `ε_n` is small for small couplings** (Core, `def:admissible`,
`lem:last-tests-conditions`): `A ε_n ≤ b`, for numbers `A` and `b > 0`, at every order of every
admissible system with a last coupling of at most `γ₀`, which depends on the constants `a`, on `A`
and on `b` only. -/
theorem exists_mul_ε_le (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ₀ →
      ∀ n ≤ S.k, A * S.ε n ≤ b := by
  have h := (tendsto_couplingThreshold a.A₀ a.p₀).const_mul A
  rw [mul_zero] at h
  obtain ⟨γ₀, hγ₀, H⟩ := (eventually_mem_nhdsWithin.and
    (a.eventually_forall_ref (h.eventually (ge_mem_nhds hb)))).exists
  exact ⟨γ₀, hγ₀, fun S ĝ hS hγ n hn ↦ hS.ε_eq n hn ▸ H hS hγ n hn⟩

/-- **The smallness conditions of Core `prop:box-background`(i)** from
`lem:last-tests-conditions`. The bound on the couplings is independent of the system and
the order, including orders with no small and old component. -/
theorem exists_box_smallness (hc : 0 < c₁₀) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, S.IsBoxSmall c₁₀ n := by
  have hpow := (tendsto_rpow_atTop (two_pos.trans_le a.two_le_r)).eventually_ge_atTop 7
  have hlog := (Real.tendsto_log_zpow_nhdsGT_zero_atTop (n := -2)
    (by norm_num)).eventually hpow
  have h16 := (tendsto_couplingThreshold a.A₀ a.p₀).const_mul ((M : ℝ) ^ 16)
  rw [mul_zero] at h16
  have h5 := eventually_mul_R_mul_couplingThreshold_le L a.r a.p₀
    (a := (M : ℝ) ^ 5) (by positivity) a.A₀_pos.le hc
  obtain ⟨γ₀, hγ₀, hsmall⟩ := (eventually_mem_nhdsWithin.and
    (a.eventually_forall_ref (hlog.and ((h16.eventually (ge_mem_nhds hc)).and h5)))).exists
  refine ⟨γ₀, hγ₀, ?_⟩
  intro S ĝ h hL hM hγ n hn
  obtain ⟨hx, hε, hRε⟩ := hsmall h hγ n hn
  have hR : 7 ≤ S.R n := by exact_mod_cast hx.trans (h.log_rpow_le_R hn)
  refine ⟨hR, ?_, ?_⟩ <;> rw [h.ε_eq n hn, hM]
  · exact hε
  apply hRε
  rw [← hL]
  exact h.R_le_mul_log_rpow hn (le_trans (by norm_num) hx)

/-- A choice of the uniform coupling bound in `lem:last-tests-conditions` for the hypotheses
of Core `prop:box-background`(i), made once `L`, `M`, `a` and `c₁₀ > 0` are fixed.
For `c₁₀ ≤ 0` the value is `1` by convention and carries no smallness guarantee. -/
def boxCouplingBound (c₁₀ : ℝ) : ℝ :=
  if hc : 0 < c₁₀ then (a.exists_box_smallness L M hc).choose else 1

/-- The coupling bound for Core `eq:box-smallness` is positive. -/
theorem boxCouplingBound_pos (c₁₀ : ℝ) : 0 < a.boxCouplingBound L M c₁₀ := by
  unfold boxCouplingBound
  split
  · exact (a.exists_box_smallness L M ‹0 < c₁₀›).choose_spec.1
  · exact zero_lt_one

variable {a} in
/-- **Core `eq:box-smallness` and `R_n ≥ 7`** at every order below the coupling bound of
`lem:last-tests-conditions`. -/
theorem _root_.CoreLean.WilsonLoop.ParameterSystem.IsAdmissible.box_smallness
    {S : ParameterSystem} {ĝ : ℕ → ℝ} (h : S.IsAdmissible a ĝ) (hc : 0 < c₁₀)
    (hγ : ĝ S.k ≤ a.boxCouplingBound S.L S.M c₁₀) {n : ℕ} (hn : n ≤ S.k) :
    S.IsBoxSmall c₁₀ n := by
  rw [boxCouplingBound, dite_eq_left hc] at hγ
  exact (a.exists_box_smallness S.L S.M hc).choose_spec.2 h rfl rfl hγ n hn

/-- A single coupling bound puts the entire cut-off inside any prescribed radius
at every order (Core, `prop:box-denominator`, “The variable”, `lem:last-tests-conditions`).
The bound is uniform in all admissible systems with `κ_s ≤ 1/4`. -/
theorem exists_box_chart_radius {M₀ ρ : ℝ}
    (hM₀ : 0 < M₀) (hρ : 0 < ρ) :
    ∃ γ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      S.κs ≤ 1 / 4 → ĝ S.k ≤ γ → ∀ n ≤ S.k, (1 + S.κs) * (M₀ * S.ε n) ≤ ρ := by
  obtain ⟨γ, hγ, hsmall⟩ := a.exists_mul_ε_le ((1 + 1 / 4) * M₀) hρ
  refine ⟨γ, hγ, fun S ĝ h hκ hg n hn ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right (add_le_add_right hκ 1)
    (mul_pos hM₀ (S.ε_pos n hn)).le).trans ?_
  rw [← mul_assoc]
  exact hsmall h hg n hn

/-- **The box conditions of Core `lem:last-tests-conditions`**, including the additional
condition of `prop:box-background`(ii). The Core uses `C = C_p C_c C_s a_⋆` and `δ = δ₂ M₂`.
The conclusion holds for any real `p₀` and every order, independently of the existence of
a small and old component. -/
theorem exists_box_background_conditions (hc : 0 < c₁₀) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k,
        S.IsBoxSmall c₁₀ n ∧ C * Real.exp (-(δ * S.R n)) ≤ S.ε n := by
  have he := eventually_mul_exp_le_couplingThreshold C a.p₀ a.A₀_pos hδ
    (one_lt_two.trans_le a.two_le_r)
  obtain ⟨γ, hγ, hexp⟩ := (eventually_mem_nhdsWithin.and (a.eventually_forall_ref he)).exists
  refine ⟨min (a.boxCouplingBound L M c₁₀) γ, lt_min (a.boxCouplingBound_pos L M c₁₀) hγ, ?_⟩
  intro S ĝ h hL hM hsmall n hn
  obtain ⟨hb, hg⟩ := le_min_iff.mp hsmall
  rw [← hL, ← hM] at hb
  refine ⟨h.box_smallness hc hb hn, ?_⟩
  rw [h.ε_eq n hn]
  exact hexp h hg n hn _ (h.log_rpow_le_R hn)

end AdmissibleConstants

end CoreLean.WilsonLoop
