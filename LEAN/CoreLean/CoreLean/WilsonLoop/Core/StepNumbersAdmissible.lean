module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.RareStepsDepth
public import CoreLean.WilsonLoop.Core.StepNumbersBound

/-!
# The numbers of a step along an admissible system — `lem:component-cost`

The proof of `lem:component-cost` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
constants of the steps and of the stages of a treated component by powers of `ℓ_n = log ĝ_n⁻²`, the
number of the last order.  This file has the bounds of the single constants, uniformly in the
admissible systems with a small last coupling, and the comparison of the numbers of the orders
`h ≤ j ≤ n` of the depth with those of the order `n`.

## Main statements

* `gaugeNormalisation_mono`: `z(g, ε)` does not decrease in `g > 0`.
* `exists_abs_log_gaugeNormalisation_le_min`: `|log z(g, ε)| ≤ dim 𝔤 log (min {g, ε})⁻¹ + C_z`.
* `exists_eventually_abs_log_gaugeNormalisation_le`: `|log z(g_j, ε_j)| ≤ C ℓ_j`.
* `exists_eventually_abs_stepConstantAt_sub_le`: `eq:step-numbers-bound` with `C ℓ_j`.
* `AdmissibleConstants.eventually_log_ref_le_two_mul`: `ℓ_j ≤ 2 ℓ_n` in the depth of `n`.
* `AdmissibleConstants.eventually_R_le_sq_mul_log_rpow`: `R_i ≤ L² ℓ_n^r` for `n - N < i ≤ n`.

## Implementation notes

* **The coupling and the threshold.**  `lem:gauge-fixing-weight`(i) bounds `z(g, ε)` for `g ≤ ε`.
  For an admissible system `g_j ≤ ε_j` holds at small couplings if `p₀ > 0`, but not for all the
  constants of `def:admissible`.  As `z` does not decrease in `g`, the logarithm has the bound with
  `min {g, ε}` in the place of `g`, and `min {g_j, ε_j} ≥ ĝ_j²` at small couplings for all
  constants.  So no condition on `p₀` or `A₀` enters.
* The numbers `C` are chosen before the constants `a` of `def:admissible`.

## References

* Core, `lem:component-cost`, `eq:step-numbers`, `eq:step-numbers-bound`,
  `lem:gauge-fixing-weight`(i), `def:admissible`, `lem:cascade-factor`(ii).
-/

@[expose] public section

open Filter Finset MeasureTheory

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}

/-! ### The normalisation of the gauge fixing -/

/-- **`z(g, ε)` does not decrease in the coupling** (Core, `eq:gauge-normalisation`):
`re tr v ≤ 1` on `G`. -/
theorem gaugeNormalisation_mono {g g' : ℝ} (hg : 0 < g) (hgg' : g ≤ g') (ε : ℝ) :
    gaugeNormalisation G g ε ≤ gaugeNormalisation G g' ε := by
  rw [gaugeNormalisation_eq_integral, gaugeNormalisation_eq_integral]
  refine integral_mono (integrable_gaugeNormalisation_integrand G g ε)
    (integrable_gaugeNormalisation_integrand G g' ε) fun v ↦ Set.indicator_le_indicator ?_
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ?_)
    (sub_nonneg.2 (re_ntr_le_one v)))
  gcongr

/-- **`|log z(g, ε)| ≤ dim 𝔤 log (min {g, ε})⁻¹ + C_z`** (Core, `lem:gauge-fixing-weight`(i)), for
`0 < g ≤ 1` and `0 < ε ≤ ε_z`, `ε_z = min {r_G, 2 r_σ/π}`, without the condition `g ≤ ε`; the number
`C_z` depends on the group and the radii `r_G`, `r_σ` only. -/
theorem exists_abs_log_gaugeNormalisation_le_min [NeZero N] {rG rσ : ℝ} (hrG : G.IsLogRadius rG)
    (hrσ : IsHaarDensityRadius hG rσ) :
    ∃ Cz : ℝ, 0 ≤ Cz ∧ ∀ ⦃g ε : ℝ⦄, 0 < g → g ≤ 1 → 0 < ε → ε ≤ min rG (2 * rσ / Real.pi) →
      |Real.log (gaugeNormalisation G g ε)| ≤
        Module.finrank ℝ (LieSpace hG) * Real.log (min g ε)⁻¹ + Cz := by
  obtain ⟨C, hC, h⟩ := exists_abs_log_gaugeNormalisation_le hrG hrσ
  have hσ₀ := haarDensityZero_pos hG
  set d := Module.finrank ℝ (LieSpace hG)
  set B := 2 * haarDensityZero hG * Real.sqrt (Real.pi ^ 3 / 2) ^ d
  have hB : 0 < B := by positivity
  refine ⟨C + |Real.log B|, by positivity, fun g ε hg hg₁ hε₀ hε ↦ ?_⟩
  have hm : 0 < min g ε := lt_min hg hε₀
  have hz := gaugeNormalisation_pos G (min g ε) hε₀
  have h₁ := Real.log_le_log hz (gaugeNormalisation_mono hm (min_le_left g ε) ε)
  have h₂ : Real.log (gaugeNormalisation G g ε) ≤ Real.log B :=
    Real.log_le_log (gaugeNormalisation_pos G g hε₀) ((gaugeNormalisation_le hrG hrσ hg hε).trans
      (mul_le_of_le_one_right hB.le (pow_le_one₀ hg.le hg₁)))
  have h₃ := h hm (min_le_right g ε) hε
  have hlog : 0 ≤ (d : ℝ) * Real.log (min g ε)⁻¹ := mul_nonneg d.cast_nonneg
    (Real.log_nonneg ((one_le_inv₀ hm).2 ((min_le_left _ _).trans hg₁)))
  rw [abs_le] at h₃ ⊢
  constructor
  · linarith [h₃.1, abs_nonneg (Real.log B)]
  · linarith [le_abs_self (Real.log B)]

/-! ### The constants of the steps at small couplings -/

namespace AdmissibleConstants

variable (a : AdmissibleConstants)

/-- **The couplings and the thresholds at small couplings** (Core, `def:admissible`(i), (iv)): every
order `j` has `1 ≤ ℓ_j`, `g_j ≤ 1`, `0 < ε_j ≤ e`, and both `log g_j⁻¹` and
`log (min {g_j, ε_j})⁻¹` are at most `ℓ_j = log ĝ_j⁻²`. -/
theorem eventually_log_inv_coupling_le {e : ℝ} (he : 0 < e) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ j ≤ S.k, 1 ≤ Real.log (ĝ j ^ (-2 : ℤ)) ∧ S.coupling j ≤ 1 ∧
        0 < S.ε j ∧ S.ε j ≤ e ∧ Real.log (min (S.coupling j) (S.ε j))⁻¹ ≤
          Real.log (ĝ j ^ (-2 : ℤ)) := by
  filter_upwards [a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_ref ((tendsto_couplingThreshold a.A₀ a.p₀).eventually (ge_mem_nhds he)),
    a.eventually_forall_ref ((tendsto_couplingThreshold 1 (-a.p₀)).eventually
      (ge_mem_nhds a.A₀_pos)),
    a.eventually_forall_ref (Ioo_mem_nhdsGT one_half_pos)] with γ hx hε hA hhalf S ĝ h hg j hj
  have hĝ := h.ref_pos hj
  have hx := hx h hg j hj
  have hĝ₂ : ĝ j ≤ 1 / 2 := (hhalf h hg j hj).2.le
  have hxp : 0 < Real.log (ĝ j ^ (-2 : ℤ)) ^ a.p₀ := Real.rpow_pos_of_pos (by linarith) _
  have hsqrt : √(3 / 2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hεj : S.ε j = a.A₀ * ĝ j * Real.log (ĝ j ^ (-2 : ℤ)) ^ a.p₀ := h.ε_eq j hj
  have hA := hA h hg j hj
  rw [couplingThreshold, one_mul, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
    div_le_iff₀ hxp] at hA
  have hmin : ĝ j ^ 2 ≤ min (S.coupling j) (S.ε j) := by
    refine le_min ((by nlinarith : ĝ j ^ 2 ≤ ĝ j).trans (h.ref_le_coupling j hj)) ?_
    rw [hεj]
    nlinarith [mul_le_mul_of_nonneg_left hA hĝ.le]
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · refine (h.coupling_le_ref j hj).trans ?_
    nlinarith
  · rw [hεj]
    have := a.A₀_pos
    positivity
  · rw [h.ε_eq j hj]
    exact hε h hg j hj
  · refine Real.log_le_log (inv_pos.2 ((pow_pos hĝ 2).trans_le hmin)) ?_
    rw [zpow_neg, zpow_ofNat]
    exact inv_anti₀ (pow_pos hĝ 2) hmin

/-- **`ℓ_j ≤ 2 ℓ_n` in the depth of `n`** (Core, `lem:cascade-factor`(ii), as used in
`lem:component-cost`), with `ℓ_j = log ĝ_j⁻²`: the orders `n - N(n) ≤ j ≤ n` of every admissible
system with a small last coupling. -/
theorem eventually_log_ref_le_two_mul {L : ℕ} (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ j ≤ n, n - S.depth a ĝ n ≤ j →
        Real.log (ĝ j ^ (-2 : ℤ)) ≤ 2 * Real.log (ĝ n ^ (-2 : ℤ)) := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL 2 one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hN hx S ĝ h hg hSL n hn j hjn hj
  have hN := hN h hg hSL n hn
  have hx := hx h hg n hn
  rw [Real.rpow_one] at hN
  have hsub : ((n - j : ℕ) : ℝ) ≤ S.depth a ĝ n := by exact_mod_cast (by omega)
  exact h.isCouplingSequence_ref.log_le_two_mul_log a.β₀_pos.le a.β₀_le hjn hn
    (h.ref_pos (hjn.trans hn)) (h.ref_pos hn) (by linarith) (by nlinarith)

/-- **`R_i ≤ L² ℓ_n^r` in the depth of `n`** (Core, `lem:component-cost`), with
`ℓ_n = log ĝ_n⁻²`: the orders `n - N(n) < i ≤ n` of every admissible system with a small last
coupling. -/
theorem eventually_R_le_sq_mul_log_rpow {L : ℕ} (hL : 1 < L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ i ≤ n, n - S.depth a ĝ n < i →
        (S.R i : ℝ) ≤ L ^ 2 * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r := by
  filter_upwards [a.eventually_R_oldOrder_succ_le_mul hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)] with γ hR hx S ĝ h hg hSL n hn i hin hi
  have h₁ : (S.R i : ℝ) ≤ S.L * S.R n := by
    exact_mod_cast (S.R_le_R hi (hin.trans hn)).trans (hR h hg hSL n hn (hi.trans_le hin))
  have h₂ := h.R_le_mul_log_rpow hn
    (Real.one_le_rpow (hx h hg n hn) (zero_le_two.trans a.two_le_r))
  rw [hSL] at h₁ h₂
  calc (S.R i : ℝ) ≤ L * (L * Real.log (ĝ n ^ (-2 : ℤ)) ^ a.r) := h₁.trans (by gcongr)
    _ = _ := by ring

end AdmissibleConstants

variable [NeZero N] (hG)

include hG in
/-- **`|log z(g_j, ε_j)| ≤ C ℓ_j`** for every order `j` of an admissible system with a small last
coupling (Core, `lem:component-cost`, `lem:gauge-fixing-weight`(i)), with `ℓ_j = log ĝ_j⁻²`.  The
number `C` depends on the group only. -/
theorem exists_eventually_abs_log_gaugeNormalisation_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → ∀ j ≤ S.k,
        |Real.log (gaugeNormalisation G (S.coupling j) (S.ε j))| ≤
          C * Real.log (ĝ j ^ (-2 : ℤ)) := by
  obtain ⟨rG, hrG⟩ := G.exists_isLogRadius
  obtain ⟨rσ, hrσ⟩ := exists_isHaarDensityRadius hG
  obtain ⟨Cz, hCz, hz⟩ := exists_abs_log_gaugeNormalisation_le_min hrG hrσ
  have he : 0 < min rG (2 * rσ / Real.pi) :=
    lt_min hrG.pos (div_pos (mul_pos two_pos hrσ.pos) Real.pi_pos)
  refine ⟨Module.finrank ℝ (LieSpace hG) + Cz, by positivity, fun a ↦ ?_⟩
  filter_upwards [a.eventually_log_inv_coupling_le he] with γ hγ S ĝ h hg j hj
  obtain ⟨hx, hg₁, hε₀, hε, hlog⟩ := hγ h hg j hj
  refine (hz (h.coupling_pos hj) hg₁ hε₀ hε).trans ?_
  rw [add_mul]
  gcongr
  exact le_mul_of_one_le_right hCz hx

/-- **`eq:step-numbers-bound` along an admissible system** (Core, as used in `lem:component-cost`):
the numbers of a cube `□` of `𝗌_{j+1}` for two pairs of regions differ by at most
`C ℓ_j #(T^{(j+1)} ∩ □)`, with `ℓ_j = log ĝ_j⁻²`, if the last coupling is small.  The number `C`
depends on the group, `L`, `a₀` and `b₀` only. -/
theorem exists_eventually_abs_stepConstantAt_sub_le (L : ℕ) (a₀ b₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : AdmissibleConstants, ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → ĝ S.k ≤ γ → S.L = L →
      ∀ ⦃j : ℕ⦄ (hj : j < S.k) (c : (S.s (j + 1) hj).Idx) (Ω Λ Ω' Λ' : Finset (Site S.size)),
        |stepConstantAt hG hj (S.coupling j) (S.ε j) a₀ b₀ c Ω Λ -
            stepConstantAt hG hj (S.coupling j) (S.ε j) a₀ b₀ c Ω' Λ'| ≤
          C * Real.log (ĝ j ^ (-2 : ℤ)) *
            #((S.cells (j + 1) hj).pointsIn ((S.s (j + 1) hj).sites c)) := by
  obtain ⟨Cz, hCz, hz⟩ := exists_eventually_abs_log_gaugeNormalisation_le hG
  set d : ℝ := ((Module.finrank ℝ (LieSpace hG) : ℕ) : ℝ) with hd
  set s := |Real.log (haarDensityZero hG)|
  refine ⟨4 * (L : ℝ) ^ 4 * ((d + s) * 2 + |a₀|) + (L : ℝ) ^ 4 * Cz + 4 * |b₀|, by positivity,
    fun a ↦ ?_⟩
  filter_upwards [hz a, a.eventually_log_inv_coupling_le one_pos]
    with γ hz hγ S ĝ h hg hSL j hj c Ω Λ Ω' Λ'
  obtain ⟨hx, hg₁, hε₀, -, hlog⟩ := hγ h hg j hj.le
  have hgj := h.coupling_pos hj.le
  have hz := hz h hg j hj.le
  refine (abs_stepConstantAt_sub_le hj _ _ a₀ b₀ c Ω Λ Ω' Λ').trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [hSL]
  set x := Real.log (ĝ j ^ (-2 : ℤ))
  have hlog' : Real.log (S.coupling j)⁻¹ ≤ x := (Real.log_le_log (inv_pos.2 hgj)
    (inv_anti₀ (lt_min hgj hε₀) (min_le_left _ _))).trans hlog
  have hbond : |haarBondConstant hG (S.coupling j)| ≤ (d + s) * (2 * x) :=
    (abs_haarBondConstant_le hG hgj hg₁).trans (by gcongr; linarith)
  have ha : |a₀| ≤ |a₀| * x := le_mul_of_one_le_right (abs_nonneg _) hx
  have hb : |b₀| ≤ |b₀| * x := le_mul_of_one_le_right (abs_nonneg _) hx
  calc _ ≤ 4 * (L : ℝ) ^ 4 * ((d + s) * (2 * x) + |a₀| * x) + (L : ℝ) ^ 4 * (Cz * x) +
        4 * (|b₀| * x) := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
