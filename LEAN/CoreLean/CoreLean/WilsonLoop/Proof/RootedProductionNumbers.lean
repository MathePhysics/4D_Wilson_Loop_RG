module

public import CoreLean.WilsonLoop.Proof.ProductionConstant
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The numerical conditions of the size bound at small coupling

The size bound [WL] `thm:size-bound` asks, besides the counting, three numerical conditions on the
amplitude `ρ_k`, the power saving `ϖ_k` and a real bound `E` of the old sum `𝖤_k`:
* the hypothesis of `prop:rooted-sums`(iii), `10368 u_⋆ e^{1/60} C_{S'} ρ_k ≤ ν`;
* the hypothesis of `prop:rooted-sums`(v), `e^{1/50} K_box 𝖤_k ≤ 1/2`;
* the hypothesis `E_α + E_β + E_o ≤ ν/2` of `thm:size-bound`, with the totals of
  `eq:rooted-totals`.
When `𝖤_k ≤ C_𝖤 ρ_k`, all three are multiples of `ρ_k` at most, and they hold for all couplings
below one threshold `γ`. On the same interval the production bound `cor:production-bound` holds.

## Main statements

* `eventually_rootedTotals_le`: the three conditions for all `ρ, ϖ ≤ δ`, `δ` small.
* `ClassParameterConstants.eventually_rootedTotals_le`: the same uniformly for all couplings
  `0 < g, ĝ ≤ γ`, `γ` small; it does not involve the next amplitude.
* `ClassParameterConstants.eventually_rootedTotals_and_production_le`: the three conditions and
  the production bound `(3/2) C_{S'} ρ_{k+1}` of `cor:production-bound` below one threshold.
* `freeRootedTotal_le`, `dependentRootedTotal_le_oldRootedTotal`,
  `occurrence_condition_of_le`: the totals of the polymer, member and occurrence vertices as they
  are counted (`C_root`, `L⁴ e^{-κ'}`, `c_a`, the production bound `P_q ≤ 2 C_{S'} ρ_k`) are at
  most `E_α + E_β` and `E_o`, and the occurrence condition in terms of `P_q` follows.

## Implementation notes

The couplings `g` of `ρ_k` and `ĝ` of `ϖ_k` are independent. The constant `C_{S'}` of the first
three conditions is arbitrary; the last statement takes it to be `productionConstant`
(`eq:size-constant`).

## References

[WL] `eq:class-parameters`, `prop:rooted-sums`(iii), (v), `thm:size-bound`, `eq:rooted-totals`,
`eq:size-bound-new`, `cor:production-bound`, `eq:size-constant`, `eq:rho-ratio`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The numerical conditions of [WL] `thm:size-bound` at small `ρ` and `ϖ`**: if the old sum is
`E ≤ C_𝖤 ρ`, then for all `ρ, ϖ ≤ δ` with `δ` small, the hypotheses of `prop:rooted-sums`(iii)
and (v) hold, and so does `E_α + E_β + E_o ≤ ν/2` with the totals of `eq:rooted-totals`,
`E_α = C_α ρ`, `E_β = C_β ϖ E`, `E_o = e^{1/60} K E + 6 K C_{S'} ρ`. -/
theorem eventually_rootedTotals_le {ν Cα Cβ CE K u CS' : ℝ} (hν : 0 < ν) (hα : 0 ≤ Cα)
    (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K) (hu : 0 ≤ u) (hCS : 0 ≤ CS') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ϖ E : ℝ, 0 ≤ ρ → ρ ≤ δ → 0 ≤ ϖ → ϖ ≤ δ → 0 ≤ E → E ≤ CE * ρ →
      10368 * u * Real.exp (1 / 60) * CS' * ρ ≤ ν ∧
      Real.exp (1 / 50) * K * E ≤ 1 / 2 ∧
      Cα * ρ + Cβ * ϖ * E + oldRootedTotal K CS' E ρ ≤ ν / 2 := by
  filter_upwards [eventually_const_mul_le_nhdsGT_zero 1 one_pos,
    eventually_const_mul_le_nhdsGT_zero (10368 * u * Real.exp (1 / 60) * CS') hν,
    eventually_const_mul_le_nhdsGT_zero (Real.exp (1 / 50) * K * CE) one_half_pos,
    eventually_const_mul_le_nhdsGT_zero
      (Cα + Cβ * CE + Real.exp (1 / 60) * K * CE + 6 * K * CS') (half_pos hν)]
    with δ hδ₁ hocc hmem htot ρ ϖ E hρ hρδ hϖ hϖδ hE hEρ
  have hϖ₁ : ϖ ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 10368 * u * Real.exp (1 / 60) * CS' * δ := by gcongr
      _ ≤ ν := hocc
  · calc
      _ ≤ Real.exp (1 / 50) * K * (CE * ρ) := by gcongr
      _ ≤ Real.exp (1 / 50) * K * CE * δ := by rw [← mul_assoc]; gcongr
      _ ≤ 1 / 2 := hmem
  · calc
      _ ≤ Cα * ρ + Cβ * 1 * (CE * ρ) +
          (Real.exp (1 / 60) * K * (CE * ρ) + 6 * K * CS' * ρ) := by
        unfold oldRootedTotal
        gcongr
      _ = (Cα + Cβ * CE + Real.exp (1 / 60) * K * CE + 6 * K * CS') * ρ := by ring
      _ ≤ _ * δ := by gcongr
      _ ≤ ν / 2 := htot

/-- **The numerical conditions of [WL] `thm:size-bound` below one coupling threshold**: for all
small `γ > 0` and all couplings `0 < g, ĝ ≤ γ`, with `ρ = ρ(g)`, `ϖ ≤ C_ϖ / (log ĝ⁻²)^p`
(`eq:expansion-condition`) and the old sum `E ≤ C_𝖤 ρ`, the hypotheses of
`prop:rooted-sums`(iii) and (v) and `E_α + E_β + E_o ≤ ν/2` (`eq:rooted-totals`) hold. -/
theorem ClassParameterConstants.eventually_rootedTotals_le {A₁ p₀ : ℝ}
    (P : ClassParameterConstants A₁ p₀) {ν Cα Cβ CE K u CS' p : ℝ} (Cϖ : ℝ) (hν : 0 < ν)
    (hα : 0 ≤ Cα) (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K) (hu : 0 ≤ u) (hCS : 0 ≤ CS')
    (hp : 0 < p) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ g ĝ ϖ E : ℝ, 0 < g → g ≤ γ → 0 < ĝ → ĝ ≤ γ →
      0 ≤ ϖ → ϖ ≤ Cϖ / cutoffRadius 1 p ĝ → 0 ≤ E → E ≤ CE * P.rho g →
      10368 * u * Real.exp (1 / 60) * CS' * P.rho g ≤ ν ∧
      Real.exp (1 / 50) * K * E ≤ 1 / 2 ∧
      Cα * P.rho g + Cβ * ϖ * E + oldRootedTotal K CS' E (P.rho g) ≤ ν / 2 := by
  obtain ⟨δ, hδ, hsmall⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (WilsonLoop.eventually_rootedTotals_le hν hα hβ hCE hK hu hCS)).exists
  filter_upwards [P.eventually_forall_rho_le hδ,
    eventually_forall_div_cutoffRadius_le Cϖ one_pos hp hδ]
    with γ hρ hϖ g ĝ ϖ E hg hgγ hĝ hĝγ hϖ₀ hϖ' hE hEρ
  exact hsmall _ _ _ (P.rho_nonneg g) (hρ g hg hgγ) hϖ₀ (hϖ'.trans (hϖ ĝ hĝ hĝγ)) hE hEρ

/-- **One threshold for the size bound and the production bound**: for all small `γ > 0` and all
couplings `0 < g, ĝ ≤ γ`, with `ρ_k = ρ(g)`, `ϖ_k ≤ C_ϖ / (log ĝ⁻²)^p`, the old sum
`E ≤ C_𝖤 ρ_k` and `ρ_k ≤ (1 + β₀)⁶ ρ_{k+1}` (`eq:rho-ratio`), the three numerical conditions
of [WL] `thm:size-bound` (the hypotheses of `prop:rooted-sums`(iii), (v) and
`E_α + E_β + E_o ≤ ν/2`; its count conditions are separate) hold with
`C_{S'} = productionConstant ν β₀ C_α` (`eq:size-constant`), and the right side of
`eq:size-bound` is at most `(3/2) C_{S'} ρ_{k+1}` (`cor:production-bound`). The first three
conclusions do not involve `ρ_{k+1}` (`ClassParameterConstants.eventually_rootedTotals_le`). -/
theorem ClassParameterConstants.eventually_rootedTotals_and_production_le {A₁ p₀ : ℝ}
    (P : ClassParameterConstants A₁ p₀) {ν Cα Cβ CE K u p : ℝ} (β₀ Cϖ : ℝ) (hν : 0 < ν)
    (hα : 0 < Cα) (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K) (hu : 0 ≤ u) (hp : 0 < p) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ g ĝ ρ' ϖ E : ℝ, 0 < g → g ≤ γ → 0 < ĝ → ĝ ≤ γ →
      0 ≤ ϖ → ϖ ≤ Cϖ / cutoffRadius 1 p ĝ → 0 ≤ E → E ≤ CE * P.rho g →
      P.rho g ≤ (1 + β₀) ^ 6 * ρ' →
      10368 * u * Real.exp (1 / 60) * productionConstant ν β₀ Cα * P.rho g ≤ ν ∧
      Real.exp (1 / 50) * K * E ≤ 1 / 2 ∧
      Cα * P.rho g + Cβ * ϖ * E +
        oldRootedTotal K (productionConstant ν β₀ Cα) E (P.rho g) ≤ ν / 2 ∧
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (Cα * P.rho g) (Cβ * ϖ * E)
        (oldRootedTotal K (productionConstant ν β₀ Cα) E (P.rho g)) ≤
          3 / 2 * productionConstant ν β₀ Cα * ρ' := by
  filter_upwards [P.eventually_rootedTotals_le Cϖ hν hα.le hβ hCE hK hu
      (productionConstant_nonneg β₀ hν.le hα.le) hp,
    P.eventually_productionBound_le β₀ Cϖ hν hα hβ hCE hK hp]
    with γ htot hprod g ĝ ρ' ϖ E hg hgγ hĝ hĝγ hϖ hϖ' hE hEρ hratio
  obtain ⟨hocc, hmem, hsum⟩ := htot g ĝ ϖ E hg hgγ hĝ hĝγ hϖ hϖ' hE hEρ
  exact ⟨hocc, hmem, hsum, hprod g ĝ ρ' ϖ E hg hgγ hĝ hĝγ hϖ hϖ' hE hEρ hratio⟩

/-! ### The totals as they are counted -/

/-- **The free total as it is counted** ([WL] `prop:rooted-sums`(iv), (v)): the polymer vertices
without members cost `2 α` and those with members `3 ϖ K_box E`, both times `C_root L⁴ e^{-κ'}`.
With `α ≤ c_a ρ` this is at most `E_α + E_β = C_α ρ + C_β ϖ E` of `eq:rooted-totals`, with
`C_α = 2 C_root c_a L⁴ e^{-κ'}` and `C_β = 3 C_root K_box L⁴ e^{-κ'}` (here `A = L⁴ e^{-κ'}`);
equality for `α = c_a ρ`. -/
theorem freeRootedTotal_le {Croot ca A α ρ ϖ K E : ℝ} (hroot : 0 ≤ Croot) (hA : 0 ≤ A)
    (hα : α ≤ ca * ρ) :
    Croot * ((2 * α + 3 * ϖ * (K * E)) * A) ≤
      2 * Croot * ca * A * ρ + 3 * Croot * K * A * ϖ * E :=
  calc
    _ ≤ Croot * ((2 * (ca * ρ) + 3 * ϖ * (K * E)) * A) := by gcongr
    _ = _ := by ring

/-- **The dependent total as it is counted** ([WL] `prop:rooted-sums`(ii), (iii)): the members
cost `e^{1/60} K_box E` and the occurrences `3 K_box P_q`. With the production bound
`P_q ≤ 2 C_{S'} ρ` this is at most `E_o` of `eq:rooted-totals`; equality for `P_q = 2 C_{S'} ρ`. -/
theorem dependentRootedTotal_le_oldRootedTotal {K CS' E ρ b : ℝ} (hK : 0 ≤ K)
    (hb : b ≤ 2 * CS' * ρ) :
    Real.exp (1 / 60) * (K * E) + 3 * (K * b) ≤ oldRootedTotal K CS' E ρ :=
  calc
    _ ≤ Real.exp (1 / 60) * (K * E) + 3 * (K * (2 * CS' * ρ)) := by gcongr
    _ = _ := by unfold oldRootedTotal; ring

/-- **The occurrence condition in terms of the production bound**: the hypothesis
`10368 u_⋆ e^{1/60} C_{S'} ρ ≤ ν` of [WL] `prop:rooted-sums`(iii) gives
`5184 u_⋆ e^{1/60} P_q ≤ ν` for a production bound `P_q ≤ 2 C_{S'} ρ`. -/
theorem occurrence_condition_of_le {u CS' ρ ν b : ℝ} (hu : 0 ≤ u) (hb : b ≤ 2 * CS' * ρ)
    (h : 10368 * u * Real.exp (1 / 60) * CS' * ρ ≤ ν) :
    5184 * u * Real.exp (1 / 60) * b ≤ ν :=
  calc
    _ ≤ 5184 * u * Real.exp (1 / 60) * (2 * CS' * ρ) := by gcongr
    _ = 10368 * u * Real.exp (1 / 60) * CS' * ρ := by ring
    _ ≤ ν := h

end CoreLean.WilsonLoop
