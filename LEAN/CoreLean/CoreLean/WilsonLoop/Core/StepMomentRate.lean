module

public import CoreLean.WilsonLoop.Core.StepBeta
public import CoreLean.WilsonLoop.Core.StepFunctionalAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingLimit

/-!
# The rate of the moments of a step — [WL] `lem:infinite-volume`(iii)

[WL] (`lem:infinite-volume`(iii)) says that the moments `β(𝐄^{(n+1)}_m)` of the first family of the
step `n + 1` on the tori `𝕋_m` of the chain `𝔗_∞` converge to the coefficient `β_{n+1}` of
`eq:beta-definition`, and that each differs from the limit by at most the bound
`eq:infinite-volume-coefficient` of Core `cor:infinite-volume-coefficient`.  `Core/StepBeta.lean`
proves the convergence (`eventually_tendsto_stepMoment`); this file proves the rate, from the rates
of the two parts of [WL] `eq:beta-split`: the moments at zero coupling
(`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`) and those of the fluctuation integral
(`eventually_exists_abs_fluctMoment_sub_le`).

## Main statements

* `ZeroCouplingSetting.IsStepRegime.of_le_const`: the conditions of a small step for a constant `C`
  hold for every smaller positive constant.
* `ZeroCouplingSetting.isStepRegime_comp_min`: couplings and thresholds which satisfy the conditions
  of a small step at the steps `0, …, k` are, frozen beyond `k`, those of a small step.
* `ZeroCouplingSetting.eventually_exists_abs_stepMoment_sub_stepBeta_le`: **the rate**,
  `|β(𝐄^{(n+1)}_m) - β_{n+1}| ≤ K e^{-cellNum (n + 1) / (16 M)}` on every torus of the chain, for
  couplings and thresholds of a small step.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`(iii).
* Core `cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace ZeroCouplingSetting

/-! ### Small steps -/

/-- **The conditions of a small step hold for every smaller positive constant `C'`**: the bound
`e^{-(ϑ_j/g_j)²/C} ≤ ϑ_j` grows with `C`. -/
theorem IsStepRegime.of_le_const {γ C C' : ℝ} {ϑ g : ℕ → ℝ} (h : IsStepRegime γ C ϑ g)
    (hC' : 0 < C') (hC : C' ≤ C) : IsStepRegime γ C' ϑ g where
  g_pos := h.g_pos
  g_le := h.g_le
  ϑ_pos := h.ϑ_pos
  ϑ_le := h.ϑ_le
  exp_le j := by
    refine le_trans (Real.exp_le_exp.2 ?_) (h.exp_le j)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hC' hC

/-- **Couplings and thresholds which are those of a small step at the steps `0, …, k` are, frozen
beyond `k`, those of a small step**: `j ↦ g_{min j k}` and `j ↦ ϑ_{min j k}` satisfy
`IsStepRegime`.  The coefficients of the steps up to `k + 1` read the steps up to `k` only
(`stepBeta_congr`), so this is how the conditions at finitely many steps (those of a history of a
tube) are brought to the form of `IsStepRegime`, which asks them at every step. -/
theorem isStepRegime_comp_min {γ C : ℝ} {ϑ g : ℕ → ℝ} {k : ℕ}
    (h : ∀ j ≤ k, 0 < g j ∧ g j ≤ γ ∧ 0 < ϑ j ∧ ϑ j ≤ γ ∧
      Real.exp (-(ϑ j / g j) ^ 2 / C) ≤ ϑ j) :
    IsStepRegime γ C (fun j ↦ ϑ (min j k)) (fun j ↦ g (min j k)) where
  g_pos j := (h _ (min_le_right j k)).1
  g_le j := (h _ (min_le_right j k)).2.1
  ϑ_pos j := (h _ (min_le_right j k)).2.2.1
  ϑ_le j := (h _ (min_le_right j k)).2.2.2.1
  exp_le j := (h _ (min_le_right j k)).2.2.2.2

/-! ### The rate -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The rate of the moments of a step towards the coefficient `β_{n+1}`** ([WL]
`lem:infinite-volume`(iii): "each limit differs from the moment on a torus `𝕋_m` which admits the
step `n` by at most the bound `eq:infinite-volume-coefficient`"; Core
`cor:infinite-volume-coefficient`): for a simple group, in the regime, there are `γ > 0`, `C > 0`
and `K ≥ 0` such that for couplings and thresholds of a small step, on every torus `𝕋_m` of the
chain, `|β(𝐄^{(n+1)}_m) - β_{n+1}| ≤ K e^{-cellNum (n + 1) / (16 M)}` (`chainRate`).

By [WL] `eq:beta-split` the moment is that at zero coupling plus that of the fluctuation integral on
every torus (`eventually_polarisationBeta_stepFunctional`), and `β_{n+1} = b_{n+1} + f`
(`eventually_stepBeta_succ_eq_add`), so the bound is the sum of the rates of the two parts
(`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`,
`eventually_exists_abs_fluctMoment_sub_le`), the coefficients of the earlier steps being the limits
of their moments (`eventually_hasLimitCoefficients_stepBeta`). -/
theorem eventually_exists_abs_stepMoment_sub_stepBeta_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ K : ℝ, 0 ≤ K ∧ ∀ ϑ g : ℕ → ℝ,
      IsStepRegime γ C ϑ g → ∀ n m : ℕ,
        |P.stepMoment ϑ g (P.stepBeta ϑ g) n m - P.stepBeta ϑ g (n + 1)| ≤
          K * P.chainRate n m (n + 1) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple,
    eventually_exists_abs_fluctMoment_sub_le hsimple, eventually_stepBeta_succ_eq_add hsimple,
    eventually_hasLimitCoefficients_stepBeta hsimple, eventually_polarisationBeta_stepFunctional]
    with P ⟨K₀, hK₀, hZ⟩ ⟨γ₁, hγ₁, C₁, hC₁, K₁, hK₁, hfl⟩ ⟨γ₂, hγ₂, C₂, hC₂, hβ⟩
      ⟨γ₃, hγ₃, C₃, hC₃, hlim⟩ ⟨ε, hε, hsplit⟩
  refine ⟨min (min γ₁ γ₂) (min γ₃ ε), lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ hε),
    max (max C₁ C₂) C₃, lt_max_of_lt_right hC₃, K₀ + K₁, add_nonneg hK₀ hK₁,
    fun ϑ g h n m ↦ ?_⟩
  have hreg {γ' C' : ℝ} (hγ' : min (min γ₁ γ₂) (min γ₃ ε) ≤ γ') (hC' : 0 < C')
      (hC : C' ≤ max (max C₁ C₂) C₃) : IsStepRegime γ' C' ϑ g :=
    (h.of_le_const hC' hC).mono hγ'
  have h₁ := hreg ((min_le_left _ _).trans (min_le_left _ _)) hC₁
    ((le_max_left _ _).trans (le_max_left _ _))
  have h₂ := hreg ((min_le_left _ _).trans (min_le_right _ _)) hC₂
    ((le_max_right _ _).trans (le_max_left _ _))
  have h₃ := hreg ((min_le_right _ _).trans (min_le_left _ _)) hC₃ (le_max_right _ _)
  obtain ⟨f, hf, hfm⟩ := hfl ϑ g (P.stepBeta ϑ g) h₁ n (hlim ϑ g h₃ n)
  have hstep : P.stepMoment ϑ g (P.stepBeta ϑ g) n m =
      zeroCouplingMoment P n m + P.fluctMoment ϑ g (P.stepBeta ϑ g) n m :=
    hsplit g (P.stepBeta ϑ g) (stepCutoff ϑ) ϑ h.g_pos
      (fun j ↦ ⟨h.isStepCutoff j, (h.ϑ_le j).trans ((min_le_right _ _).trans (min_le_right _ _))⟩)
      n m
  rw [hstep, hβ ϑ g h₂ n, hf.limUnder_eq, add_mul]
  calc |zeroCouplingMoment P n m + P.fluctMoment ϑ g (P.stepBeta ϑ g) n m -
        (zeroCouplingCoeff P n + f)|
      = |(zeroCouplingMoment P n m - zeroCouplingCoeff P n) +
          (P.fluctMoment ϑ g (P.stepBeta ϑ g) n m - f)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hZ n m) (hfm m))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
