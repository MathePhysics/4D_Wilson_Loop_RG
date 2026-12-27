module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.CascadeFactor
public import CoreLean.WilsonLoop.Core.CubeComparison
public import CoreLean.WilsonLoop.Core.PreparatoryTests
public import CoreLean.WilsonLoop.Core.TwoAverages

/-!
# The numbers of `prop:preparatory-tests`

The proof of `prop:preparatory-tests` in the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks
that `K_pr` be large and `c_pr` small, "so that the inequalities which are used hold".  This file
collects these inequalities at a stage `j = h + m` in one structure and proves them, with
`α = 2 B₃ a_⋆` and `ν = A₀ δ'_j`, from `eq:preparatory-conditions` and `lem:cascade-factor`.

## Main definitions

* `ParameterSystem.IsCascadeRegime`: the inequalities between the thresholds which the proof takes
  from `lem:cascade-factor` and from the admissibility of the system.
* `MinimiserConstants.IsPreparatoryFieldSmall`: smallness of the plaquettes and the move for
  the comparisons of the stage.
* `LocalisedBackgroundConstants.preparatoryConstant`: the coefficient `K_pr` of the two bounds
  in `eq:preparatory-conditions`.
* `LocalisedBackgroundConstants.IsPreparatoryStageSmall`: the inequalities at one stage.

## Main statements

* `ParameterSystem.IsAdmissible.ε_succ_le_two_mul`, `.ϑ_succ_le_two_mul`: `ε_{j+1} ≤ 2 ε_j` and
  `ϑ_{j+1} ≤ 2 ϑ_j`.
* `AdmissibleConstants.exists_isCascadeRegime`: the regime holds for `ĝ_k ≤ γ_Φ`.
* `MinimiserConstants.exists_forall_isPreparatoryFieldSmall`: sufficiently small fields meet
  the hypotheses of the comparisons.
* `AdmissibleConstants.IsPreparatorySmall.isPreparatoryStageSmall`: the inequalities at the stage
  follow from `eq:preparatory-conditions` and the cascade bounds.

## References

* Core, `prop:preparatory-tests`, `eq:preparatory-conditions`, `eq:preparatory-alpha`,
  `lem:cascade-factor`, `eq:cascade-factor-bounds`, `def:admissible`, `lem:component-sizes`(iv).
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-! ### The thresholds of an admissible system -/

namespace ParameterSystem

namespace IsAdmissible

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} (h : S.IsAdmissible a ĝ)
  {j : ℕ}
include h

/-- **`ε_{j+1} ≤ 2 ε_j`** for `j < k`, `p₀ ≥ 0` and `log ĝ_{j+1}⁻² ≥ 0` (Core
`lem:cascade-factor`(i), with the factor `1 + β₀ ≤ √2`). -/
theorem ε_succ_le_two_mul (hp₀ : 0 ≤ a.p₀) (hj : j < S.k)
    (hy : 0 ≤ Real.log (ĝ (j + 1) ^ (-2 : ℤ))) : S.ε (j + 1) ≤ 2 * S.ε j := by
  have h₁ := h.isCouplingSequence_ref.couplingThreshold_le_mul_sqrt a.β₀_pos.le a.A₀_pos.le hp₀
    (Nat.lt_succ_self j) hj (h.ref_pos hj.le) (h.ref_mono (Nat.le_succ j) hj) hy
  rw [← h.ε_eq _ hj, ← h.ε_eq _ hj.le, Nat.cast_succ, add_sub_cancel_left, Real.sqrt_one,
    mul_one] at h₁
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (S.ε_pos j hj.le).le)
  linarith [a.β₀_le, Real.sqrt_two_lt_three_halves]

/-- **`ϑ_{j+1} ≤ 2 ϑ_j`** for `j < k`, `p₀ ≥ 0` and `log ĝ_{j+1}⁻² ≥ 0`, as `ϑ = (A₁/A₀) ε`. -/
theorem ϑ_succ_le_two_mul (hp₀ : 0 ≤ a.p₀) (hj : j < S.k)
    (hy : 0 ≤ Real.log (ĝ (j + 1) ^ (-2 : ℤ))) : S.ϑ (j + 1) ≤ 2 * S.ϑ j := by
  rw [h.ϑ_eq _ hj, h.ϑ_eq _ hj.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.ε_succ_le_two_mul hp₀ hj hy)
    (div_pos a.A₁_pos a.A₀_pos).le

end IsAdmissible

/-- **The inequalities between the thresholds** of a system of parameters at an order `n` which the
proof of `prop:preparatory-tests` uses (Core, `lem:cascade-factor`), for an operation with the start
depth `N₀`: with `δ̄_j` the bound of the data with a history and `ε̄_n` that of the backgrounds. -/
structure IsCascadeRegime (a : AdmissibleConstants) (S : ParameterSystem) (ĝ : ℕ → ℝ) (N₀ n : ℕ) :
    Prop where
  /-- `ε_{j+1} ≤ 2 ε_j`. -/
  ε_succ_le : ∀ j < n, S.ε (j + 1) ≤ 2 * S.ε j
  /-- `ϑ_{j+1} ≤ 2 ϑ_j`. -/
  ϑ_succ_le : ∀ j < n, S.ϑ (j + 1) ≤ 2 * S.ϑ j
  /-- `ε_j ≤ δ̄_j`. -/
  ε_le : ∀ j ≤ n, S.ε j ≤ a.cascadeThreshold S.L ĝ j
  /-- `δ̄_j ≤ ε̄_n`. -/
  cascadeThreshold_le : ∀ j ≤ n,
    a.cascadeThreshold S.L ĝ j ≤ a.cascadeBackgroundThreshold S.L ĝ n
  /-- `2 e^{κ_s} L² 4^{N₀} ε_j ≤ δ̄_j`. -/
  mul_ε_le : ∀ j ≤ n,
    2 * Real.exp S.κs * (S.L : ℝ) ^ 2 * 4 ^ N₀ * S.ε j ≤ a.cascadeThreshold S.L ĝ j

end ParameterSystem

/-- **The regime of the cascade holds at small couplings** (Core `lem:cascade-factor`: the number
`γ_Φ`): for constants `a` of `def:admissible` with `p₀ ≥ 0` and a scale factor `L ≥ 4` there is
`γ_Φ > 0` such that the inequalities `IsCascadeRegime` hold for every admissible system with
`ĝ_k ≤ γ_Φ`, at every order `n ≤ k` and for every operation with the depth `N(n)` of
`def:admissible` which can act at the order `n`.  The condition `2 N(n) ≤ (log ĝ_n⁻²)²` of
`ParameterSystem.IsAdmissible.cascadeFactorBounds` is that of `lem:component-sizes`(iv). -/
theorem AdmissibleConstants.exists_isCascadeRegime (a : AdmissibleConstants) (hp₀ : 0 ≤ a.p₀)
    {L : ℕ} (hL : 4 ≤ L) :
    ∃ γΦ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L →
      ĝ S.k ≤ γΦ → ∀ n ≤ S.k, ∀ O : OperationParams, O.depth = S.depth a ĝ n →
        O.IsActive S.toCubeSystem n → S.IsCascadeRegime a ĝ (O.startDepth S.toCubeSystem n) n := by
  obtain ⟨γ₀, hγ₀, ⟨h₁, h₂⟩, h₃⟩ := (eventually_mem_nhdsWithin.and
    (((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and
      (a.eventually_mul_depth_le_rpow (by omega : 1 < L) 2 two_pos)).and
    (a.eventually_forall_ref (eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min one_pos
      (Real.exp_pos (-(a.p₀ + a.cascadeExponent L))))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hg n hn O hO hact ↦ ?_⟩
  subst hSL
  have hy := h₁ hS hg n hn
  have hyj {j : ℕ} (hj : j ≤ n) := h₁ hS hg j (hj.trans hn)
  obtain ⟨-, hgn⟩ := h₃ hS hg n hn
  have hN : 2 * (O.depth : ℝ) ≤ Real.log (ĝ n ^ (-2 : ℤ)) ^ 2 := by
    rw [hO, ← Real.rpow_two]
    exact h₂ hS hg rfl n hn
  have hL₁ : 1 ≤ S.L := by omega
  have hF := hS.cascadeFactorBounds hL S.κs_le_one hp₀ hn hy hact hN
  exact
    { ε_succ_le := fun j hj ↦ hS.ε_succ_le_two_mul hp₀ (hj.trans_le hn) (zero_le_one.trans (hyj hj))
      ϑ_succ_le := fun j hj ↦ hS.ϑ_succ_le_two_mul hp₀ (hj.trans_le hn) (zero_le_one.trans (hyj hj))
      ε_le := fun j hj ↦ by
        rw [hS.ε_eq j (hj.trans hn)]
        exact a.couplingThreshold_le_cascadeThreshold hL₁ (hS.ref_pos (hj.trans hn)) (hyj hj)
      cascadeThreshold_le := fun j hj ↦
        (a.cascadeThreshold_le_cascadeThreshold hL₁ (hS.ref_pos (hj.trans hn)) (hS.ref_mono hj hn)
          (hgn.trans_le (min_le_left _ _)) (hgn.le.trans (min_le_right _ _))).trans
          (a.cascadeThreshold_le_cascadeBackgroundThreshold hL₁ (hS.ref_pos hn) hy)
      mul_ε_le := fun j hj ↦ by
        rw [hS.ε_eq j (hj.trans hn)]
        exact hS.mul_couplingThreshold_le_cascadeThreshold hL S.κs_le_one hj hn hy hact hN }

/-! ### The conditions on the new background -/

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The smallness conditions on the new background** in the proof of `prop:preparatory-tests`
(Core, `eq:preparatory-alpha` and "for `c_pr` small"), for the bound `α` of its plaquettes and the
bound `ν` of the deviation of the data from its averages.  The numbers are those of `thm:minimiser`
(`K`), `thm:background-field` (`Kd`), `lem:localised-background` (`Q`), `cor:axial-straight` (`Cs`,
`cs`), the thresholds `cA` of `lem:two-averages` and `t` of `lem:close-transports`, and the
constants `cr`, `Ar` of the regularity of the data of `U_{𝖸_X}`
(`Label.IsSmallOld.exists_isRegularData_stageBoundaryData`). -/
structure MinimiserConstants.IsPreparatoryFieldSmall (K : MinimiserConstants G r L)
    (Kd : BackgroundFieldNumbers) (eMc : ℕ) (Q : LocalisedBackgroundConstants)
    (Cs cs cA t cr Ar α ν : ℝ) : Prop where
  /-- `eq:cube-comparison-smallness`, with room for the logarithm of the deviation. -/
  cubeComparison : K.IsCubeComparisonSmall Kd eMc Q Cs cs α (2 * ν)
  /-- The conditions of `lem:two-averages`. -/
  twoAverages : K.IsTwoAveragesSmall Q cA α (2 * ν) (2 * (Cs * α + ν))
  /-- The data of `U_{𝖸_X}` are regular. -/
  add_le : 2 * ((L : ℝ) ^ 2 * α) + (Cs * α + ν) ≤ cr
  /-- They are regular with the constant `a^v_1`. -/
  mul_add_le : Ar * (2 * ((L : ℝ) ^ 2 * α) + (Cs * α + ν)) ≤ K.a₁v
  α_le : α ≤ regAvgSmallConst G r L
  two_mul_α_le : 2 * α ≤ t
  ν_le : ν ≤ t

/-- **The conditions on the new background hold for all small `α` and `ν`** (Core,
`eq:preparatory-alpha`). -/
theorem MinimiserConstants.exists_forall_isPreparatoryFieldSmall (K : MinimiserConstants G r L)
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
    {Cs cs cA t cr Ar : ℝ} (hr : 0 < r) (hCs : 0 ≤ Cs)
    (hsm : ∃ a > (0 : ℝ), ∀ ⦃α ν : ℝ⦄, 0 ≤ α → α ≤ a → 0 ≤ ν → ν ≤ a →
      K.IsCubeComparisonSmall Kd eMc Q Cs cs α ν)
    (hcA : 0 < cA) (ht : 0 < t) (hcr : 0 < cr) (hAr : 0 < Ar) :
    ∃ s > (0 : ℝ), ∀ ⦃α ν : ℝ⦄, 0 ≤ α → α ≤ s → 0 ≤ ν → ν ≤ s →
      K.IsPreparatoryFieldSmall Kd eMc Q Cs cs cA t cr Ar α ν := by
  obtain ⟨a₁, ha₁, hsm₁⟩ := hsm
  obtain ⟨a₂, ha₂, hsm₂⟩ := K.exists_forall_isTwoAveragesSmall Q hcA
  have hρ := regAvgSmallConst_pos G hr K.L_pos
  -- `u` is the least of the bounds, `D` the largest of the coefficients
  obtain ⟨u, hu, hu₁, hu₂, hur, hua, hut, huρ⟩ : ∃ u > (0 : ℝ), u ≤ a₁ ∧ u ≤ a₂ ∧ u ≤ cr ∧
      u ≤ K.a₁v / Ar ∧ u ≤ t ∧ u ≤ regAvgSmallConst G r L := by
    have := K.a₁v_pos
    refine ⟨min a₁ (min a₂ (min cr (min (K.a₁v / Ar) (min t (regAvgSmallConst G r L))))),
      by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  have hD₀ : 0 < 2 * (L : ℝ) ^ 2 + 2 * Cs + 2 := by positivity
  refine ⟨u / (2 * (2 * (L : ℝ) ^ 2 + 2 * Cs + 2)), by positivity, fun α ν hα₀ hα hν₀ hν ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)] at hα hν
  have h₁ : 0 ≤ (L : ℝ) ^ 2 * α := by positivity
  have h₂ : 0 ≤ Cs * α := by positivity
  have h₃ : 0 ≤ (L : ℝ) ^ 2 * ν := by positivity
  have h₄ : 0 ≤ Cs * ν := by positivity
  have hαu : 4 * ((L : ℝ) ^ 2 * α) + 4 * (Cs * α) + 4 * α ≤ u := le_of_eq_of_le (by ring) hα
  have hνu : 4 * ν ≤ u := by linarith
  clear hα hν
  have hsum : 2 * ((L : ℝ) ^ 2 * α) + (Cs * α + ν) ≤ u := by linarith
  exact
    { cubeComparison := hsm₁ hα₀ (by linarith) (by linarith) (by linarith)
      twoAverages := hsm₂ (by linarith) (by linarith) (by linarith)
      add_le := hsum.trans hur
      mul_add_le := (mul_le_mul_of_nonneg_left hsum hAr.le).trans ((le_div_iff₀' hAr).1 hua)
      α_le := by linarith
      two_mul_α_le := by linarith
      ν_le := by linarith }

/-! ### The conditions on the thresholds -/

namespace LocalisedBackgroundConstants

variable (Q : LocalisedBackgroundConstants)

/-- **The constant `K_pr`** (Core, `prop:preparatory-tests`), for the numbers `Q` of
`lem:localised-background`, the scale factor `L`, the constants `C_s` of `cor:axial-straight` and
`B₃` of `thm:minimiser`, and the constant `A₀` of the deviation of the data (`K_B` of
`eq:preparatory-b`). -/
def preparatoryConstant (L : ℕ) (Cs B₃ A₀ : ℝ) : ℝ :=
  A₀ * (2560 * Q.Cc * (L : ℝ) ^ 2 + 240 * Q.Cc + 160 * L + 2 * (1 + 8 * Q.K₃ * Q.Cc) + 4) +
    Q.Cc * Cs * B₃ * (160 + 64 * Q.K₃)

variable {Q} {Cs B₃ A₀ : ℝ} (hCs : 0 ≤ Cs) (hB₃ : 0 ≤ B₃) (hA₀ : 0 ≤ A₀)
include hCs hB₃ hA₀

/-- A coefficient of `A₀` in `K_pr` is a bound of `A₀ δ'` by the thresholds. -/
theorem mul_le_of_preparatoryConstant_mul_le {x δ' y : ℝ} (hδ' : 0 ≤ δ')
    (hx : x ≤ 2560 * Q.Cc * (L : ℝ) ^ 2 + 240 * Q.Cc + 160 * L + 2 * (1 + 8 * Q.K₃ * Q.Cc) + 4)
    (h : Q.preparatoryConstant L Cs B₃ A₀ * δ' ≤ y) : x * (A₀ * δ') ≤ y := by
  have hCc := Q.Cc_nonneg
  have hK₃ := Q.K₃_nonneg
  have h₁ : 0 ≤ Q.Cc * Cs * B₃ * (160 + 64 * Q.K₃) := by positivity
  refine le_trans ?_ h
  rw [← mul_assoc, mul_comm x]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hx hA₀).trans (le_add_of_nonneg_right h₁)) hδ'

/-- A coefficient of `C_c C_s B₃` in `K_pr` is a bound of `C_c C_s B₃ e a_⋆` by the thresholds. -/
theorem mul_exp_le_of_preparatoryConstant_mul_le {x e aStar y : ℝ} (he : 0 ≤ e) (ha : 0 ≤ aStar)
    (hx : x ≤ 160 + 64 * Q.K₃) (h : Q.preparatoryConstant L Cs B₃ A₀ * e * aStar ≤ y) :
    x * (Q.Cc * Cs * B₃ * (e * aStar)) ≤ y := by
  have hCc := Q.Cc_nonneg
  have hK₃ := Q.K₃_nonneg
  have h₁ : 0 ≤ A₀ * (2560 * Q.Cc * (L : ℝ) ^ 2 + 240 * Q.Cc + 160 * L +
    2 * (1 + 8 * Q.K₃ * Q.Cc) + 4) := by positivity
  refine le_trans ?_ h
  rw [mul_assoc (Q.preparatoryConstant L Cs B₃ A₀), ← mul_assoc, mul_comm x]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
    (le_add_of_nonneg_left h₁)) (by positivity)

omit hCs hB₃ hA₀ in
/-- `K_pr ≥ 1`. -/
theorem one_le_preparatoryConstant (hCs : 0 ≤ Cs) (hB₃ : 0 ≤ B₃) (hA₀ : 1 ≤ A₀) :
    1 ≤ Q.preparatoryConstant L Cs B₃ A₀ := by
  have hCc := Q.Cc_nonneg
  have hK₃ := Q.K₃_nonneg
  have h₁ : 0 ≤ Q.Cc * Cs * B₃ * (160 + 64 * Q.K₃) := by positivity
  have h₂ : 0 ≤ 2560 * Q.Cc * (L : ℝ) ^ 2 + 240 * Q.Cc + 160 * L + 2 * (8 * Q.K₃ * Q.Cc) := by
    positivity
  have h₃ : 1 * 1 ≤ A₀ * (2560 * Q.Cc * (L : ℝ) ^ 2 + 240 * Q.Cc + 160 * L +
      2 * (1 + 8 * Q.K₃ * Q.Cc) + 4) :=
    mul_le_mul hA₀ (by linarith) zero_le_one (zero_le_one.trans hA₀)
  rw [preparatoryConstant]
  linarith

end LocalisedBackgroundConstants

/-- **The conditions of the stage `j` on the thresholds** in the proof of `prop:preparatory-tests`
(Core: "`K_pr` is taken so large … that the inequalities which are used hold"), for the bound `α` of
the plaquettes of the new background, the bound `ν` of the deviation of the data and the bound
`δbar` of (vi). -/
structure LocalisedBackgroundConstants.IsPreparatoryStageSmall (Q : LocalisedBackgroundConstants)
    (Cs : ℝ) (S : ParameterSystem) (β α ν δbar : ℝ) (j : ℕ) : Prop where
  /-- The lower bound on the cube size at the current scale in `prop:preparatory-tests`. -/
  eight_le_R : 8 ≤ S.R j
  /-- The same lower bound at the next scale, used for the cubes of part (iii). -/
  eight_le_R_succ : 8 ≤ S.R (j + 1)
  /-- For (i): the comparison of the plaquettes of the two backgrounds. -/
  plaquettes_le : 2560 * (Q.Cc * ν) * (S.L : ℝ) ^ 2 ≤ β * S.ε j
  /-- For (ii). -/
  test_le : 10 * Q.Cc * (2 * ν + 2 * Real.exp (-(Q.δ₂ * (S.M₂ * S.R j))) * (Cs * α + 2 * ν)) ≤
    β / 2 * S.ε j
  /-- For (iii). -/
  test_succ_le : 20 * Q.Cc * (Cs * α) * Real.exp (-(Q.δ₂ * (S.M₂ * S.R (j + 1)))) ≤
    β / 4 * S.ε (j + 1)
  /-- For (iv). -/
  transports_lt : 48 * Real.pi * S.L * ν < S.ε j
  /-- For (v): the part of the deviation from the data. -/
  deviation_le : 2 * ((1 + 8 * Q.K₃ * Q.Cc) * ν) ≤ S.ϑ j
  /-- For (v): the part from the boundary of the cubes, `η₁`. -/
  deviation_succ_le : 32 * Q.K₃ * Q.Cc * (Cs * α) *
    Real.exp (-(Q.δ₂ / 2 * (S.M₂ * S.R (j + 1)))) ≤ S.ϑ (j + 1)
  /-- For (vi). -/
  four_mul_ν_le : 4 * ν ≤ δbar

/-- **`eq:preparatory-conditions` gives the conditions of a stage** (Core, the proof of
`prop:preparatory-tests`), with the constant `K_pr = Q.preparatoryConstant L C_s B₃ A₀` and the rate
`½ δ₂`, for `α = 2 B₃ a_⋆` and `ν = A₀ δ'_j`, `h ≤ j < n`, in the regime of the cascade. -/
theorem AdmissibleConstants.IsPreparatorySmall.isPreparatoryStageSmall {a : AdmissibleConstants}
    {S : ParameterSystem} {ĝ : ℕ → ℝ} {P : ROperationParams} {Q : LocalisedBackgroundConstants}
    {Cs B₃ A₀ c : ℝ} {N₀ n j : ℕ} (hL : S.L = L) (hCs : 0 ≤ Cs) (hB₃ : 0 ≤ B₃) (hA₀ : 1 ≤ A₀)
    (hP : a.IsPreparatorySmall S ĝ P (Q.preparatoryConstant L Cs B₃ A₀) (Q.δ₂ / 2) c n)
    (hS : S.IsCascadeRegime a ĝ N₀ n) (hn : n ≤ S.k) (hj : P.oldOrder n ≤ j) (hjn : j < n) :
    Q.IsPreparatoryStageSmall Cs S P.β (B₃ * (2 * P.aStar)) (A₀ * P.δ' j)
      (a.cascadeThreshold S.L ĝ j) j := by
  subst hL
  have hδ' := P.δ'_pos j
  have ha := P.aStar_pos.le
  have hβ := P.β_pos.le
  have hβ' := P.β_le
  have hA₀₀ : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hCc := Q.Cc_nonneg
  have hKC : 0 ≤ Q.K₃ * Q.Cc := mul_nonneg Q.K₃_nonneg hCc
  have hν₀ : 0 < A₀ * P.δ' j := mul_pos (one_pos.trans_le hA₀) hδ'
  have hCL : 0 ≤ Q.Cc * (S.L : ℝ) ^ 2 := by positivity
  have hL₀ : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hε := S.ε_pos j (hjn.le.trans hn)
  have hϑ := S.ϑ_pos j (hjn.le.trans hn)
  have hϑ' := S.ϑ_pos (j + 1) (hjn.trans_le hn)
  -- the bounds of the multiples of `δ'_j` …
  have hδε := (hP.δ'_le j hj hjn.le).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ)
  have hδϑ := (hP.δ'_le j hj hjn.le).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ)
  have hν {x y : ℝ} := LocalisedBackgroundConstants.mul_le_of_preparatoryConstant_mul_le (Q := Q)
    (L := S.L) hCs hB₃ hA₀₀ (x := x) (y := y) hδ'.le
  -- … and of the multiples of `a_⋆`
  have hE (i : ℕ) := (Real.exp_pos (-(Q.δ₂ / 2 * S.M₂ * S.R i))).le
  have hα {i : ℕ} {x y : ℝ} :=
    LocalisedBackgroundConstants.mul_exp_le_of_preparatoryConstant_mul_le (Q := Q) (L := S.L) hCs
      hB₃ hA₀₀ (x := x) (y := y) (hE i) ha
  have hRε {i : ℕ} (hi : j ≤ i) (hin : i ≤ n) := (hP.exp_le i (hj.trans hi) hin).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hβ)
  have hRϑ := (hP.exp_le (j + 1) (by omega) hjn).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ)
  -- the faster rate of (ii) and (iii)
  have hF (i : ℕ) := (Real.exp_pos (-(Q.δ₂ * (S.M₂ * S.R i)))).le
  have hFE (i : ℕ) : Real.exp (-(Q.δ₂ * (S.M₂ * S.R i))) ≤
      Real.exp (-(Q.δ₂ / 2 * S.M₂ * S.R i)) := by
    have := mul_nonneg Q.δ₂_pos.le (by positivity : (0 : ℝ) ≤ S.M₂ * S.R i)
    exact Real.exp_le_exp.2 (by linarith)
  have hF₁ : Real.exp (-(Q.δ₂ * (S.M₂ * S.R j))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Q.δ₂_pos.le (by positivity)))
  have hCCB : 0 ≤ Q.Cc * Cs * B₃ * P.aStar := by positivity
  have hsmall {x : ℝ} (hx : 0 ≤ x) : P.β * x ≤ x / 4 := by
    linarith [mul_le_mul_of_nonneg_right hβ' hx]
  have hK₃ := Q.K₃_nonneg
  refine
    { eight_le_R := hP.eight_le_R j hj hjn.le
      eight_le_R_succ := hP.eight_le_R (j + 1) (by omega) hjn
      plaquettes_le := ?_
      test_le := ?_
      test_succ_le := ?_
      transports_lt := ?_
      deviation_le := ?_
      deviation_succ_le := ?_
      four_mul_ν_le := ?_ }
  · refine le_of_eq_of_le ?_ (hν (x := 2560 * Q.Cc * (S.L : ℝ) ^ 2) (by linarith) hδε)
    ring
  · have h₁ := hν (x := 240 * Q.Cc) (by linarith) hδε
    have h₂ := hα (x := 160) (by linarith) (hRε le_rfl hjn.le)
    have h₃ := mul_le_mul_of_nonneg_left (hFE j) hCCB
    have h₄ := mul_le_mul_of_nonneg_left hF₁ (mul_nonneg hCc hν₀.le)
    linarith
  · have h₂ := hα (x := 160) (by linarith) (hRε (Nat.le_succ j) hjn)
    have h₃ := mul_le_mul_of_nonneg_left (hFE (j + 1)) hCCB
    linarith
  · have h₁ := hν (x := 160 * S.L) (by linarith) (hδε.trans (hsmall hε.le))
    have h₂ : 48 * Real.pi * S.L * (A₀ * P.δ' j) ≤ 160 * S.L * (A₀ * P.δ' j) := by
      have := Real.pi_lt_d2
      gcongr
      linarith
    linarith
  · refine le_of_eq_of_le ?_ ((hν (x := 2 * (1 + 8 * Q.K₃ * Q.Cc)) (by linarith) hδϑ).trans
      ((hsmall hϑ.le).trans (by linarith)))
    ring
  · have h₂ := hα (x := 64 * Q.K₃) (by linarith) hRϑ
    rw [← mul_assoc (Q.δ₂ / 2)]
    refine le_of_eq_of_le ?_ (h₂.trans ((hsmall hϑ'.le).trans (by linarith)))
    ring
  · have h₁ := hν (x := 4) (by linarith) (hδε.trans (hsmall hε.le))
    linarith [hS.ε_le j hjn.le]

end CoreLean.WilsonLoop
