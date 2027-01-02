module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Order.LeftRightNhds
public import CoreLean.WilsonLoop.Proof.StepRemainder

/-!
# The production constant at small coupling

## Main definitions and statements

* `oldRootedTotal` is the contribution of the old members and occurrences.
* `sizeBoundTotal` is the bracket in the ordinary size bound.
* `add_le_half_of_sizeBoundTotal_le`: smallness of the production bound gives the smallness of
  the totals which `thm:size-bound` assumes.
* `sizeBoundTotal_le_four_mul` bounds the bracket when the total at a new region dominates.
* `productionConstant` is the constant of the production clause.
* `eventually_sizeBoundTotal_le` leaves half of this constant for the operation.
* `ClassParameterConstants.eventually_forall_rho_le`,
  `eventually_forall_div_cutoffRadius_le`: `ρ(g)` and a power saving `C / r(ĝ)` are below any
  `δ > 0` uniformly for all couplings below a small threshold.
* `ClassParameterConstants.eventually_productionBound_le` applies it uniformly
  below a small coupling threshold.

## Implementation notes

The threshold is uniform in all steps with both small parameters bounded by `δ`.
The estimate uses the ratio of consecutive amplitudes and allows `ρ = 0`.

## References

[WL] `eq:rooted-totals`, `eq:size-bound-new`, `eq:size-constant`,
`eq:rho-ratio`, `cor:production-bound`, `prop:collar-count`.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The total `E_o` for old members and occurrences in [WL] `eq:rooted-totals`,
with box count `K`, production constant `CS'` and old sum `E`. -/
def oldRootedTotal (K CS' E ρ : ℝ) : ℝ :=
  Real.exp (1 / 60) * K * E + 6 * K * CS' * ρ

/-- The four contributions in [WL] `eq:size-bound-new`, with `A = Eα`, `B = Eβ`, `O = Eo`. -/
def sizeBoundTotal (ν A B O : ℝ) : ℝ :=
  A + B + 2 / ν * (A + B + O) * O + 2 / ν * (B + O) * A

/-- Counting every polymer as a free root saves the last, nonnegative term in
[WL] `eq:size-bound-new`. Taking `A = Eα + E'α` gives the bracket of `eq:collar-count`
for groups modelled by `StepGroup`, as `DressedLoopForm.IsDressed.exists_sizeBound_collar` proves.
There the collar occurrences are among the links, for activities extended by zero and the reference
data of the term without regions. Exterior tensors, suprema on the domain of each group and the
bounds of the marked activities remain open. -/
theorem le_sizeBoundTotal {ν A B O : ℝ} (hν : 0 ≤ ν) (hA : 0 ≤ A) (hBO : 0 ≤ B + O) :
    A + B + 2 * (A + B + O) / ν * O ≤ sizeBoundTotal ν A B O := by
  rw [sizeBoundTotal, div_mul_eq_mul_div (2 : ℝ) ν (A + B + O)]
  exact le_add_of_nonneg_right (by positivity)

/-- If the right side of [WL] `eq:size-bound` is at most `ν ≤ 1`, then the sum of the totals is at
most `ν / 2`, which is the hypothesis of `thm:size-bound`. -/
theorem add_le_half_of_sizeBoundTotal_le {ν A B O : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hO : 0 ≤ O)
    (h : 6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν A B O ≤ ν) : A + B + O ≤ ν / 2 := by
  have hR : 0 ≤ sizeBoundTotal ν A B O := by unfold sizeBoundTotal; positivity
  have hsmall : 6 * sizeBoundTotal ν A B O ≤ ν ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hν] at h
    have he : 1 ≤ Real.exp (2 * ν) := Real.one_le_exp (by positivity)
    linarith [mul_le_mul_of_nonneg_right he hR]
  -- the linear terms of the bracket bound `A + B`, its quadratic terms bound `O`
  have hAB : A + B ≤ sizeBoundTotal ν A B O := by
    unfold sizeBoundTotal
    linarith [show 0 ≤ 2 / ν * (A + B + O) * O by positivity,
      show 0 ≤ 2 / ν * (B + O) * A by positivity]
  have hOO : 2 * O ^ 2 ≤ ν * sizeBoundTotal ν A B O := calc
    2 * O ^ 2 ≤ 2 * O ^ 2 + (ν * (A + B) + 2 * (A + B) * O + 2 * (B + O) * A) :=
      le_add_of_nonneg_right (by positivity)
    _ = _ := by unfold sizeBoundTotal; field_simp; ring
  have hν2 : ν ^ 2 ≤ ν := by nlinarith
  have hO' : O ≤ ν / 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hsmall hν.le, mul_le_mul_of_nonneg_left hν1 (sq_nonneg ν)]
  linarith

/-- The remark after [WL] `prop:collar-count`: if the total `A' = E'_α` of the polymers at a new
region dominates `A + B + O` and the sum of all the totals is at most `ν / 2`, then the bracket
of `eq:collar-count` is at most `4 E'_α`. -/
theorem sizeBoundTotal_le_four_mul {ν A A' B O : ℝ} (hν : 0 < ν) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hB : 0 ≤ B) (hO : 0 ≤ O) (hsum : A + A' + B + O ≤ ν / 2) (hdom : A + B + O ≤ A') :
    sizeBoundTotal ν (A + A') B O ≤ 4 * A' := by
  have h1 : 2 / ν * (A + A' + B + O) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hν]; linarith
  have h2 : 2 / ν * (B + O) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hν]; linarith
  unfold sizeBoundTotal
  nlinarith [mul_le_mul_of_nonneg_right h1 hO, mul_le_mul_of_nonneg_right h2 (add_nonneg hA hA')]

/-- [WL] `eq:size-constant`. The factor six includes both the subtraction and the
passage from cubes to traversals. -/
def productionConstant (ν β₀ Cα : ℝ) : ℝ :=
  6 * Real.exp (2 * ν) / ν * (1 + β₀) ^ 6 * Cα

/-- Nonnegativity of the constant in [WL] `eq:size-constant`. -/
theorem productionConstant_nonneg {ν Cα : ℝ} (β₀ : ℝ) (hν : 0 ≤ ν) (hα : 0 ≤ Cα) :
    0 ≤ productionConstant ν β₀ Cα := by
  unfold productionConstant
  positivity

/-- [WL] `cor:production-bound` bounds the right side of `eq:size-bound` by
`(3/2) C_{S'} ρ_{k+1}`, leaving `(1/2) C_{S'} ρ_{k+1}` for the operation.
Use any sufficiently small common upper bound `δ` for `ρ` and `ϖ`. Here `K` is the box
count and `E` is the old sum. -/
theorem eventually_sizeBoundTotal_le {ν Cα Cβ CE K : ℝ} (β₀ : ℝ)
    (hν : 0 < ν) (hα : 0 < Cα) (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ρ ρ' ϖ E : ℝ, 0 ≤ ρ → ρ ≤ δ → 0 ≤ ϖ → ϖ ≤ δ →
      0 ≤ E → E ≤ CE * ρ → ρ ≤ (1 + β₀) ^ 6 * ρ' →
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (Cα * ρ) (Cβ * ϖ * E)
        (oldRootedTotal K (productionConstant ν β₀ Cα) E ρ) ≤
      3 / 2 * productionConstant ν β₀ Cα * ρ' := by
  let O := Real.exp (1 / 60) * K * CE + 6 * K * productionConstant ν β₀ Cα
  let B := fun δ : ℝ ↦ Cβ * δ * CE
  let f := fun δ : ℝ ↦ Cα + B δ + 2 / ν * (Cα + B δ + O) * O * δ +
    2 / ν * (B δ + O) * Cα * δ
  have hC := productionConstant_nonneg β₀ hν.le hα.le
  have hO : 0 ≤ O := by unfold O; positivity
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    apply Continuous.continuousWithinAt
    unfold f B
    fun_prop
  have hf0 : f 0 < 3 / 2 * Cα := by
    simp only [f, B, mul_zero, zero_mul, add_zero]
    linarith
  filter_upwards [hf.eventually_lt_const hf0]
    with δ hδ ρ ρ' ϖ E hρ hρδ hϖ hϖδ hE hEρ hratio
  have hδ0 := hρ.trans hρδ
  have hB : 0 ≤ B δ := by unfold B; positivity
  have hβ' : Cβ * ϖ * E ≤ B δ * ρ := by
    unfold B
    rw [mul_assoc (Cβ * δ)]
    gcongr
  have hO' : oldRootedTotal K (productionConstant ν β₀ Cα) E ρ ≤ O * ρ := by
    unfold oldRootedTotal O
    rw [add_mul, mul_assoc (Real.exp _ * K)]
    gcongr
  have hmain : sizeBoundTotal ν (Cα * ρ) (B δ * ρ) (O * ρ) ≤ f δ * ρ := by
    calc
      _ = (Cα + B δ + 2 / ν * (Cα + B δ + O) * O * ρ +
          2 / ν * (B δ + O) * Cα * ρ) * ρ := by unfold sizeBoundTotal; ring
      _ ≤ _ := by unfold f; gcongr
  calc
    _ ≤ 6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (Cα * ρ) (B δ * ρ) (O * ρ) := by
      have : 0 ≤ oldRootedTotal K (productionConstant ν β₀ Cα) E ρ := by
        unfold oldRootedTotal
        positivity
      unfold sizeBoundTotal
      gcongr
    _ ≤ 6 * Real.exp (2 * ν) / ν * (3 / 2 * Cα * ((1 + β₀) ^ 6 * ρ')) := by
      refine mul_le_mul_of_nonneg_left (hmain.trans ?_) (by positivity)
      exact mul_le_mul hδ.le hratio hρ (by positivity)
    _ = _ := by unfold productionConstant; ring

/-- **`ρ(g)` is small uniformly below a threshold**: for every `δ > 0` and all small `γ > 0`,
`ρ(g) ≤ δ` at every coupling `0 < g ≤ γ` ([WL] `eq:class-parameters`). -/
theorem ClassParameterConstants.eventually_forall_rho_le {A₁ p₀ : ℝ}
    (P : ClassParameterConstants A₁ p₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ g, 0 < g → g ≤ γ → P.rho g ≤ δ :=
  eventually_nhdsGT_forall_le.2 (P.tendsto_rho.eventually_le_const hδ)

/-- **A power saving `C / r(ĝ)` is small uniformly below a threshold**: for every `δ > 0` and all
small `γ > 0`, `C / (A₁ (log ĝ⁻²)^p) ≤ δ` at every coupling `0 < ĝ ≤ γ`, as `r(ĝ) → ∞`. This is the
form of the bound of `ϖ_k` by a negative power of `log ĝ_k⁻²` ([WL] `eq:expansion-condition`). -/
theorem eventually_forall_div_cutoffRadius_le {A₁ p : ℝ} (C : ℝ) (hA₁ : 0 < A₁) (hp : 0 < p)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ g, 0 < g → g ≤ γ → C / cutoffRadius A₁ p g ≤ δ :=
  eventually_nhdsGT_forall_le.2 <|
    (tendsto_const_nhds.div_atTop (tendsto_cutoffRadius_atTop hA₁ hp)).eventually_le_const hδ

/-- [WL] `cor:production-bound` uniformly for `g, ĝ ≤ γq`. The power saving for
`ϖ` from `eq:expansion-condition` is written as a bound by `Cϖ / (log ĝ⁻²)^p`.
The next amplitude `ρ'` enters only through `eq:rho-ratio`. -/
theorem ClassParameterConstants.eventually_productionBound_le {A₁ p₀ : ℝ}
    (P : ClassParameterConstants A₁ p₀) {ν Cα Cβ CE K p : ℝ} (β₀ Cϖ : ℝ)
    (hν : 0 < ν) (hα : 0 < Cα) (hβ : 0 ≤ Cβ) (hCE : 0 ≤ CE) (hK : 0 ≤ K)
    (hp : 0 < p) :
    ∀ᶠ γq in 𝓝[>] (0 : ℝ), ∀ g ĝ ρ' ϖ E : ℝ, 0 < g → g ≤ γq → 0 < ĝ → ĝ ≤ γq →
      0 ≤ ϖ → ϖ ≤ Cϖ / cutoffRadius 1 p ĝ → 0 ≤ E → E ≤ CE * P.rho g →
      P.rho g ≤ (1 + β₀) ^ 6 * ρ' →
      6 * Real.exp (2 * ν) / ν * sizeBoundTotal ν (Cα * P.rho g) (Cβ * ϖ * E)
        (oldRootedTotal K (productionConstant ν β₀ Cα) E (P.rho g)) ≤
      3 / 2 * productionConstant ν β₀ Cα * ρ' := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsmall⟩ := (hpos.and (eventually_sizeBoundTotal_le β₀ hν hα hβ hCE hK)).exists
  filter_upwards [P.eventually_forall_rho_le hδ,
    eventually_forall_div_cutoffRadius_le Cϖ one_pos hp hδ]
    with γq hρ hw' g ĝ ρ' ϖ E hg hgq hĝ hĝq hϖ hϖ' hE hE' hratio
  exact hsmall _ _ _ _ (P.rho_nonneg _) (hρ g hg hgq) hϖ (hϖ'.trans (hw' ĝ hĝ hĝq))
    hE hE' hratio

end CoreLean.WilsonLoop
