module

public import CoreLean.WilsonLoop.Core.StepFunctional

/-!
# The moments of the first family of a step — `eq:polarisation-coefficient`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:beta-definition`) defines
the coefficient `β_{n+1}` of the first family of the step `n + 1` as the limit along the chain
`𝔗_∞` of the moments (`eq:polarisation-coefficient`) of the family on the tori `𝕋_m`, formed with
the couplings `g_0, …, g_n` and the coefficients `β_1, …, β_n` of the earlier steps.  This file
defines the moments, for given coefficients of the earlier steps, with the cut-offs of the
construction, and the conditions on the couplings and thresholds of a small step.  The coefficients
are in `Core/StepBeta.lean`.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepCutoff ϑ j`: the cut-off `1[s < ϑ_j]` of the
  fluctuation field of the step `j + 1` of the construction (`|g_j A_j(b)| < ϑ_j`, [WL] after
  `def:construction`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.stepMoment`, `fluctMoment`: the moments
  `β(𝐄^{(n+1)}_m)` and `β(𝐄^{(n+1)}_{fl,m})` on the torus `𝕋_m` of the chain, for given
  coefficients of the earlier steps; `levelStepMoment`, `levelFluctMoment`: the moments of the level
  `j + 1` on the torus `𝕋_m` of the chain for a later step `n + 1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasLimitCoefficients ϑ g β n`: the coefficients
  `β_1, …, β_n` are the limits of the moments of the steps `1, …, n`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsStepRegime γ C ϑ g`: couplings and thresholds small,
  with the condition `e^{-(ϑ/g)²/C} ≤ ϑ` of Core `thm:small-field-step`;
  `exists_isStepRegime`: there are such.

## Implementation notes

* **The cut-offs are pinned** to [WL]'s, and the first family of the step is defined with them:
  `1[s < ϑ_j]` is a cut-off of Core `thm:small-field-step` with the threshold `ε^f = ϑ_j`
  (`isStepCutoff_stepCutoff`), and the family depends on the cut-off only.  The
  construction restricts the fluctuation field of the step
  `j + 1` by `|g_j A_j(b)| < ϑ_j` ([WL], the paragraph after `def:construction`), with the
  threshold `ϑ_j = (A₁/A₀) ε_j` of the tube (`def:tube-parameters`(ii)), and on the torus the
  cut-off `χ^{(k)}(𝕋)` is the product over the bonds of `1[‖A(b)‖ < ϑ_k/g_k]` ([WL], the data of
  the inner integral of `ℓ₀`); this is the sharp cut-off of Core `thm:small-field-step`(vi).  So the
  coefficients are functions of the couplings and of the thresholds `ϑ_j`, which the tube fixes
  ("only the threshold is fixed by the target").  [WL] `lem:infinite-volume`(iv) says that the
  limits depend "on the couplings `g_0, …, g_{n-1}` and on the constants of the construction only";
  through the cut-offs they also depend on `ϑ_0, …, ϑ_n`, numbers of the tube (see the deviation
  in the docstring of `stepBeta`).
* **The units** are those of the step: the moment on `𝕋_m` is the moment of the unit lattice of
  `T^{(n+1)}` (`polarisationBeta`), as in `zeroCouplingMoment`.

## References

* [WL] `def:construction` and the paragraph after it, `def:tube-parameters`,
  `eq:beta-definition`, `eq:polarisation-coefficient`, `eq:beta-split`, `lem:infinite-volume`,
  `prop:construction-admissible`.
* Core `thm:small-field-step`, `def:polarisation`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

/-! ### The cut-offs of the construction -/

/-- **The cut-off of the fluctuation field of the step `j + 1`** of the construction, `1[s < ϑ_j]`
read at `s = g_j ‖A_j(b)‖` ([WL], after `def:construction`: "the fluctuation field `A_j` of the
step `j + 1` is restricted by `|g_j A_j(b)| < ϑ_j`"; on the torus, the cut-off `χ^{(k)}(𝕋)` of the
inner integral of `ℓ₀`, the product of `1[‖A(b)‖ < ϑ_k/g_k]`), with the threshold
`ϑ_j = (A₁/A₀) ε_j = A₁ ĝ_j (log ĝ_j⁻²)^{p₀}` of the tube (`def:tube-parameters`(ii)); the sharp
cut-off of Core `thm:small-field-step`(vi).

It is a cut-off of Core `thm:small-field-step` with the threshold `ε^f = ϑ_j`
(`isStepCutoff_stepCutoff`), and the first family of the step, which depends on the cut-off only,
is defined at that threshold.  The number `max {5/3 ϑ_j, π C₁₂ ε_j}` of [WL] (the proof of Core
`thm:step-density`) is the threshold of the other estimates of the step; that the sharp cut-off is
also a cut-off of that threshold, which needs `π C₁₂ A₀/A₁ < 2` (`isStepCutoff_stepCutoff_of_le`),
is a check on [WL]'s use of Core `thm:step-density`, not a condition of the definition. -/
def stepCutoff (ϑ : ℕ → ℝ) (j : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Iio (ϑ j)) 1

/-- The cut-off of the construction is a cut-off of `thm:small-field-step` with the threshold
`ϑ_j > 0`. -/
theorem isStepCutoff_stepCutoff {ϑ : ℕ → ℝ} {j : ℕ} (hϑ : 0 < ϑ j) :
    IsStepCutoff (stepCutoff ϑ j) (ϑ j) :=
  isStepCutoff_indicator hϑ

/-- The cut-off of the construction is a cut-off of `thm:small-field-step` of every threshold
`t ∈ [ϑ_j, 2ϑ_j)` (`isStepCutoff_indicator_of_le`), in particular of `ε^f` when
`ϑ_j ≤ ε^f < 2ϑ_j`. -/
theorem isStepCutoff_stepCutoff_of_le {ϑ : ℕ → ℝ} {j : ℕ} {t : ℝ} (hϑt : ϑ j ≤ t)
    (ht : t < 2 * ϑ j) : IsStepCutoff (stepCutoff ϑ j) t :=
  isStepCutoff_indicator_of_le hϑt ht

/-! ### The moments -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (ϑ g : ℕ → ℝ)

/-- **The moment `β(𝐄^{(n+1)}_m)`** ([WL] `eq:polarisation-coefficient`) of the first family of
the step `n + 1` on the torus `𝕋_m` of the chain: the moment of the step functional
(`stepFunctional`) with the couplings `g`, the coefficients `β` of the earlier steps and the
cut-offs of the construction at the thresholds `ϑ`. -/
def stepMoment (β : ℕ → ℝ) (n m : ℕ) : ℝ :=
  polarisationBeta (d := 2) (P.stepFunctional g β (stepCutoff ϑ) n m)

/-- **The moment `β(𝐄^{(n+1)}_{fl,m})`** of the family of the fluctuation integral proper ([WL]
`eq:beta-split`): the moment of the fluctuation part of the step functional
(`fluctFunctional`). -/
def fluctMoment (β : ℕ → ℝ) (n m : ℕ) : ℝ :=
  polarisationBeta (d := 2) (P.fluctFunctional g β (stepCutoff ϑ) n m)

/-- **The moment `β(𝐄^{(j+1)})` of the first family of the step `j + 1` on the torus `𝕋_m` of the
chain for the step `n + 1`** ([WL] `eq:polarisation-coefficient`), in the units of `a_{j+1}`, with
the cut-offs of the construction at the thresholds `ϑ`.  At the last level it is `stepMoment`. -/
def levelStepMoment (β : ℕ → ℝ) (n m : ℕ) (j : Fin (n + 1)) : ℝ :=
  polarisationBeta (d := 2) (P.levelStepFunctional g β (stepCutoff ϑ) n m j)

/-- **The moment `β(𝐄^{(j+1)}_fl)` on the torus `𝕋_m` of the chain for the step `n + 1`** ([WL]
`eq:beta-split`), as `levelStepMoment`.  At the last level it is `fluctMoment`. -/
def levelFluctMoment (β : ℕ → ℝ) (n m : ℕ) (j : Fin (n + 1)) : ℝ :=
  polarisationBeta (d := 2) (P.levelFluctFunctional g β (stepCutoff ϑ) n m j)

/-- At the last level the moment is that of the step `n + 1`, `β(𝐄^{(n+1)}_m)`. -/
@[simp]
theorem levelStepMoment_last (β : ℕ → ℝ) (n m : ℕ) :
    P.levelStepMoment ϑ g β n m (Fin.last n) = P.stepMoment ϑ g β n m :=
  rfl

/-- At the last level the moment is that of the step `n + 1`, `β(𝐄^{(n+1)}_{fl,m})`. -/
@[simp]
theorem levelFluctMoment_last (β : ℕ → ℝ) (n m : ℕ) :
    P.levelFluctMoment ϑ g β n m (Fin.last n) = P.fluctMoment ϑ g β n m :=
  rfl

/-- **The coefficients `β_1, …, β_n` are the limits of the moments of the first families of the
steps `1, …, n`** ([WL] `eq:beta-definition`): `β_{i+1} = lim_m β(𝐄^{(i+1)}_m)` for `i < n`, the
moments being formed with the same coefficients (`stepMoment`).  It is the condition on the
coefficients of the counterterms in the step `n + 1`, which in infinite volume are the reference
coefficients of Core `def:reference-coefficient`. -/
def HasLimitCoefficients (β : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, Tendsto (P.stepMoment ϑ g β i) atTop (𝓝 (β (i + 1)))

variable {P ϑ g} in
/-- The condition on the coefficients of a step contains that of every earlier step. -/
theorem HasLimitCoefficients.mono {β : ℕ → ℝ} {i n : ℕ} (h : P.HasLimitCoefficients ϑ g β n)
    (hi : i ≤ n) : P.HasLimitCoefficients ϑ g β i :=
  fun k hk ↦ h k (hk.trans_le hi)

/-! ### Small couplings and thresholds -/

/-- **Couplings and thresholds of a small step**: `0 < g_j ≤ γ`, `0 < ϑ_j ≤ γ` and
`e^{-(ϑ_j/g_j)²/C} ≤ ϑ_j` at every step, the conditions of Core `thm:small-field-step` on the
coupling and on the threshold `ε^f` of the fluctuation (`ε^f` small, and
`e^{-(ε^f/g)²/C₁₁} ≤ ε^f`) at `ε^f = ϑ_j`, the threshold at which the first family of the step is
defined (`stepCutoff`).  The couplings and thresholds of a tube satisfy them for small `γ` ([WL]
`prop:construction-admissible`, `ϑ_j/g_j ≥ ρ^{-1/2} A₁ (log g_j⁻²)^{p₀}`). -/
structure IsStepRegime (γ C : ℝ) (ϑ g : ℕ → ℝ) : Prop where
  /-- The couplings are positive. -/
  g_pos : ∀ j, 0 < g j
  /-- The couplings are at most `γ`. -/
  g_le : ∀ j, g j ≤ γ
  /-- The thresholds are positive. -/
  ϑ_pos : ∀ j, 0 < ϑ j
  /-- The thresholds are at most `γ`. -/
  ϑ_le : ∀ j, ϑ j ≤ γ
  /-- `e^{-(ϑ_j/g_j)²/C} ≤ ϑ_j`: the cut-off removes little of the Gaussian measure. -/
  exp_le : ∀ j, Real.exp (-(ϑ j / g j) ^ 2 / C) ≤ ϑ j

/-- **There are couplings and thresholds of a small step** for every `γ > 0` and `C > 0`: constant
ones, with `ϑ = min γ 1 / 2` and `g` small. -/
theorem exists_isStepRegime {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ϑ g : ℕ → ℝ, IsStepRegime γ C ϑ g := by
  set t := min γ 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htγ : t ≤ γ := by rw [ht]; linarith [min_le_left γ 1, min_le_right γ 1]
  -- as `s → 0⁺`, `e^{-(t/s)²/C} → 0`
  have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-(t / s) ^ 2 / C)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ t / s) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop ht0).congr fun s ↦ by rw [div_eq_mul_inv]
    have h2 : Tendsto (fun s : ℝ ↦ -(t / s) ^ 2 / C) (𝓝[>] 0) atBot := by
      simp_rw [neg_div]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).comp h1 |>.atTop_div_const hC)
    exact Real.tendsto_exp_atBot.comp h2
  have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc 0 γ := Ioc_mem_nhdsGT hγ
  obtain ⟨s, hs, hst⟩ := (hI.and ((tendsto_order.1 hlim).2 t ht0)).exists
  exact ⟨fun _ ↦ t, fun _ ↦ s,
    ⟨fun _ ↦ hs.1, fun _ ↦ hs.2, fun _ ↦ ht0, fun _ ↦ htγ, fun _ ↦ hst.le⟩⟩

/-- `IsStepRegime` is monotone in `γ`. -/
theorem IsStepRegime.mono {γ γ' C : ℝ} {ϑ g : ℕ → ℝ} (h : IsStepRegime γ C ϑ g) (hγ : γ ≤ γ') :
    IsStepRegime γ' C ϑ g :=
  ⟨h.g_pos, fun j ↦ (h.g_le j).trans hγ, h.ϑ_pos, fun j ↦ (h.ϑ_le j).trans hγ, h.exp_le⟩

/-- In a small step, the cut-off of the construction at the step `j + 1` is a cut-off of
`thm:small-field-step` with the threshold `ϑ_j` (`isStepCutoff_stepCutoff`). -/
theorem IsStepRegime.isStepCutoff {γ C : ℝ} {ϑ g : ℕ → ℝ} (h : IsStepRegime γ C ϑ g) (j : ℕ) :
    IsStepCutoff (stepCutoff ϑ j) (ϑ j) :=
  isStepCutoff_stepCutoff (h.ϑ_pos j)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
