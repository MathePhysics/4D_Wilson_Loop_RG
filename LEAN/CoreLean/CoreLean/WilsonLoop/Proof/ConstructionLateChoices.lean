module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist

/-!
# Choosing the late constants of the Wilson-loop construction

## Main definitions

* `ZeroCouplingSetting.HasEarlyNumbers` records the density and term data at the chosen
  block size, including the decrement bound for the given window.
* `ZeroCouplingSetting.LateBounds`: the bounds which the earlier stages impose on the constants
  chosen late, and `LateBounds.Admits` for constants which satisfy them.
* `ZeroCouplingSetting.IsLateChoice`: the values of the constants chosen before the coupling and of
  the fixed numbers of the run data which do not depend on these bounds.
* `ZeroCouplingSetting.HasLateChoices` asks, for all such bounds, for constants and fixed numbers
  with a relation on them. In the application the relation supplies histories and step samples for
  these very numbers.
* `DensityConstructionConstants.withRadiusFactors` replaces `c_θ` and `c_h`, the two constants of
  the densities which are chosen after `A₀`.
* `ZeroCouplingSetting.IsAdmissibleChoice`: the conditions of the construction on the constants.

## Main result

`ZeroCouplingSetting.HasLateChoices.exists_admits` meets the stage 6 bounds while retaining
the relation. Existence of the joint data is assumed here, as are the earlier estimates.

## Implementation notes

The functions giving the late bounds may depend arbitrarily on `StageFiveConstants`.
We evaluate them before choosing the witnesses, then identify the record read from the
witnesses with the one used in the choice.

The numbers `s` and `M₀` are arguments of `HasLateChoices`, next to `K_m`, and not part of the
choice: they are those of the numbers `b` of the box (`MinimiserConstants.BoxConstants`), which are
chosen with the block size `M_c`, before the bounds. So one `b` serves all choices.

## References

* [WL] `app:constants`, `app:conditions`, `def:construction`, `prop:construction-admissible`,
  `prop:coefficients`.
* Core `sec:constants`, `eq:a-star`, `thm:step-density`.
-/

@[expose] public section

open scoped NNReal

namespace CoreLean.WilsonLoop

/-- **The constants of the densities with other factors `c_θ`, `c_h`** of the radii of rotation and
of the boundary fields. Core `thm:step-density` chooses these two once after `B₀`, `M`, `κ` and
`A₀`, and the others before the constants of `def:admissible`. -/
@[simps]
def DensityConstructionConstants.withRadiusFactors (K : DensityConstructionConstants)
    (cθ ch : ℝ) : DensityConstructionConstants :=
  { K with cθ := cθ, ch := ch }

namespace ZeroCouplingSetting

/-- **The bounds on the constants chosen late** ([WL] `app:conditions`, stages 5 and 6): upper
bounds of `a_⋆` and of the ratio `A₁ / A₀`, and lower bounds of `A₀`, `A₁` and `C^α_0`. -/
structure LateBounds where
  /-- The upper bound of `a_⋆`. -/
  aStar : ℝ
  aStar_pos : 0 < aStar
  /-- The upper bound of `A₁ / A₀`. -/
  ratio : ℝ
  ratio_pos : 0 < ratio
  /-- The lower bound of `A₀`. -/
  A₀ : ℝ
  /-- The lower bound of `A₁`. -/
  A₁ : ℝ
  /-- The lower bound of `C^α_0`. -/
  Cα₀ : ℝ

/-- The constants `C` and the constant `a_⋆` of `p` satisfy the bounds `B` ([WL] `app:conditions`,
stages 5 and 6). -/
structure LateBounds.Admits {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    (B : LateBounds) (C : PreCouplingConstants L)
    (p : FixedNumbers G L) : Prop where
  aStar_le : p.aStar ≤ B.aStar
  A₀_le : B.A₀ ≤ C.A₀
  A₁_le : B.A₁ ≤ C.A₁
  A₁_le_ratio_mul : C.A₁ ≤ B.ratio * C.A₀
  Cα₀_le : B.Cα₀ ≤ C.Cα₀

section

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The values of the late constants and of the fixed numbers which do not depend on the late
bounds** ([WL] `app:constants`): the numbers `K_m`, `s` and `M₀` of the run data are the given ones,
the exponents are `ConstructionExponents.wl`, the allowance for the error in `prop:coefficients` is
`A / 5`, and the block sizes, the softness and the window constant are the given ones. Only the
ordering of the two radius constants is required. A prescribed ratio can be included in the relation
of `HasLateChoices`. -/
structure IsLateChoice (P : ZeroCouplingSetting G L) (Km : ℝ≥0) (s M₀ CW : ℝ) (eMc eM₂ : ℕ)
    (Q : StepConstants) (C : PreCouplingConstants L) (p : FixedNumbers G L) : Prop where
  Km_eq : p.Km = Km
  s_eq : p.s = s
  M₀_eq : p.M₀ = M₀
  exponents_eq : C.toConstructionExponents = .wl
  /-- The one-loop decrement `A = 2 c ln L`. -/
  A_eq : C.A = 2 * G.oneLoopCoefficient * Real.log L
  δ_eq : C.δ = C.A / 5
  m_eq : C.m = P.e
  eM₂_eq : C.eM₂ = eM₂
  κs_eq : C.κs = wlCascadeBeta / 30
  CW_eq : C.CW = CW
  Cα₀_le_Cα₁ : C.Cα₀ ≤ C.Cα₁
  /-- The constants fit the numbers of the results of the Core on a step. -/
  fitsStepConstants : C.FitsStepConstants eMc Q

namespace IsLateChoice

variable {P : ZeroCouplingSetting G L} {Km : ℝ≥0} {s M₀ CW : ℝ} {eMc eM₂ : ℕ} {Q : StepConstants}
  {C : PreCouplingConstants L} {p : FixedNumbers G L}

/-- The exponents satisfy the inequalities of stage 0 of [WL] `app:constants`. -/
theorem isStageZero (h : P.IsLateChoice Km s M₀ CW eMc eM₂ Q C p) :
    C.toConstructionExponents.IsStageZero := by
  rw [h.exponents_eq]
  exact ConstructionExponents.wl_conditions

/-- The allowance for the error in [WL] `prop:coefficients` is positive. -/
theorem δ_pos (h : P.IsLateChoice Km s M₀ CW eMc eM₂ Q C p) : 0 < C.δ := by
  rw [h.δ_eq]
  exact div_pos C.A_pos (by norm_num)

end IsLateChoice

/-- **Joint choice of the late constants and the fixed numbers** ([WL] `app:constants`,
stage 6, and `app:conditions`, stages 5 and 6). For all bounds `B` on the late constants there are
constants `C`, fixed numbers `p` and positive factors `c_θ`, `c_h` with the prescribed values
(`IsLateChoice`) and the bounds, which satisfy `R` on the same witnesses. This assumes the freedom
to make the choices while preserving `R`.

The numbers `s` and `M₀` precede the bounds. In the application they are
`b.smallness (L ^ P.e)` and `b.cutoffScale N (L ^ P.e)` for numbers `b` of the box
(`MinimiserConstants.BoxConstants`) chosen together with `eMc`, and the bound on `a_⋆` is at most
the two bounds of `PreCouplingConstants.eventually_exists_isWLRun` at this `b`.

The factors `c_θ`, `c_h` may depend on `C` (Core, proof of `thm:step-density`: they are chosen once
after `B₀`, `M`, `κ` and `A₀`), as in `exists_isHistoryFrames_tori`. -/
def HasLateChoices (P : ZeroCouplingSetting G L) (Km : ℝ≥0) (s M₀ CW : ℝ)
    (eMc eM₂ : ℕ) (Q : StepConstants)
    (R : PreCouplingConstants L → FixedNumbers G L → ℝ → ℝ → Prop) : Prop :=
  ∀ B : LateBounds, ∃ (C : PreCouplingConstants L) (p : FixedNumbers G L) (cθ ch : ℝ),
    0 < cθ ∧ 0 < ch ∧ P.IsLateChoice Km s M₀ CW eMc eM₂ Q C p ∧ B.Admits C p ∧ R C p cθ ch

/-- **The numbers held fixed when choosing the thresholds and radii** of [WL]
`app:constants`. The rate interval and radius floor are sufficient conditions assumed here
for the estimates of `app:conditions`, stages 3 and 4. The bound on decrements already uses
the given window constant `CW` as in `prop:construction-admissible` and `prop:coefficients`.

The values of Core `thm:small-field-step` are assumed for some `SmallFieldStepNumbers`.
This leaves open their identification with the numbers of the physical steps.

The factors `c_θ` and `c_h` of `K` are not read: they are chosen after `A₀` (`HasLateChoices`). The
fields `lo`, `hi` and `radius` serve the estimates of stages 3 and 4 and are not used below. -/
structure HasEarlyNumbers (P : ZeroCouplingSetting G L) (K : DensityConstructionConstants)
    (T : TermConstants) (CW σ : ℝ) : Prop where
  /-- The density data use the prescribed term constants. -/
  terms : K.terms = T
  /-- The rate is at least the logarithm of the block size. -/
  lo : P.e * Real.log L ≤ K.κ
  /-- An upper bound on the rate in terms of the block exponent. -/
  hi : K.κ ≤ Real.exp (σ * P.e)
  /-- A common lower bound on the two radii at that exponent. -/
  radius : ((L : ℝ) ^ (L ^ (P.e / 2)))⁻¹ ≤ min T.ᾱ₀ T.ᾱ₁
  /-- The values of the regular terms at the chosen block size and rate. -/
  values : ∃ Z : SmallFieldStepNumbers, Z.IsValues L ((L : ℝ) ^ P.e) K.κ T.E₀ T.ᾱ₀ T.ᾱ₁
  /-- The interval for the collection parameter of Core `def:collection`. -/
  theta : K.θ ∈ Set.Ico (1 / 2 : ℝ) 1
  /-- Positivity of all three collection radii. -/
  positive : 0 < K.ρbar.1 ∧ 0 < K.ρbar.2.1 ∧ 0 < K.ρbar.2.2
  /-- The factor in Core `def:reference-coefficient` is nonnegative. -/
  refCoeff : 0 ≤ K.refCoeff
  /-- The decrement bound is the upper tube slope plus the window constant. -/
  bBar : K.bBar = 3 * (2 * G.oneLoopCoefficient * Real.log L) / 2 + CW

/-- **Constants of the construction with the conditions of [WL] `app:conditions`**: the prescribed
values (`IsLateChoice`), a bound `a` on `a_⋆`, the explicit conditions `WLConstantConditions` and
the threshold `Θ` of an estimate. -/
structure IsAdmissibleChoice (P : ZeroCouplingSetting G L) (Θ : WLThresholds) (T : TermConstants)
    (K : DensityConstructionConstants) (Km : ℝ≥0) (s M₀ CW a : ℝ) (eMc eM₂ : ℕ)
    (Q : StepConstants) (C : PreCouplingConstants L) (p : FixedNumbers G L) : Prop
    extends P.IsLateChoice Km s M₀ CW eMc eM₂ Q C p where
  aStar_le : p.aStar ≤ a
  conditions : WLConstantConditions T C eMc Q.O K
  admits : Θ.Admits C eMc Q.O K

/-- **Choose the constants beyond a given threshold and retain the relation on the
chosen witnesses** ([WL] `app:constants`, `app:conditions`). Given the joint choice and early
data, assume the rate, block, radius and two-run bounds of stages 3 and 4. Then the same
`C`, `p`, `c_θ` and `c_h` meet the requested bound on `a_⋆`, the explicit `WLConstantConditions`
and the threshold `Θ`, with `R C p cθ ch` available for `def:construction`. The fixed numbers have
the given `s` and `M₀`, whatever the threshold. -/
theorem HasLateChoices.exists_admits {P : ZeroCouplingSetting G L} {Km : ℝ≥0}
    {s M₀ CW σ : ℝ} {K : DensityConstructionConstants} {T : TermConstants}
    {eMc eM₂ : ℕ} {Q : StepConstants} {R : PreCouplingConstants L → FixedNumbers G L → ℝ → ℝ → Prop}
    (h : P.HasLateChoices Km s M₀ CW eMc eM₂ Q R)
    (hK : P.HasEarlyNumbers K T CW σ) (Θ : WLThresholds) (a : ℝ) (ha : 0 < a)
    (hmin : wlMinRate ≤ K.κ) (hκ : Θ.κ ≤ K.κ) (hm : Θ.m K.κ ≤ P.e)
    (hα : Θ.ᾱ (L ^ P.e) ≤ min T.ᾱ₀ T.ᾱ₁)
    (hsum : Real.exp (-2 * K.κ) * twoRunSum L (min T.ᾱ₀ T.ᾱ₁) ≤ 1 / 2) :
    ∃ (C : PreCouplingConstants L) (p : FixedNumbers G L) (cθ ch : ℝ),
      P.IsAdmissibleChoice Θ T (K.withRadiusFactors cθ ch) Km s M₀ CW a eMc eM₂ Q C p ∧
      R C p cθ ch := by
  -- The late bounds can all be evaluated before choosing C and p.
  let H : StageFiveConstants :=
    { exponents := .wl
      κs := wlCascadeBeta / 30
      O := Q.O
      κ := K.κ
      θ := K.θ
      ρbar := K.ρbar
      m := P.e
      eM₂ := eM₂
      eMc := eMc
      terms := T
      refCoeff := K.refCoeff }
  obtain ⟨C, p, cθ, ch, hcθ, hch, hC, hB, hR⟩ := h
    { aStar := a
      aStar_pos := ha
      ratio := Θ.ratio H
      ratio_pos := Θ.ratio_pos H
      A₀ := Θ.A₀ H
      A₁ := Θ.A₁ H
      Cα₀ := Θ.Cα₀ H }
  have hH : StageFiveConstants.of C eMc Q.O (K.withRadiusFactors cθ ch) = H := by
    simp only [StageFiveConstants.of, DensityConstructionConstants.withRadiusFactors, H,
      hC.exponents_eq, hC.κs_eq, hC.m_eq, hC.eM₂_eq, hK.terms]
  refine ⟨C, p, cθ, ch, { hC with aStar_le := hB.aStar_le, conditions := ?_, admits := ?_ }, hR⟩
  · exact
      { wlMinRate_le_κ := hmin
        exp_mul_twoRunSum_le := hsum
        θ_mem := hK.theta
        ρbar₀_pos := hK.positive.1
        ρbar₁_pos := hK.positive.2.1
        ρbar₂_pos := hK.positive.2.2
        fitsStepConstants := by
          intro Q' hO
          refine ⟨hC.fitsStepConstants.eMc_le, hC.fitsStepConstants.κs_le, ?_, ?_⟩
          · rw [hO]
            exact hC.fitsStepConstants.A₁_le_c₈_mul
          · rw [hO]
            exact hC.fitsStepConstants.A₁_le_C₁₂_mul
        terms_eq := hK.terms
        exists_isSmallFieldStepValues := by
          rw [hC.m_eq]
          exact hK.values
        refCoeff_nonneg := hK.refCoeff
        bBar_eq := by
          rw [FlowConstants.bUpp, hC.A_eq, hC.CW_eq]
          exact hK.bBar
        Cα₀_le_Cα₁ := hC.Cα₀_le_Cα₁
        cθ_pos := hcθ
        ch_pos := hch }
  · exact
      { κ_le := hκ
        m_le := by rwa [hC.m_eq]
        ᾱ_le := by rwa [hC.m_eq, DensityConstructionConstants.withRadiusFactors_terms, hK.terms]
        A₁_le_ratio_mul := by rw [hH]; exact hB.A₁_le_ratio_mul
        A₀_le := by rw [hH]; exact hB.A₀_le
        A₁_le := by rw [hH]; exact hB.A₁_le
        Cα₀_le := by rw [hH]; exact hB.Cα₀_le }

end

end ZeroCouplingSetting

end CoreLean.WilsonLoop
