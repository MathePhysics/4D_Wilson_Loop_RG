module

public import CoreLean.WilsonLoop.Core.StepBoxTests
public import CoreLean.WilsonLoop.Core.HistoryFactor
public import CoreLean.WilsonLoop.Core.StepTermMonotone
public import CoreLean.WilsonLoop.Core.TermQuotient

/-!
# The factor which the step carries — [WL] `eq:carried-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`) forms
the numerator `N_k` of `eq:numerator-integral` by the operations of the construction of the Core
from `N₀ = W_𝒞 ϱ₀`, and "the point of the construction is the form of `N_k`, which is that of `ϱ_k`
with one more factor in each term" (`def:dressed-loop`: `N_k = Σ χ_k(Ω_k) 𝐓_k[𝒲_k exp A_k]`).
This file shows how each operation carries such a factor:

* the step `T` (Core `lem:step-term`): the new terms of a term with the factor `W` are the new
  terms of the term times the factor `⟨F⟩` which the step carries, the quotient of the two new
  terms ([WL] `prop:step-identity`, `eq:carried-step`: "the inner integral with the factor `F`
  equals `𝖨⟨F⟩`"; `Density.step_mulIntegrand`);
* the factor `F_{n+1}` of Core `thm:step-density` commutes with the factor
  (`Density.mulIntegrand_mulFactor`, `Core/HistoryFactor.lean`);
* the `𝐑`-operation (Core `def:r-operation`) carries it to a mean of the factor over the old fields
  integrated out (`Density.rCoreMeanFactorOn`, `Core/RIntegratedFactor.lean`).

It also chooses the step data of the construction for a density, when there are any
(`Density.constructionStepData`, `Density.stepOpt`), so that the operations can be iterated.

## Main definitions

* `Density.empty`, `Density.constructionStepData`, `Density.stepOpt`: the density without terms,
  the step data of the construction chosen for a density, and the step with optional data.
* `Density.stepFactor`, `Density.stepOptFactor`: the factor which the step carries to the new
  terms ([WL] `eq:carried-step`).
* `Density.StepData.FactorHyp`: the clauses of the hypotheses of `lem:step-term` with which the
  step carries a bounded factor (`CoreTerm.StepFactorHyp`, `Core/DensityStep.lean`) at every term;
  they do not ask the regularity of the data, and hold at the order `0`.

## Main statements

* `DensityTerm.ComponentForm.IsStepGaugeInvariant.mulIntegrand`: the invariance of `Φ W` of the
  step identity follows from those of `Φ` and of `W` ([WL], the proof of `prop:step-identity`).
* `CoreTerm.StepFactorHyp.norm_newStepIntegrandMul_le`, `Density.norm_stepFactor_le`: **[WL]
  `prop:step-identity`, `|𝖨⟨F⟩| ≤ sup |F| · 𝖨`**: the new term of a positive term with a factor
  `‖W‖ ≤ B` is at most `B` times the new term of the term, and the factor which the step carries
  is bounded by `B` (`HistoryTests.StepIdentitySetting.norm_stepTermIntegrand_mul_le`,
  `Core/StepTermMonotone.lean`).
* `CoreTerm.StepFactorHyp.newStepIntegrandMul_eq_zero`: the new terms of a positive term with a
  bounded factor vanish where those of the term do ([WL], the proof of `prop:step-identity`: "the
  inner integral is positive").
* `CoreTerm.newStepTerm_mulIntegrand`, `Density.step_mulIntegrand`: **[WL] `eq:carried-step`**,
  `T(W ϱ) = ⟨F⟩ Tϱ` term by term.
* `Density.complexIntegral`: the integral of a function against the complex measure of a density
  ([WL] `eq:numerator-integral`).
* `Density.forall_term_stepOpt`, `Density.forall_stepOpt`: a property of the terms of the step holds
  for the step with optional data.
* `Density.hasBoxTests_term_stepOpt`: the terms of the step with optional data carry the tests of
  `lem:box-tests` (`CoreTerm.hasBoxTests_newStepTerm`, `Core/StepBoxTests.lean`).

## Implementation notes

* **The quotient.**  `ExpansionTerm.divIntegrand` (`Core/TermQuotient.lean`) is `F/F_ℓ`, which is
  `0` where `F_ℓ` vanishes (`div_zero`); on the support of the term the integrand times the quotient
  is `F` (`integrand_mul_divIntegrand`), and off it `F` vanishes as well for the new terms of a step
  (`newStepIntegrandMul_eq_zero`).
* **The premise of `lem:box-tests`.**  The new test function `χ_n(Ω'_n)` of a part of `𝐑` tests
  every cube of `𝗌_n` in a component `X` of the first class, and those outside `X^{∼-6}` in one of
  the second class; the cubes of `X \ (Ω_n ∪ X^{∼-6})` are tested by no factor of the integrand of
  a general term.  The Core gets these factors from `ζ(Ω^c_n)` in the integrand of a term of a fresh
  density, which `CoreTerm.HasBoxTests` names and `hasBoxTests_newStepTerm` provides
  (`Core/StepBoxTests.lean`); `F` keeps it.
* **The step data.**  `Density.constructionStepData` takes step data of the construction
  (`Density.StepData.IsConstruction`) with the given numbers `O` and `K_m`, chosen by
  `Classical.choose`, and `none` if there are none; the step without data is the density without
  terms.  That data exist along the run of the construction is
  `ParameterConstants.TubeSetting.exists_isConstruction_historyDensity`
  (`Proof/HistoryDensity.lean`).

## References

* [WL] `sec:two-integrals`, `eq:numerator-integral`, `def:dressed-loop`, `prop:step-identity`,
  `eq:carried-step`.
* Core `lem:step-term`, `thm:step-density`, `def:r-operation`; Supplement
  `S-prop:ensemble-operation`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The invariance of the step with a factor -/

namespace DensityTerm.ComponentForm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {f : t.ComponentForm} {c : DensityConstants C G} {hk : n < C.k}
  {W : t.Field → ℂ} (hW : Measurable W)

/-- **The invariance of `Φ W`** ([WL], the proof of `prop:step-identity`: "We show that
`𝒲_k(V_k^u) = 𝒲_k(V_k)` for these `u`"): if `Φ` is invariant on almost every fibre under the gauge
transformations of the step, and so is the factor `W` read at the fibre point, then so is the
reduced integrand of the term with the factor (`fibreReducedIntegrand_mulIntegrand`). -/
theorem IsStepGaugeInvariant.mulIntegrand (hf : f.IsStepGaugeInvariant c hk)
    (hWu : ∀ᵐ φ ∂f.componentMeasure, t.label.IsStepGaugeInvariant hk (f.rest φ)
      fun V ↦ W (f.fibrePoint φ (GField.restrict t.haarBonds V))) :
    (f.mulIntegrand W hW).IsStepGaugeInvariant c hk := by
  refine (hf.and hWu).mono fun φ hφ ↦ ?_
  have h := hφ.1.comp₂ hφ.2 (· * ·)
  rwa [← funext (f.fibreReducedIntegrand_mulIntegrand W hW c φ)] at h

variable (f) in
/-- **The reduced integrand at fixed fields of the components is nonnegative** for a positive term:
the densities of the components are, and so is `Φ` (`CoreTerm.reducedIntegrand_nonneg`). -/
theorem fibreReducedIntegrand_nonneg (ht : t.IsPositive) (φ : f.Fields)
    (V : GField G (C.cellNum n)) : 0 ≤ f.fibreReducedIntegrand c φ V := by
  rw [fibreReducedIntegrand, NNReal.smul_def]
  exact smul_nonneg NNReal.zero_le_coe (CoreTerm.reducedIntegrand_nonneg ht _)

end DensityTerm.ComponentForm

/-! ### The step of a term with a factor -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {t' : ℝ≥0∞} {W : t.Field → ℂ} (hW : Measurable W)

/-- **[WL] `prop:step-identity`: the new term of a positive term with a bounded factor is bounded by
the new term of the term times the bound of the factor** ("The inner integral is positive, being
the exponential of the sum of Core, `eq:inner-background`, and by the definition of the expectation
the inner integral with the factor `F` equals `𝖨⟨F⟩`", so that `|𝖨⟨F⟩| ≤ sup |F| · 𝖨`): under the
hypotheses with which the step carries a factor (`StepFactorHyp`), for a factor with `‖W‖ ≤ B`,
the integrand of the new term of the term with the factor is at most `B` times that of the new
term, in norm (`StepIdentitySetting.norm_stepTermIntegrand_mul_le` at the fibre, `Φ` being
nonnegative, `reducedIntegrand_nonneg`, bounded and Borel). -/
theorem StepFactorHyp.norm_newStepIntegrandMul_le (h : t.StepFactorHyp c T)
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) {B : ℝ} (hWb : ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
    (y : t.stepTermField c f T Ω R Λ) :
    ‖t.newStepIntegrandMul c f T hT Ω R t' Λ W y‖ ≤
      B * ‖(t.newStepTerm c f T hT Ω R t' Λ).integrand y‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hWb (t.stepTermBase c f T Ω R Λ y))
  unfold newStepIntegrandMul
  split_ifs
  · have e : (t.newStepTerm c f T hT Ω R t' Λ).integrand y =
        t.stepTermIntegrand c f T hT Ω R t' Λ y := by
      exact (integrand_newStepTerm t c f T hT Ω R t' Λ y).trans
        (ite_eq_left (h.measurable hT Ω R Λ))
    rw [e]
    exact StepIdentitySetting.norm_stepTermIntegrand_mul_le h.ϑ_le
      (f.fibreReducedIntegrand_nonneg ht _) (f.measurable_fibreReducedIntegrand_right c _)
      (f.exists_norm_fibreReducedIntegrand_le h.bounded _) fun _ ↦ hWb _
  · rw [norm_zero]
    exact mul_nonneg hB (norm_nonneg _)

/-- **The new terms of a positive term with a bounded factor vanish where those of the term do**
([WL], the proof of `prop:step-identity`; `StepFactorHyp.norm_newStepIntegrandMul_le`): under the
hypotheses with which the step carries a factor, at a field of a new term at which its integrand
vanishes, the integrand of the new term of the term with the factor vanishes. -/
theorem StepFactorHyp.newStepIntegrandMul_eq_zero (h : t.StepFactorHyp c T)
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx)
    {y : t.stepTermField c f T Ω R Λ}
    (hy : (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0) :
    t.newStepIntegrandMul c f T hT Ω R t' Λ W y = 0 := by
  obtain ⟨B, hB⟩ := hWb
  exact norm_le_zero_iff.1 ((h.norm_newStepIntegrandMul_le hT ht hB Ω R Λ y).trans_eq
    (by rw [hy, norm_zero, mul_zero]))

variable (t c f T)

/-- **The new term of the term with a factor is the new term with the integrand
`newStepIntegrandMul`**: every other component of the new term reads the fields, the label, the
state and the component form of the term, which the factor leaves as they are. -/
theorem newStepTerm_mulIntegrand_eq_withIntegrand (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    (t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ =
      (t.newStepTerm c f T hT Ω R t' Λ).withIntegrand (t.newStepIntegrandMul c f T hT Ω R t' Λ W)
        (t.measurable_newStepIntegrandMul c f T hT Ω R t' Λ W) := by
  set u := (t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ
  have e : u = t.stepTermOfIntegrand c f T hT Ω R Λ u.integrand u.measurable_integrand u.weight
    u.measurable_weight := rfl
  rw [e]
  exact t.stepTermOfIntegrand_congr c f T hT Ω R Λ _ _
    (funext (t.integrand_newStepTerm_mulIntegrand c f T hT Ω R t' Λ W hW)) _ _

variable {t c f T} in
/-- **[WL] `eq:carried-step` on a term: the new term of the term with the factor `W` is the new
term times the factor `⟨F⟩` which the step carries** (`ExpansionTerm.divIntegrand`, the quotient
of the two new terms), for a positive term with a bounded factor under the hypotheses with which
the step carries a factor (`StepFactorHyp.newStepIntegrandMul_eq_zero`). -/
theorem newStepTerm_mulIntegrand {t' : ℝ≥0∞} (h : t.StepFactorHyp c T)
    (hT : T.HasReferenceFamilies) (ht : t.IsPositive) (hWb : ∃ B, ∀ x, ‖W x‖ ≤ B)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    (t.mulIntegrand W hW).newStepTerm c (f.mulIntegrand W hW) T hT Ω R t' Λ =
      (t.newStepTerm c f T hT Ω R t' Λ).mulIntegrand
        ((t.newStepTerm c f T hT Ω R t' Λ).divIntegrand
          (t.newStepIntegrandMul c f T hT Ω R t' Λ W))
        (ExpansionTerm.measurable_divIntegrand (t.measurable_newStepIntegrandMul ..)) :=
  (t.newStepTerm_mulIntegrand_eq_withIntegrand c f T hW hT Ω R t' Λ).trans
    ((t.newStepTerm c f T hT Ω R t' Λ).withIntegrand_congr _ _ (funext fun _ ↦
      (ExpansionTerm.integrand_mul_divIntegrand_eq
        (fun _ hy ↦ h.newStepIntegrandMul_eq_zero hT ht hWb Ω R Λ hy) _).symm))

end CoreTerm

/-! ### The step with the data of the construction -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N}

/-- **The density without terms** of the order `n`, with the couplings `D`: its measure is `0`. -/
def empty (n : ℕ) (D : DensityCouplings N C) : Density C G n where
  Index := Empty
  term := Empty.elim
  couplings := D

@[simp]
theorem index_empty (n : ℕ) (D : DensityCouplings N C) : (empty (G := G) n D).Index = Empty :=
  rfl

@[simp]
theorem couplings_empty (n : ℕ) (D : DensityCouplings N C) :
    (empty (G := G) n D).couplings = D :=
  rfl

instance (n : ℕ) (D : DensityCouplings N C) : IsEmpty (empty (G := G) n D).Index :=
  inferInstanceAs (IsEmpty Empty)

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} (ϱ : Density C G n)
  (c : DensityConstants C G) (hk : n < C.k) (O : OldTestsConstants) (Km : ℝ≥0∞) (δ : ℕ → ℝ)
  (form : ∀ i, (ϱ.term i).ComponentForm)

open Classical in
/-- **The step data of the construction chosen for a density** (Core, `lem:step-term`; [WL]
`def:construction`): step data with the numbers `O` of `lem:old-tests` and the factor `K_m` of the
second threshold, the coupling `g_n`, the supports `Label.stepSupport`, `ε̂ = max {ε_n, δ̄_n}` and
the given component forms (`StepData.IsConstruction`), if there are any
(`StepData.exists_isConstruction` gives them under the Core's hypotheses), and none otherwise.  The
measure of the step does not depend on the choice (`StepData.Hyp.toMeasure_step`). -/
def constructionStepData : Option (ϱ.StepData c hk) :=
  if h : ∃ σ : ϱ.StepData c hk, σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ form then some h.choose
  else none

variable {ϱ c hk O Km δ form} in
/-- **The chosen step data are of the construction, with the given `O` and `K_m`**, whenever there
are any. -/
theorem constructionStepData_eq_some
    (h : ∃ σ : ϱ.StepData c hk, σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ form) :
    ∃ σ : ϱ.StepData c hk, (σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ form) ∧
      ϱ.constructionStepData c hk O Km δ form = some σ :=
  ⟨h.choose, h.choose_spec, by simp [constructionStepData, h]⟩

variable {ϱ c hk O Km δ form} in
/-- **The chosen step data are of the construction, with the given `O` and `K_m`.** -/
theorem isConstruction_of_mem_constructionStepData {σ : ϱ.StepData c hk}
    (h : σ ∈ ϱ.constructionStepData c hk O Km δ form) :
    σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ form := by
  unfold constructionStepData at h
  split_ifs at h with h'
  · exact Option.mem_some_iff.1 h ▸ h'.choose_spec
  · exact absurd h (by simp)

variable {c hk}

/-- **The step with optional step data**: `T ϱ` (`Density.step`) with the data, and the density
without terms if there are none. -/
def stepOpt : Option (ϱ.StepData c hk) → Density C G (n + 1)
  | none => empty (n + 1) ϱ.couplings
  | some σ => ϱ.step σ

@[simp]
theorem stepOpt_some (σ : ϱ.StepData c hk) : ϱ.stepOpt (some σ) = ϱ.step σ :=
  rfl

@[simp]
theorem stepOpt_none : ϱ.stepOpt (c := c) (hk := hk) none = empty (n + 1) ϱ.couplings :=
  rfl

instance : IsEmpty (ϱ.stepOpt (c := c) (hk := hk) none).Index :=
  inferInstanceAs (IsEmpty Empty)

@[simp]
theorem couplings_stepOpt (σ : Option (ϱ.StepData c hk)) :
    (ϱ.stepOpt σ).couplings = ϱ.couplings := by
  cases σ <;> rfl

variable {ϱ} in
/-- **The elimination of optional step data**: a property of the indices of the terms of `T ϱ` holds
for optional step data if it holds for each of the data; without data there are no terms.  For
properties which read the data (`stepOptFactor`, `stepOptComponentForm`); for those of the terms
alone see `forall_term_stepOpt`. -/
theorem forall_stepOpt {p : ∀ o : Option (ϱ.StepData c hk), (ϱ.stepOpt o).Index → Prop}
    {o : Option (ϱ.StepData c hk)} (h : ∀ σ ∈ o, ∀ i, p (some σ) i) (i : (ϱ.stepOpt o).Index) :
    p o i := by
  cases o with
  | none => exact i.elim
  | some σ => exact h σ rfl i

variable {ϱ} in
/-- **A property of terms holds for the terms of `T ϱ` with optional step data** if it holds for
those of the step with each of the data (`forall_stepOpt`). -/
theorem forall_term_stepOpt {p : CoreTerm C G (n + 1) → Prop} {o : Option (ϱ.StepData c hk)}
    (h : ∀ σ ∈ o, ∀ i, p ((ϱ.step σ).term i)) (i : (ϱ.stepOpt o).Index) :
    p ((ϱ.stepOpt o).term i) :=
  forall_stepOpt (p := fun o i ↦ p ((ϱ.stepOpt o).term i)) h i

/-! ### The factor which the step carries -/

variable {ϱ} in
/-- **The hypotheses with which the step carries a bounded factor, at every term**
(`CoreTerm.StepFactorHyp`): the clauses of `StepData.Hyp` which `T(W ϱ) = ⟨F⟩ T ϱ` and
`|⟨F⟩| ≤ sup |F|` use (`StepData.Hyp.factorHyp`). -/
def StepData.FactorHyp (σ : ϱ.StepData c hk) : Prop :=
  ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i)

variable {ϱ} in
/-- The hypotheses of `lem:step-term` contain those with which the step carries a factor. -/
theorem StepData.Hyp.factorHyp {σ : ϱ.StepData c hk} (h : σ.Hyp) : σ.FactorHyp :=
  fun i ↦ (h i).toStepFactorHyp

variable {ϱ} (W : ∀ i, (ϱ.term i).Field → ℂ)

/-- **The factor which the step carries to the new terms** ([WL] `prop:step-identity`,
`eq:carried-step`: the factor `⟨F⟩` of each new term, the inner integral with the carried factor
divided by the inner integral): the quotient of the integrand of the new term of the term with the
factor `W` (`CoreTerm.newStepIntegrandMul`, the integrand of the new term of
`(ϱ.term i).mulIntegrand W`, `CoreTerm.integrand_newStepTerm_mulIntegrand`) by the integrand of the
new term. -/
def stepFactor (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) : ((ϱ.step σ).term p).Field → ℂ :=
  ((ϱ.step σ).term p).divIntegrand
    ((ϱ.term p.1).newStepIntegrandMul c (σ.componentForm p.1) (σ.setting p.1)
      (σ.hasReferenceFamilies p.1) p.2.region p.2.R σ.threshold p.2.newΛ (W p.1))

theorem measurable_stepFactor (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) :
    Measurable (stepFactor W σ p) :=
  ExpansionTerm.measurable_divIntegrand (CoreTerm.measurable_newStepIntegrandMul ..)

/-- **On its support, a new term times the factor of the step is the new term of the term with
the factor** ([WL] `eq:carried-step`; `CoreTerm.integrand_newStepTerm_mulIntegrand`). -/
theorem integrand_mul_stepFactor (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
    {y : ((ϱ.step σ).term p).Field} (hy : ((ϱ.step σ).term p).integrand y ≠ 0) :
    ((ϱ.step σ).term p).integrand y * stepFactor W σ p y =
      (ϱ.term p.1).newStepIntegrandMul c (σ.componentForm p.1) (σ.setting p.1)
        (σ.hasReferenceFamilies p.1) p.2.region p.2.R σ.threshold p.2.newΛ (W p.1) y :=
  ExpansionTerm.integrand_mul_divIntegrand hy

/-- The factor of the step with optional data (none without data). -/
def stepOptFactor :
    (σ : Option (ϱ.StepData c hk)) → (p : (ϱ.stepOpt σ).Index) → ((ϱ.stepOpt σ).term p).Field → ℂ
  | none => fun p ↦ p.elim
  | some σ => stepFactor W σ

theorem measurable_stepOptFactor (σ : Option (ϱ.StepData c hk)) :
    ∀ p, Measurable (stepOptFactor W σ p) :=
  forall_stepOpt (p := fun σ p ↦ Measurable (stepOptFactor W σ p))
    fun σ _ ↦ measurable_stepFactor W σ

@[simp]
theorem stepOptFactor_some (σ : ϱ.StepData c hk) : stepOptFactor W (some σ) = stepFactor W σ :=
  rfl

/-- **The factor which the step carries is bounded by the bound of the factor** ([WL]
`prop:step-identity`: `⟨F⟩` is an expectation, `|⟨F⟩| ≤ sup |F|`), for a positive density under the
hypotheses with which the step carries a factor
(`CoreTerm.StepFactorHyp.norm_newStepIntegrandMul_le`; off the support of the new term the factor
is `0`). -/
theorem norm_stepFactor_le {σ : ϱ.StepData c hk} (h : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {B : ϱ.Index → ℝ} (hWb : ∀ i x, ‖W i x‖ ≤ B i)
    (p : (ϱ.step σ).Index) (y : ((ϱ.step σ).term p).Field) : ‖stepFactor W σ p y‖ ≤ B p.1 :=
  ExpansionTerm.norm_divIntegrand_le
    ((norm_nonneg _).trans (hWb p.1 (CoreTerm.stepTermBase (ϱ.term p.1) c
      (σ.componentForm p.1) (σ.setting p.1) p.2.region p.2.R p.2.newΛ y)))
    ((h p.1).norm_newStepIntegrandMul_le (t' := σ.threshold) (σ.hasReferenceFamilies p.1)
      (hpos p.1) (hWb p.1) p.2.region p.2.R p.2.newΛ y)

/-- **The factor of the step with optional data is bounded by the bound of the factor**, if the
data satisfy the hypotheses with which the step carries a factor (`norm_stepFactor_le`). -/
theorem norm_stepOptFactor_le {o : Option (ϱ.StepData c hk)} (h : ∀ σ ∈ o, σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) {B : ℝ} (hWb : ∀ i x, ‖W i x‖ ≤ B)
    (p : (ϱ.stepOpt o).Index) (y : ((ϱ.stepOpt o).term p).Field) :
    ‖stepOptFactor W o p y‖ ≤ B :=
  forall_stepOpt (p := fun o p ↦ ∀ y, ‖stepOptFactor W o p y‖ ≤ B)
    (fun σ hσ ↦ norm_stepFactor_le W (h σ hσ) hpos (B := fun _ ↦ B) hWb) p y

variable {W} (hW : ∀ i, Measurable (W i))

/-- **[WL] `eq:carried-step`: the step of the density with the factor `W`, with the data of the
density, is the step of the density times the factor `⟨F⟩` which the step carries**
(`CoreTerm.newStepTerm_mulIntegrand` at every term), for a positive density and bounded factors
under the hypotheses with which the step carries a factor. -/
theorem step_mulIntegrand {σ : ϱ.StepData c hk} (h : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) (hWb : ∀ i, ∃ B, ∀ x, ‖W i x‖ ≤ B) :
    (ϱ.mulIntegrand W hW).step (σ.mulIntegrand W hW) =
      (ϱ.step σ).mulIntegrand (stepFactor W σ) (measurable_stepFactor W σ) := by
  simp only [step, mulIntegrand]
  congr 1
  funext p
  exact CoreTerm.newStepTerm_mulIntegrand (hW p.1) (h p.1) (σ.hasReferenceFamilies p.1) (hpos p.1)
    (hWb p.1) p.2.region p.2.R p.2.newΛ

end Density

/-! ### The tests of `lem:box-tests` after the step with optional data -/

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {P : OperationParams}

/-- The factor of a history keeps the tests of `lem:box-tests`. -/
theorem HasBoxTests.mulFactor (h : t.HasBoxTests c P) (a : ℝ) : (t.mulFactor a).HasBoxTests c P :=
  h.mulIntegrand _ _

end CoreTerm

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The terms of the step with optional data carry the tests of `lem:box-tests`**: those of
`T ϱ` (`hasBoxTests_term_step`); the density without terms has none. -/
theorem hasBoxTests_term_stepOpt (σ : Option (ϱ.StepData c hk)) (P : OperationParams)
    (p : (ϱ.stepOpt σ).Index) : ((ϱ.stepOpt σ).term p).HasBoxTests c P :=
  forall_term_stepOpt (p := (·.HasBoxTests c P)) (fun σ _ ↦ hasBoxTests_term_step σ P) p

end Density

/-! ### The complex measure of a density -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  (ϱ : Density C G n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The integral of a function against the complex measure of a density** ([WL]
`eq:numerator-integral`: `∫ N_k(V_k) dV_k`; Core `lem:r-integrals` for complex measures): the sum
over the terms of the integrals `∫ f d𝐓[F]` (`ExpansionTerm.complexIntegral`).  For a positive
density and `f = 1` it is the total mass (`DensityExpansion.toMeasure_apply_univ`); the sum is
`0` if it does not converge. -/
def complexIntegral (f : GField G (C.cellNum n) → E) : E :=
  ∑' i, (ϱ.term i).complexIntegral f

end Density

end WilsonLoop

end CoreLean
