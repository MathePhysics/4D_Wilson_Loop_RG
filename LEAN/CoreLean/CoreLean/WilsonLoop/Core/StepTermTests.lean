module

public import CoreLean.WilsonLoop.Core.InnerFieldHistory
/-!
# The tests of the step in the measure of a new term — `def:density`(iv), `lem:step-term`

The new term `T^{(n+1)}` of a region `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the step (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`, `def:step-operation`) is the operation
`𝐓_{n+1}` applied to `χ_{n+1}(Ω_{n+1}) e^{𝒩 − E + E₀}`.  Its measure carries the factors of the
operation which are tests: the indicator `𝟏_{W ∈ 𝒲}` of the domain `𝒲` of `thm:step-identity`,
the factor `𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` at the outer variable, and the
restriction to the domain of the outer variable.  The proof of `lem:step-term` ("The history")
reads them as factors of the measure: "let now the fields of the new label be such that the factors
of the operation do not vanish".  In this library they are the weight of the new term
(`CoreTerm.weight`, a factor of the density of its measures `τ_X`), so
that the last sentence of `def:density`(iv) is asked only where they do not vanish
(`CoreTerm.IsDensityTerm.ae_history`).  This file defines them at a fibre.

## Main definitions

* `HistoryTests.BoundaryChangeStep.regionOuterTest`: the tests of a region at the outer variable,
  `𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` and the indicator of the domain at the outer
  field: the factor `regionOuterFactor` without the Jacobian `|det DΨ_{n+1}|`.
* `HistoryTests.StepIdentitySetting.stepTermTest`: the tests of the step of the new term at a
  fibre `(W, V^{out}_n)` and an outer variable `A'^{out}`: `𝟏_{W ∈ 𝒲} 𝟏_{𝒜'_out}` times
  `regionOuterTest`.

## Main statements

* `HistoryTests.BoundaryChangeStep.regionOuterFactor_eq_mul_regionOuterTest`: the outer factor is
  the Jacobian times the tests.
* `HistoryTests.BoundaryChangeStep.measurable_regionOuterTest_comp`: the tests are Borel in the
  data, the field `V_n` and the outer variable.
* `HistoryTests.StepIdentitySetting.stepTermTest_mem_Icc`: the tests take their values in `[0, 1]`.

## Implementation notes

* **Which tests.**  The factors `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` are factors of the
  operation in the Core as well (the proof of `lem:step-term`, "The history", (b) and (c)).  Here
  they are read at the field `V_n(A^in + A^out)` inside the integral over the inner variable
  (`stepFieldWeight`), and they are not yet shown to be independent of the inner variable, so they
  stay in the integrand.  Until they are moved into the weight, the last sentence of
  `def:density`(iv) is not claimed for the new terms (ledger).
* **`𝟏_{W ∈ 𝒲}` is not the Core's `𝟏_reg`.**  The Core's `𝟏_reg` of `def:step-operation` is a
  function of the fields outside `Ω_{n+1}` (the data below the order `n` and `V^{out}_n`).  The
  domain `𝒲` of `thm:step-identity` and `thm:fluctuation-coordinates` (`stepRegularSet`) is the
  regularity of the data with `W` on `𝖼(Ω_{n+1})`: it reads the field of the layer `n + 1`, which
  the next step integrates against the Haar measure, and as a factor of the weight it is a density
  which the remark after `def:density` excludes.  It may be `1` wherever `𝟏_reg` and
  `χ_{n+1}(Ω_{n+1})` do not vanish, in which case it can be dropped, or moved back to the integrand
  once the locality of the weight is formalised (ledger, tentative).
* **The old weight.**  The tests are the weight of the new term; the weight of the old term is not
  carried into it, but read inside the integral over the inner variable, with the factors of the old
  term (ledger, debt: carrying it needs the locality of the weight).
* **One function.**  The tests are one function of the fields of the new term, not a product of
  densities of the measures `τ_X` of the components of `Z_{n+1}` (ledger).

## References

* Core, `def:density`(iv) and the remark after it, `def:step-operation`, `eq:step-operation`,
  `lem:step-term` and its proof ("The history"), `def:history`(ii).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The tests of a region at the outer variable -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The tests of a region at the outer variable** (Core, `def:step-operation`,
`eq:step-operation`): at the outer variable `A'^{out}`, the weight
`𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` read at the outer bonds
(`regionChangeWeight`) and the indicator of the outer half of the domain `g_n ‖A‖_∞ ≤ r` at the
outer field `A^{out}`: the factor `regionOuterFactor` of the region without the Jacobian
`|det DΨ_{n+1}|` (`regionOuterFactor_eq_mul_regionOuterTest`). -/
def regionOuterTest (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : ℝ :=
  S.regionChangeWeight t t' (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ
      (C.fluctOnBonds n hk _ Aout) *
    (fluctDomain S.P.hG S.g r).indicator 1 (S.outerField Λ Aout)

variable (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx) (r : ℝ)
  (Aout : σ.outerBonds Λ → LieSpace S.P.hG)

/-- **The outer factor of a region is the Jacobian times the tests of the region.** -/
theorem regionOuterFactor_eq_mul_regionOuterTest :
    S.regionOuterFactor Λ t t' X R r Aout =
      |(fderiv ℝ S.change (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)).det| *
        S.regionOuterTest Λ t t' X R r Aout :=
  mul_assoc _ _ _

/-- The tests of a region take their values in `[0, 1]`. -/
theorem regionOuterTest_mem_Icc : S.regionOuterTest Λ t t' X R r Aout ∈ Set.Icc (0 : ℝ) 1 := by
  refine unitInterval.mul_mem (S.regionChangeWeight_mem_Icc ..) ?_
  by_cases h : S.outerField Λ Aout ∈ fluctDomain S.P.hG S.g r
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- **Where the tests of a region vanish, so does its outer factor.** -/
theorem regionOuterFactor_eq_zero_of_regionOuterTest_eq_zero
    (h : S.regionOuterTest Λ t t' X R r Aout = 0) : S.regionOuterFactor Λ t t' X R r Aout = 0 := by
  rw [regionOuterFactor_eq_mul_regionOuterTest, h, mul_zero]

variable [NeZero N] {r' : ℝ} {L : ℕ} {K : MinimiserConstants G r' L} {hr : G.IsLogRadius r'}
  {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
  (S' : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {α : Type*} [MeasurableSpace α]
  {V : α → Data G C.toScales} {Vn : α → GField G (C.cellNum n)}

include hS in
/-- **The tests of a region are Borel in the data, the field `V_n` and the outer variable**: the
weight of the region (`measurable_regionChangeWeight_comp`) and the indicator of the domain at the
outer field (`measurable_outerField_comp`).  Unlike the outer factor
(`measurable_regionOuterFactor_comp`) they need no differentiability of `Ψ_{n+1}`. -/
theorem measurable_regionOuterTest_comp (hV : Measurable V) (hVn : Measurable Vn)
    {Aout : α → σ.outerBonds Λ → LieSpace S'.P.hG} (hAout : Measurable Aout) :
    Measurable fun a ↦ (S'.withData (V a) (Vn a)).regionOuterTest Λ t t' X R r (Aout a) := by
  have hfl : Measurable fun a ↦ C.fluctOnBonds n hk (σ.outerBonds Λ) (Aout a) :=
    measurable_pi_iff.2 fun b ↦ (Scales.continuous_fluctOnBonds_apply b).measurable.comp hAout
  have h₂ := S'.measurable_regionChangeWeight_comp hS hV hVn t t'
    (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ hfl
  exact h₂.mul ((measurable_const.indicator (measurableSet_fluctDomain _ _)).comp
    (S'.measurable_outerField_comp hS hV hVn hAout))

end HistoryTests.BoundaryChangeStep

/-! ### The tests of the step at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The tests of the step of the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at a fibre** (Core,
`def:step-operation`, `eq:step-operation`; the proof of `lem:step-term`, "The history": "the factors
of the operation"), at a field `W`, a field `V^{out}_n` and an outer variable `A'^{out}`: where
`W ∈ 𝒲` (the domain of `thm:step-identity`, not the Core's `𝟏_reg`: see the module docstring) and
`A'^{out} ∈ 𝒜'_out`, the tests of the region at the outer variable (`regionOuterTest`:
`𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` with `X = Ω^{∼-1}_{n+1} \ 𝖱`, and the indicator
of the domain at the outer field), and `0` elsewhere; all at the step of the fibre (`fibreStep`) of
the choice `Label.StepChoice.ofCascade Ω_{n+1} 𝖱 Λ`, with the thresholds and the radius of the
function under the operation of the new term (`stepTermIntegrand`, `Core/StepTermDensity.lean`).
They are a factor of it (`stepTermIntegrand_eq_zero_of_stepTermTest_eq_zero`); the new term carries
them as its weight (`CoreTerm.stepTermWeight`). -/
def stepTermTest (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) : ℝ :=
  {A | w ∈ T.regularSet Ω Vout ∧
      A ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ}.indicator
    ((T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterTest Λ (H.ϑ n) t'
      (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n)) Aout

variable {T} {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- Where `W ∈ 𝒲` and `A'^{out} ∈ 𝒜'_out`, the tests of the step are those of the region. -/
theorem stepTermTest_of_mem (hw : w ∈ T.regularSet Ω Vout)
    (hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) :
    T.stepTermTest Ω R t' Λ w Vout Aout =
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterTest Λ (H.ϑ n) t'
        (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout :=
  Set.indicator_of_mem (s := {A | w ∈ T.regularSet Ω Vout ∧
    A ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ}) ⟨hw, hA⟩ _

/-- Off `𝒲` the tests of the step vanish. -/
theorem stepTermTest_of_notMem_regularSet (hw : w ∉ T.regularSet Ω Vout) :
    T.stepTermTest Ω R t' Λ w Vout Aout = 0 :=
  Set.indicator_of_notMem (s := {A | w ∈ T.regularSet Ω Vout ∧
    A ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ}) (fun h ↦ hw h.1) _

/-- Off `𝒜'_out` the tests of the step vanish. -/
theorem stepTermTest_of_notMem_outerPreDomain
    (hA : Aout ∉ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) :
    T.stepTermTest Ω R t' Λ w Vout Aout = 0 :=
  Set.indicator_of_notMem (s := {A | w ∈ T.regularSet Ω Vout ∧
    A ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ}) (fun h ↦ hA h.2) _

variable (T Ω R t' Λ w Vout Aout) in
/-- The tests of the step take their values in `[0, 1]`. -/
theorem stepTermTest_mem_Icc : T.stepTermTest Ω R t' Λ w Vout Aout ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : Aout ∈ {A | w ∈ T.regularSet Ω Vout ∧
      A ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ}
  · rw [stepTermTest, Set.indicator_of_mem h]
    exact BoundaryChangeStep.regionOuterTest_mem_Icc ..
  · rw [stepTermTest, Set.indicator_of_notMem h]
    exact ⟨le_rfl, zero_le_one⟩

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
