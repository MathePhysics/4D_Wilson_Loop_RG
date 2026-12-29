module

public import CoreLean.WilsonLoop.Core.InnerFieldHistory
public import CoreLean.WilsonLoop.Core.LabelCutoff
public import CoreLean.WilsonLoop.Core.StepTermTests
public import CoreLean.WilsonLoop.Core.TermConstruction

/-!
# The new term `T^{(n+1)}` of a region of the step — `lem:step-term`

The step of a term `τ_t` of a density of the order `n` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`) is a sum over the regions `Ω_{n+1}`,
the sets `𝖱` and the unions `Λ_{n+1}` of terms of the order `n + 1`: the operation `𝐓_{n+1}` of
`def:step-operation` applied to `χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀(Ω_{n+1})} 𝖨`, with the
fields of the components of `Z_n` (`∏_X τ_X`), the field `V^{out}_n` (Haar), the field `W` on
`𝖼(Ω_{n+1})` (Haar, with `𝟏_{W ∈ 𝒲}` in the place of `𝟏_reg`) and the outer variable `A'^{out}`
(Lebesgue on `𝒜'_out`).
This file builds that term as a `CoreTerm` of the order `n + 1`, with the label `ℓ_{n+1}` of the
step, its formation, and the data and background of the new sequence.

## Main definitions

* `HistoryTests.StepIdentitySetting.stepTermIntegrand`: at a fibre `(W, V^{out}_n)` of the setting
  of `thm:step-identity` and an outer variable `A'^{out}`, the function under the operation of the
  new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`: `𝟏_{W ∈ 𝒲} 𝟏_{𝒜'_out} χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`
  times the outer factor (`|det DΨ_{n+1}|` and the tests of the outer variable) times the integral
  over the inner variable of the factors of the integrand over `A` of the old term.
* `CoreTerm.stepTermField`: the fields `(φ, V^{out}_n, W, A'^{out})` of the new term;
  `CoreTerm.stepTermIntegrand`: its integrand, `stepTermIntegrand` at the setting of the fibre of
  `φ` with `Φ` of the fibre, the reduced integrand of the old term (`fibreReducedIntegrand`).
* `CoreTerm.stepTermWeight`: the weight of the new term, the tests of the step at the fibre.
* `CoreTerm.stepTerm`: **the new term `T^{(n+1)}` of `(Ω_{n+1}, 𝖱, Λ_{n+1})`**, a `CoreTerm` of the
  order `n + 1` (`CoreTerm.ofComponents`).

## Main statements

* `HistoryTests.StepIdentitySetting.stepTermIntegrand_eq_zero_of_notMem_cascadeRegions`,
  `CoreTerm.stepTermIntegrand_eq_zero_of_notMem_cascadeRegions`: the integrand of the new term of a
  union `Λ` which is not a region of the cascade vanishes.
* `CoreTerm.measurable_stepTermWeight`,
  `CoreTerm.stepTermIntegrand_eq_zero_of_stepTermWeight_eq_zero`: the weight of the new term is
  Borel, and a factor of its integrand.
* `CoreTerm.measurable_stepTermIntegrand` (`Core/StepTermMeasurable.lean`): the integrand of the
  new term is Borel, under the hypotheses of `prop:boundary-change` (which make `Ψ_{n+1}`
  differentiable on `𝒜'`).
* `CoreTerm.label_stepTerm`, `formation_stepTerm`, `data_stepTerm`, `background_stepTerm`, ...: the
  components of the new term.

## Implementation notes

* **The form of the integrand.**  The integrand is the measurable form: the integral over the inner
  variable of the factors `ζ χ_n e^{-g_n⁻² 𝐆} (𝒥/𝒥|_{A=0}) Φ` of the old term
  (`regionInnerIntegral` of `fluctFactor`), not `e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨` itself.  The
  two agree on the support of the outer factor wherever the hypotheses of `lem:step-term` hold
  (`HistoryTests.StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq`,
  `centralFactorIn_smul_regionChangeIntegral_eq`); the exponent `Θ` of `𝖨` reads the exponent of
  the term at `U_n(A)`, which is not known to be measurable in its parameters, while the factors of
  the old term are.
* **The measurability.**  The integrand is Borel in `(φ, V^{out}_n, W, A'^{out})`: the data of
  the fibre are Borel in `φ` (`fibreData`), the objects of the step in the data
  (`Core/StepDataMeasurability.lean`, `Core/StepChangeMeasurability.lean`), and `|det DΨ_{n+1}|`
  where `Ψ_{n+1}` is differentiable, which is on `𝒜'` under the hypotheses of
  `prop:boundary-change`.  Off the fields at which `W ∈ 𝒲`, the plaquette tests of `Ω^{∼2}_{n+1}`
  pass at the reference field and `A'^{out} ∈ 𝒜'_out`, the integrand vanishes.  So the term takes
  the measurability as an argument, which `measurable_stepTermIntegrand` provides.
* **The state.**  The data are those of the new sequence at the fibre (`stepNewData`: the data of
  the fibre below `n`, `V^{out}_n ∪ rest φ` on the layer `n`, `(W, M(V^{out}_n))` on the layer
  `n + 1`); the background is that of the new label at these data (`Label.background`, the axial
  minimiser on `W⁺`); the boundary fields are those of the formation by the step at it.  The
  action is that of the old term with the cut-off function `φ_{n+1}` of the new label
  (`Label.cutoff`, Core `thm:step-density`, "The weight of the action"), and the fluctuation fields
  and the pending variables are those of the old term at the fibre point `fibrePoint φ 1` (under
  `StateLocal` the same at every point of the fibre), as in the lift of `𝐑`
  (`CoreTerm.rOperationCoreTerm`); the Core's new term adds the outer variable and the boundary
  field `𝐇^{(n)}` to the label's fluctuation and boundary data (ledger).
* **The history set** is the set of the fields at which `W ∈ 𝒲` (the domain of
  `thm:step-identity`, in the place of the factor `𝟏_reg` of the Core's `𝐓_{n+1}`, which reads only
  the fields outside `Ω_{n+1}`: see `Core/StepTermTests.lean`) and the inner fields `A^in` at
  which `V_n(A^in + A^out)` satisfies `def:history`(ii)(b) and (c) have positive measure
  (`StepIdentitySetting.historyInnerFields`).  It is a Borel set, as `CoreTerm.history` is in this
  library (Core `def:density`(iv) speaks of all the fields whose data
  have a history and does not ask that they form a Borel set), of fields whose data have a history
  (`hasHistory_of_mem_stepTermHistory`, `Core/StepTermHistory.lean`), and the integrand is carried
  on it (`HasHistorySupport.newStepTerm`).  The set of all the fields whose data have a history is a
  projection along `V_n` and need not be Borel.
* **The weight** (`stepTermWeight`) is the tests of the step which read the new fields only:
  `𝟏_{W ∈ 𝒲}`, `𝟏_{𝒜'_out}` and the tests of the region at the outer variable
  (`StepIdentitySetting.stepTermTest`, `Core/StepTermTests.lean`); they are the factors of the
  Core's measures `τ_X` which "the factors of the operation" of the proof of `lem:step-term` ("The
  history") name, and a factor of the integrand
  (`stepTermIntegrand_eq_zero_of_stepTermWeight_eq_zero`).  The clause of `def:density`(iv) that
  almost every field at which the weight and `χ_{n+1}(Ω_{n+1})` do not vanish has a history
  (`IsDensityTerm.ae_history`) is not yet claimed: the factors `ζ(Ω^c_{n+1})` and
  `χ_n(Ω_n \ Ω^∼_{n+1})` of the operation are still read inside the inner integral, and the old
  term's weight is read there too: the new weight does not carry it (ledger, debt; carrying it
  needs the locality of the weight).  `𝟏_{W ∈ 𝒲}` reads the field `W` of the layer `n + 1`, which
  the Core's `𝟏_reg` does not (ledger, tentative).
* **Comparing with the old term.**  As for `CoreTerm.rOperationCoreTerm`, compare the components
  of the new term with those of `τ_t` through the `simp` lemmas `data_stepTerm`, ..., never by
  `rfl`.

## References

* Core, `lem:step-term` and its proof, `def:step-operation`, `eq:step-operation`,
  `prop:boundary-change`, `def:history`(ii), `def:density`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The integrand at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- **The function under the operation of the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at a fibre**
(Core, `lem:step-term`, the proof, "The Gaussian weight": the term of the region is "the
operation `𝐓_{n+1}` of `def:step-operation` applied to
`χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀(Ω_{n+1})} 𝖨`"), at a field `W`, a field `V^{out}_n` and
an outer variable `A'^{out}`, for a function `Φ` of the old term with values in a real normed
space (the old term's `Φ` is complex; the real function `‖Φ‖` bounds it,
`norm_stepTermIntegrand_le`): where `W ∈ 𝒲` and
`A'^{out} ∈ 𝒜'_out`,

`χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · (outer factor)(A'^{out}) ·
  ∫ χ^{(n)}(Λ)(A^in + A'^{out}) F(A^in + A^out) dA^in`,

with `F` the factors `ζ χ_n e^{-g_n⁻² 𝐆} (𝒥/𝒥|_{A=0}) Φ` of the integrand over `A`
(`fluctFactor`) on the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, the outer factor `regionOuterFactor`
(`|det DΨ_{n+1}|`, `𝟏_Λ χ^{(n)}((Ω^{∼-1}_{n+1} \ 𝖱) \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` at the
outer variable and the indicator of the domain at the outer field), and `0` elsewhere; all at
the step of the fibre (`fibreStep`) of the choice `Label.StepChoice.ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`.
Where the hypotheses of `lem:step-term` hold, the factors after `χ_{n+1} e^{E₀} z^{(n)}_out` are
`ζ χ_n e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨(A^out)` times the outer factor
(`centralFactorIn_smul_regionChangeIntegral_eq`). -/
def stepTermIntegrand (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) : E :=
  if w ∈ T.regularSet Ω Vout ∧
      Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ then
    (H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
        (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
          (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout) •
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ (H.ϑ n)
        ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
          T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout
  else 0

variable {T} {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {Φ : GField G (C.cellNum n) → E}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- Where `W ∈ 𝒲` and `A'^{out} ∈ 𝒜'_out`, the function under the operation of the new term is the
outer factors times the integral over the inner variable. -/
theorem stepTermIntegrand_of_mem (hw : w ∈ T.regularSet Ω Vout)
    (hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout =
      (H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
            (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout) •
        (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ (H.ϑ n)
          ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
            T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout := by
  rw [stepTermIntegrand, ite_eq_left ⟨hw, hA⟩]

/-- Off `𝒲` the function under the operation of the new term vanishes. -/
theorem stepTermIntegrand_of_notMem_regularSet (hw : w ∉ T.regularSet Ω Vout) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  rw [stepTermIntegrand, ite_eq_right fun h ↦ hw h.1]

/-- Off `𝒜'_out` the function under the operation of the new term vanishes. -/
theorem stepTermIntegrand_of_notMem_outerPreDomain
    (hA : Aout ∉ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  rw [stepTermIntegrand, ite_eq_right fun h ↦ hA h.2]

/-- **The function under the operation of the new term of a union `Λ` which is not a region of the
cascade vanishes** (Core, `def:step-operation`): its outer factor carries `𝟏_Λ`. -/
theorem stepTermIntegrand_eq_zero_of_notMem_cascadeRegions (hΛ : Λ ∉ C.cascadeRegions hk Ω R) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  simp [stepTermIntegrand, (T.fibreStep (.ofCascade Ω R Λ) w
    Vout).regionOuterFactor_eq_zero_of_notMem_cascadeRegions hΛ]

/-- **Where the plaquette tests of `Ω^{∼2}_{n+1}` fail at the reference field of the fibre, the
function under the operation of the new term vanishes**: either `χ_{n+1}(Ω_{n+1}) = 0`, or the
factors of the integrand over `A` vanish on the domain
(`fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero`). -/
theorem stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact stepTermIntegrand_of_notMem_regularSet hw
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact stepTermIntegrand_of_notMem_outerPreDomain hA
  rw [stepTermIntegrand_of_mem hw hA]
  by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0
  · rw [stepOuterWeight, hχ, zero_mul, zero_mul, zero_mul, zero_smul]
  refine smul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun Ain ↦ ?_))
  refine smul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun hA' ↦ ?_)
  exact T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero Ω hw hP hχ Φ hA'

/-- **The tests of the step are a factor of the function under the operation of the new term**:
where they vanish, so does `stepTermIntegrand` (its outer factor is the Jacobian times the tests of
the region, `regionOuterFactor_eq_mul_regionOuterTest`). -/
theorem stepTermIntegrand_eq_zero_of_stepTermTest_eq_zero
    (h : T.stepTermTest Ω R t' Λ w Vout Aout = 0) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact stepTermIntegrand_of_notMem_regularSet hw
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact stepTermIntegrand_of_notMem_outerPreDomain hA
  rw [stepTermTest_of_mem hw hA] at h
  rw [stepTermIntegrand_of_mem hw hA,
    BoundaryChangeStep.regionOuterFactor_eq_zero_of_regionOuterTest_eq_zero _ _ _ _ _ _ _ _ h,
    mul_zero, zero_smul]

end HistoryTests.StepIdentitySetting

/-! ### The new term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The fields of the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`** (Core, `def:step-operation`): the
fields `φ` of the components of `Z_n`, the field `V^{out}_n` on the Haar distributed bonds with no
end in `Ω_{n+1}`, the field `W` on `𝖼(Ω_{n+1})` and the outer variable `A'^{out}` on `𝖡^out`. -/
abbrev stepTermField : Type :=
  f.Fields × ((t.label.stepOutBonds Ω → G.carrier) ×
    (((t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ×
      ((Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG)))

/-- **The measure of the new term**: `∏_X τ_X ⊗ Haar ⊗ Haar ⊗ Lebesgue`. -/
abbrev stepTermMeasure : Measure (t.stepTermField c f T Ω R Λ) :=
  f.componentMeasure.prod ((Measure.pi fun _ ↦ haar G).prod
    ((Measure.pi fun _ ↦ haar G).prod volume))

/-! ### The components of a field of the new term -/

section Components

variable {t c f T Ω R Λ}

/-- The field `φ` of the components of `Z_n` of a field of the new term; it fixes the fibre. -/
abbrev stepTermFibre (y : t.stepTermField c f T Ω R Λ) : f.Fields :=
  y.1

/-- The field `V^{out}_n` of a field of the new term, on the bonds with no end in `Ω_{n+1}`. -/
abbrev stepTermVout (y : t.stepTermField c f T Ω R Λ) : t.label.stepOutBonds Ω → G.carrier :=
  y.2.1

/-- The field `W` on `𝖼(Ω_{n+1})` of a field of the new term. -/
abbrev stepTermW (y : t.stepTermField c f T Ω R Λ) :
    (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier :=
  y.2.2.1

/-- The outer variable `A'^{out}` of a field of the new term. -/
abbrev stepTermAout (y : t.stepTermField c f T Ω R Λ) :
    (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG :=
  y.2.2.2

/-- The field `V^{out}_n` of a field of the new term continued by `rest φ` to the bonds of the scale
`n` (the field `outField` of the setting of the fibre of `φ`). -/
abbrev stepTermOutField (y : t.stepTermField c f T Ω R Λ) : GField G (C.cellNum n) :=
  GField.glue _ (stepTermVout y) (f.rest (stepTermFibre y))

theorem measurable_stepTermFibre :
    Measurable (stepTermFibre : t.stepTermField c f T Ω R Λ → f.Fields) :=
  measurable_fst

theorem measurable_stepTermVout :
    Measurable (stepTermVout : t.stepTermField c f T Ω R Λ → t.label.stepOutBonds Ω → G.carrier) :=
  measurable_fst.comp measurable_snd

theorem measurable_stepTermW :
    Measurable (stepTermW : t.stepTermField c f T Ω R Λ →
      (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

theorem measurable_stepTermAout :
    Measurable (stepTermAout : t.stepTermField c f T Ω R Λ →
      (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

theorem measurable_stepTermOutField :
    Measurable (stepTermOutField : t.stepTermField c f T Ω R Λ → GField G (C.cellNum n)) :=
  (GField.measurable_glue _).comp
    (measurable_stepTermVout.prodMk (f.measurable_rest.comp measurable_stepTermFibre))

end Components

/-- **The block field of the new term**: the field `(W, M(V^{out}_n))` of `T^{(n+1)}`, with
`V^{out}_n` continued by `rest φ` (`stepTermOutField`). -/
def stepTermToBlock (y : t.stepTermField c f T Ω R Λ) : GField G (C.cellNum (n + 1)) :=
  c.historyTests.stepNewField t.label T.hLR Ω (stepTermW y) (stepTermOutField y)

/-- The block field of the new term is Borel. -/
theorem measurable_stepTermToBlock : Measurable (t.stepTermToBlock c f T Ω R Λ) := by
  unfold stepTermToBlock
  exact ((c.historyTests.measurable_stepNewField t.label T.hLR Ω).comp
    (measurable_stepTermW.prodMk measurable_stepTermOutField) :)

/-- **The integrand of the new term** at a field `(φ, V^{out}_n, W, A'^{out})`: the function
`stepTermIntegrand` at the setting of the fibre of `φ` (`StepIdentitySetting.componentFibre`) and
`Φ` of the fibre, the reduced integrand of the old term (`fibreReducedIntegrand`: its integrand with
`χ_n(Ω_n)` divided out; on a term of a density `e^{𝒲(U_n) − E}`,
`IsDensityTerm.fibreReducedIntegrand_eq`).  Reading the integrand, not the action, the step
carries every further factor of the integrand (the dressed loop of the numerator of [WL],
`eq:carried-step`; the factors `F_{n+1}`; the weights of the `𝐑`-operation). -/
def stepTermIntegrand (y : t.stepTermField c f T Ω R Λ) : ℂ :=
  (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ
    (f.fibreReducedIntegrand c (stepTermFibre y)) (stepTermW y) (stepTermVout y) (stepTermAout y)

variable {t c f T hT Ω R t' Λ} in
/-- **The integrand of the new term of a union `Λ` which is not a region of the cascade vanishes**
(Core, `def:step-operation`). -/
theorem stepTermIntegrand_eq_zero_of_notMem_cascadeRegions (hΛ : Λ ∉ C.cascadeRegions hk Ω R) :
    t.stepTermIntegrand c f T hT Ω R t' Λ = 0 :=
  funext fun _ ↦ StepIdentitySetting.stepTermIntegrand_eq_zero_of_notMem_cascadeRegions hΛ

/-- **The data of the new term** at a field `(φ, V^{out}_n, W, A'^{out})`: the data of the new
sequence at the fibre (`stepNewData`): the data of the fibre of `φ` below `n`, `V^{out}_n ∪ rest φ`
on the layer `n` and `(W, M(V^{out}_n))` on the layer `n + 1`. -/
def stepTermData (y : t.stepTermField c f T Ω R Λ) : Data G C.toScales :=
  c.historyTests.stepNewData t.label T.hLR Ω (f.fibreData (stepTermFibre y)) (stepTermW y)
    (stepTermOutField y)

/-- The data of the new term are Borel in its fields. -/
theorem measurable_stepTermData : Measurable (t.stepTermData c f T Ω R Λ) :=
  c.historyTests.measurable_stepNewData_comp (f.measurable_fibreData.comp measurable_stepTermFibre)
    measurable_stepTermW measurable_stepTermOutField

/-- The fibre point `fibrePoint φ 1` of a field of the new term, at which the fluctuation fields
and the pending variables of the old term are read. -/
def stepTermBase (y : t.stepTermField c f T Ω R Λ) : t.Field :=
  f.fibrePoint (stepTermFibre y) 1

/-- The fibre point of a field of the new term is Borel in it. -/
theorem measurable_stepTermBase : Measurable (t.stepTermBase c f T Ω R Λ) :=
  f.measurable_fibrePoint.comp (measurable_stepTermFibre.prodMk measurable_const)

/-- **The fields of the new term at which `W ∈ 𝒲`** (the domain of `thm:step-identity`, in the place
of the factor `𝟏_reg` of `𝐓_{n+1}`). -/
def stepTermRegular : Set (t.stepTermField c f T Ω R Λ) :=
  {y | stepTermW y ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
    (f.fibreData (stepTermFibre y)) T.ε (stepTermOutField y)}

/-- The set of the fields at which `W ∈ 𝒲` is a Borel set (`measurableSet_stepRegularSet_comp`). -/
theorem measurableSet_stepTermRegular : MeasurableSet (t.stepTermRegular c f T Ω R Λ) :=
  c.historyTests.measurableSet_stepRegularSet_comp (T.W Ω).sites T.ε
    (f.measurable_fibreData.comp measurable_stepTermFibre) measurable_stepTermW
    measurable_stepTermOutField

/-! ### The history set -/

/-- **The history set of the new term** (Core, `def:density`(iv), `def:history`(ii), the proof of
`lem:step-term`, "The history"): the fields `(φ, V^{out}_n, W, A'^{out})` at which `W ∈ 𝒲` and the
inner fields `A^in` which give the data a history have positive measure
(`StepIdentitySetting.historyInnerFields` at the setting of the fibre of `φ`): those at which the
field `V_n(A^in + A^out)` of the step (b) gives with `φ` a field of the history set of the old term
and `χ_n(Ω_n) ≠ 0`, and (c) passes the tests of the step. -/
def stepTermHistory : Set (t.stepTermField c f T Ω R Λ) :=
  {y | y ∈ t.stepTermRegular c f T Ω R Λ ∧
    volume ((T.componentFibre hT f (stepTermFibre y)).historyInnerFields (.ofCascade Ω R Λ) Λ
      {V | f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V) ∈ t.history}
      (stepTermW y) (stepTermVout y) (stepTermAout y)) ≠ 0}

variable {t c f T hT Ω R Λ} in
/-- At a field of the history set of the new term, `W ∈ 𝒲`. -/
theorem stepTermHistory_subset_stepTermRegular :
    t.stepTermHistory c f T hT Ω R Λ ⊆ t.stepTermRegular c f T Ω R Λ :=
  fun _ hy ↦ hy.1

variable {t c f T hT Ω R Λ} in
/-- **Membership in the history set of a step gives regular data on its support**.
This is the factor `𝟏_{W ∈ 𝒲}` in `eq:step-term` (in the place of `𝟏_reg`), used at the first step
of `prop:history-regular`. -/
theorem isRegularData_of_mem_stepTermHistory {y : t.stepTermField c f T Ω R Λ}
    (hy : y ∈ t.stepTermHistory c f T hT Ω R Λ) :
    IsRegularData c.hr (t.label.stepSeq T.hLR Ω) (T.W Ω).sites
      (t.stepTermData c f T Ω R Λ y) (c.historyTests.newDataConstant T.ε) :=
  hy.1

/-- **The history set of the new term is a Borel set** (Core, `def:density`(iv);
`StepIdentitySetting.measurableSet_volume_historyInnerFields_ne_zero`, with the history set of the
old term Borel). -/
theorem measurableSet_stepTermHistory : MeasurableSet (t.stepTermHistory c f T hT Ω R Λ) := by
  have hP : MeasurableSet {p : t.stepTermField c f T Ω R Λ × GField G (C.cellNum n) |
      p.2 ∈ {V | f.fibrePoint (stepTermFibre p.1) (GField.restrict t.haarBonds V) ∈ t.history}} :=
    (f.measurable_fibrePoint.comp ((measurable_stepTermFibre.comp measurable_fst).prodMk
      ((GField.measurable_restrict _).comp measurable_snd))) t.measurableSet_history
  exact StepIdentitySetting.measurableSet_volume_historyInnerFields_ne_zero
    (σ := .ofCascade Ω R Λ) (V := fun y ↦ f.fibreData (stepTermFibre y))
    (F := fun y ↦ f.rest (stepTermFibre y)) hT
    (f.measurable_fibreData.comp measurable_stepTermFibre)
    (f.measurable_rest.comp measurable_stepTermFibre) measurable_stepTermW measurable_stepTermVout
    measurable_stepTermAout hP

/-! ### The reference field of a fibre -/

/-- The reference field `V_n(0; W, V^{out}_n)` of the fibre of a field of the new term (the field
`eq:step-field` at `A = 0`, `StepIdentitySetting.fibreField` of the setting of the fibre of
`φ`). -/
abbrev stepTermFibreField (y : t.stepTermField c f T Ω R Λ) : GField G (C.cellNum n) :=
  c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y)) T.g 0
    (stepTermW y) (stepTermOutField y)

/-! ### The weight -/

/-- **The weight of the new term** (Core, `def:density`(iv) and the remark after it; the proof of
`lem:step-term`, "The history": "the factors of the operation"): the tests of the step
(`StepIdentitySetting.stepTermTest`: `𝟏_{W ∈ 𝒲} 𝟏_{𝒜'_out}` times
`𝟏_Λ χ^{(n)}(X \ Λ) χ^{(n)c}(𝖱) χ'^{loc}_n(S_{n+1})` and the indicator of the domain at the outer
field) at the setting of the fibre of `φ`, at `(W, V^{out}_n, A'^{out})`.  They take their values in
`[0, 1]` (`stepTermWeight_le_one`) and are a factor of the integrand
(`stepTermIntegrand_eq_zero_of_stepTermWeight_eq_zero`).  The other factors of the operation,
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})`, stay in the integrand (see `Core/StepTermTests.lean`).

The new weight does not carry the weight of the old term, which is read inside the integral over
the inner variable with the factors of the old term (ledger, debt: carrying it needs the locality
of the weight, under which it is a product over the components).  So `IsDensityTerm.ae_history`
is not reached through the weight along a run, whose operation puts the weight `1`
(`ROperationData.rCoreTerm`).  The factor `𝟏_{W ∈ 𝒲}` reads the field `W` of the layer `n + 1`,
which the Core's `𝟏_reg` does not (ledger, tentative; `Core/StepTermTests.lean`). -/
def stepTermWeight (y : t.stepTermField c f T Ω R Λ) : ℝ≥0 :=
  Real.toNNReal ((T.componentFibre hT f (stepTermFibre y)).stepTermTest Ω R t' Λ (stepTermW y)
    (stepTermVout y) (stepTermAout y))

/-- The weight of the new term is the tests of the step at the fibre. -/
theorem coe_stepTermWeight (y : t.stepTermField c f T Ω R Λ) :
    (t.stepTermWeight c f T hT Ω R t' Λ y : ℝ) =
      (T.componentFibre hT f (stepTermFibre y)).stepTermTest Ω R t' Λ (stepTermW y)
        (stepTermVout y) (stepTermAout y) :=
  Real.coe_toNNReal _ (StepIdentitySetting.stepTermTest_mem_Icc ..).1

/-- The weight of the new term is at most `1`. -/
theorem stepTermWeight_le_one (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermWeight c f T hT Ω R t' Λ y ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_stepTermWeight, NNReal.coe_one]
  exact (StepIdentitySetting.stepTermTest_mem_Icc ..).2

variable {t c f T hT Ω R t' Λ} in
/-- **The weight of the new term is a factor of its integrand**: where the tests of the step
vanish, so does the integrand (`stepTermIntegrand_eq_zero_of_stepTermTest_eq_zero`). -/
theorem stepTermIntegrand_eq_zero_of_stepTermWeight_eq_zero {y : t.stepTermField c f T Ω R Λ}
    (h : t.stepTermWeight c f T hT Ω R t' Λ y = 0) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = 0 := by
  have e := t.coe_stepTermWeight c f T hT Ω R t' Λ y
  rw [h, NNReal.coe_zero] at e
  exact StepIdentitySetting.stepTermIntegrand_eq_zero_of_stepTermTest_eq_zero e.symm

/-- **The weight of the new term is Borel**: it vanishes off the fields at which `W ∈ 𝒲`
(`stepTermTest_of_notMem_regularSet`), a Borel set (`measurableSet_stepTermRegular`), and on it
`𝒜'_out` and the tests of the region are Borel in the data of the fibre and its reference field
(`measurableSet_outerPreDomain_comp`, `measurable_regionOuterTest_comp`), with no hypothesis on the
change of variables. -/
theorem measurable_stepTermWeight : Measurable (t.stepTermWeight c f T hT Ω R t' Λ) := by
  refine measurable_real_toNNReal.comp ?_
  set Q := t.stepTermRegular c f T Ω R Λ
  refine measurable_of_restrict_of_restrict_compl (t.measurableSet_stepTermRegular c f T Ω R Λ)
    ?_ ?_
  · have hwt : ∀ y : Q, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω
        (T.W Ω).sites (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) := fun y ↦ y.2
    have hfam : ∀ y : Q, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) :=
      fun y ↦ hT _ _ Ω (stepTermVout y.1)
    have hV : Measurable fun y : Q ↦ f.fibreData (stepTermFibre y.1) :=
      f.measurable_fibreData.comp (measurable_stepTermFibre.comp measurable_subtype_coe)
    have hVn : Measurable fun y : Q ↦ t.stepTermFibreField c f T Ω R Λ y.1 :=
      c.historyTests.measurable_stepField_comp T.minimiserSetting (T.W Ω) hfam hwt hV
        (measurable_stepTermW.comp measurable_subtype_coe)
        (measurable_stepTermOutField.comp measurable_subtype_coe) measurable_const
        T.hyp.mul_stepRadius_le T.hyp.g_pos.le (c.historyTests.stepRadius_nonneg O n) le_rfl
        fun _ ↦ zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n)
    have hAout : Measurable fun y : Q ↦ stepTermAout y.1 :=
      measurable_stepTermAout.comp measurable_subtype_coe
    set S₀ := T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1
    have hA : MeasurableSet {y : Q | stepTermAout y.1 ∈
        (S₀.withData (f.fibreData (stepTermFibre y.1))
          (t.stepTermFibreField c f T Ω R Λ y.1)).outerPreDomain Λ} :=
      S₀.measurableSet_outerPreDomain_comp T.minimiserSetting hV hVn hAout
    have h₁ := S₀.measurable_regionOuterTest_comp Λ (c.historyTests.ϑ n) t'
      (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) T.minimiserSetting hV hVn
      hAout
    convert @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) hA h₁
      (measurable_const (a := (0 : ℝ))) using 1
    funext y
    by_cases hy : stepTermAout y.1 ∈ (S₀.withData (f.fibreData (stepTermFibre y.1))
        (t.stepTermFibreField c f T Ω R Λ y.1)).outerPreDomain Λ
    · rw [ite_eq_left hy]
      exact StepIdentitySetting.stepTermTest_of_mem (T := T.componentFibre hT f
        (stepTermFibre y.1)) y.2 hy
    · rw [ite_eq_right hy]
      exact StepIdentitySetting.stepTermTest_of_notMem_outerPreDomain (T := T.componentFibre hT f
        (stepTermFibre y.1)) hy
  · convert (measurable_const : Measurable fun _ : (Qᶜ : Set _) ↦ (0 : ℝ)) using 2 with y
    exact StepIdentitySetting.stepTermTest_of_notMem_regularSet y.2

/-! ### The term -/

/-- **The new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})` with the integrand `F` and the weight `w`**: every
component of `stepTerm` (the label of the step, the fields and their measure, the block field, the
state, the formation and the history set) with `F` in the place of the integrand
`stepTermIntegrand` and `w` in the place of the weight `stepTermWeight`.  `stepTerm` is this term
at `F = stepTermIntegrand` and `w = stepTermWeight`; the step on a density (`Density.step`,
`Core/DensityStep.lean`) takes it at a Borel modification of `stepTermIntegrand`, so that it is
defined with no hypothesis. -/
def stepTermOfIntegrand (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
    (w : t.stepTermField c f T Ω R Λ → ℝ≥0) (hw : Measurable w) :
    CoreTerm C G (n + 1) :=
  CoreTerm.ofComponents
    { Field := t.stepTermField c f T Ω R Λ
      measure := t.stepTermMeasure c f T Ω R Λ
      toBlock := t.stepTermToBlock c f T Ω R Λ
      measurable_toBlock := t.measurable_stepTermToBlock c f T Ω R Λ
      integrand := F
      measurable_integrand := hF
      label := t.label.step (.ofCascade Ω R Λ) T.hLR }
    t.Pending
    (t.action.updateCutoff (n + 1) ((t.label.step (.ofCascade Ω R Λ) T.hLR).cutoff (n + 1)))
    (t.stepTermData c f T Ω R Λ)
    (fun y ↦ (t.label.step (.ofCascade Ω R Λ) T.hLR).background c.cubeTest c.historyTests.𝔱
      (t.stepTermData c f T Ω R Λ y))
    (fun y ↦ t.fluct (t.stepTermBase c f T Ω R Λ y))
    (fun y ↦ t.pending (t.stepTermBase c f T Ω R Λ y))
    (fun y ↦ (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryFields c.boundaryParams
      ((t.label.step (.ofCascade Ω R Λ) T.hLR).backgroundField c.cubeTest c.historyTests.𝔱
        (t.stepTermData c f T Ω R Λ y)))
    (t.measurable_stepTermData c f T Ω R Λ)
    ((Label.measurable_background _ _ _).comp (t.measurable_stepTermData c f T Ω R Λ))
    (t.measurable_fluct.comp (t.measurable_stepTermBase c f T Ω R Λ))
    (t.measurable_pending.comp (t.measurable_stepTermBase c f T Ω R Λ))
    ((Label.Formation.measurable_boundaryFields _).comp
      ((Label.measurable_backgroundField _ _ _).comp (t.measurable_stepTermData c f T Ω R Λ)))
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) (t.stepTermHistory c f T hT Ω R Λ)
    (t.measurableSet_stepTermHistory c f T hT Ω R Λ) w hw

/-- **The new term with equal integrands is the same term.** -/
theorem stepTermOfIntegrand_congr {F F' : t.stepTermField c f T Ω R Λ → ℂ} (hF : Measurable F)
    (hF' : Measurable F') (h : F = F') (w : t.stepTermField c f T Ω R Λ → ℝ≥0)
    (hw : Measurable w) :
    t.stepTermOfIntegrand c f T hT Ω R Λ F hF w hw =
      t.stepTermOfIntegrand c f T hT Ω R Λ F' hF' w hw := by
  subst h
  rfl

/-- **The new term `T^{(n+1)}` of `(Ω_{n+1}, 𝖱, Λ_{n+1})`** (Core, `lem:step-term`, the proof,
"The Gaussian weight": the term of the region is "the operation `𝐓_{n+1}` of Definition
`def:step-operation` applied to `χ_{n+1}(Ω_{n+1})e^{𝒲(U_{n+1}) − E + E₀}𝖨`"), for a term `τ_t` of
the order `n` with a component form `f`, a setting `T` of `thm:step-identity` with the reference
families at every data (`HasReferenceFamilies`), a region `Ω_{n+1}`, a set `𝖱`, a threshold `t'`
of the region and a union `Λ_{n+1}`, given that its integrand is Borel
(`measurable_stepTermIntegrand`):

* the label `ℓ_{n+1}` of the step of the choice `ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`, formed from that of
  `τ_t` by the step (`Label.Formation.step`);
* the fields `(φ, V^{out}_n, W, A'^{out})` with the measure `∏_X τ_X ⊗ Haar ⊗ Haar ⊗ Lebesgue`
  (`stepTermField`, `stepTermMeasure`) and the block field `(W, M(V^{out}_n))`
  (`stepTermToBlock`);
* the integrand `stepTermIntegrand`, in the measurable form of the module docstring;
* the data of the new sequence at the fibre (`stepTermData`), the background of the new label at
  them (`Label.background`, with the transport rule of the tests), and the boundary fields of the
  formation at this background;
* the action of `τ_t` with the cut-off function `φ_{n+1}` of the new label (`Label.cutoff`, the
  function which the factor `F_{n+1}` of `thm:step-density` reads), and the fluctuation fields and
  the pending variables of `τ_t` at the fibre point `fibrePoint φ 1` (`stepTermBase`);
* the history set of the fields at which `W ∈ 𝒲` and the inner fields with a history have positive
  measure (`stepTermHistory`);
* the weight of the tests of the step at the outer variable, `W ∈ 𝒲` and `A'^{out} ∈ 𝒜'_out`
  (`stepTermWeight`).

One component is not yet that of the Core, and is owed (ledger): the action (but for `φ_{n+1}`), the
fluctuation fields and the pending variables are the old term's values at the base point
`stepTermBase`; the Core's new term adds the outer variable to the fluctuation fields of the label
and carries the boundary field `𝐇^{(n)}`.

Of the clauses of `IsDensityTerm` on the history, the new term has `hasHistories`
(`HasHistories.newStepTerm`) and carries its integrand on the history set
(`HasHistorySupport.newStepTerm`); `eq:step-term` does not read them
(`HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm`). -/
def stepTerm (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ)) : CoreTerm C G (n + 1) :=
  t.stepTermOfIntegrand c f T hT Ω R Λ (t.stepTermIntegrand c f T hT Ω R t' Λ) hm
    (t.stepTermWeight c f T hT Ω R t' Λ) (t.measurable_stepTermWeight c f T hT Ω R t' Λ)

variable (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))

/-- The labelled term of the new term.  Not a `simp` lemma (it changes the type of the fields
under the dependent projections); use it with `rw`. -/
theorem toDensityTerm_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).toDensityTerm =
      { Field := t.stepTermField c f T Ω R Λ
        measure := t.stepTermMeasure c f T Ω R Λ
        toBlock := t.stepTermToBlock c f T Ω R Λ
        measurable_toBlock := t.measurable_stepTermToBlock c f T Ω R Λ
        integrand := t.stepTermIntegrand c f T hT Ω R t' Λ
        measurable_integrand := hm
        label := t.label.step (.ofCascade Ω R Λ) T.hLR } :=
  rfl

/-- **The label of the new term is the label of the step** of the choice
`ofCascade Ω_{n+1} 𝖱 Λ_{n+1}` (proved through `toDensityTerm_stepTerm`, so that `simp` uses it as a
rewrite). -/
@[simp]
theorem label_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).label = t.label.step (.ofCascade Ω R Λ) T.hLR :=
  congrArg DensityTerm.label (t.toDensityTerm_stepTerm c f T hT Ω R t' Λ hm)

@[simp]
theorem toBlock_stepTerm (y : (t.stepTerm c f T hT Ω R t' Λ hm).Field) :
    (t.stepTerm c f T hT Ω R t' Λ hm).toBlock y = t.stepTermToBlock c f T Ω R Λ y :=
  rfl

@[simp]
theorem integrand_stepTerm (y : (t.stepTerm c f T hT Ω R t' Λ hm).Field) :
    (t.stepTerm c f T hT Ω R t' Λ hm).integrand y = t.stepTermIntegrand c f T hT Ω R t' Λ y :=
  rfl

/-- The measure of the new term is `∏_X τ_X ⊗ Haar ⊗ Haar ⊗ Lebesgue`. -/
theorem measure_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).measure = t.stepTermMeasure c f T Ω R Λ :=
  rfl

/-- **The action of the new term** is that of `τ_t` with the cut-off function `φ_{n+1}` of the new
label (`Label.cutoff`; Core, `thm:step-density`, the proof, "The weight of the action"); its other
data are not yet the action `𝒩` of `eq:step-exponent` (debt #920). -/
@[simp]
theorem action_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).action =
      t.action.updateCutoff (n + 1) ((t.label.step (.ofCascade Ω R Λ) T.hLR).cutoff (n + 1)) :=
  rfl

/-- The new term is formed from `τ_t` by the step of the choice `ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`. -/
@[simp]
theorem formation_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).formation =
      t.formation.step hk (.ofCascade Ω R Λ) T.hLR :=
  rfl

@[simp]
theorem history_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).history = t.stepTermHistory c f T hT Ω R Λ :=
  rfl

/-- The weight of the new term is the tests of the step (`stepTermWeight`). -/
@[simp]
theorem weight_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).weight = t.stepTermWeight c f T hT Ω R t' Λ :=
  rfl

variable (y : (t.stepTerm c f T hT Ω R t' Λ hm).Field)

/-- The data of the new term are those of the new sequence at the fibre. -/
@[simp]
theorem data_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).data y = t.stepTermData c f T Ω R Λ y :=
  rfl

/-- The background of the new term is that of its label at its data. -/
@[simp]
theorem background_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).background y =
      (t.label.step (.ofCascade Ω R Λ) T.hLR).background c.cubeTest c.historyTests.𝔱
        (t.stepTermData c f T Ω R Λ y) :=
  rfl

/-- The background field of the new term is that of its label at its data. -/
theorem backgroundField_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).backgroundField y =
      (t.label.step (.ofCascade Ω R Λ) T.hLR).backgroundField c.cubeTest c.historyTests.𝔱
        (t.stepTermData c f T Ω R Λ y) :=
  rfl

/-- The state of the new term. -/
theorem state_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).state y =
      ⟨t.stepTermData c f T Ω R Λ y, (t.stepTerm c f T hT Ω R t' Λ hm).background y,
        t.fluct (t.stepTermBase c f T Ω R Λ y), t.pending (t.stepTermBase c f T Ω R Λ y),
        (t.stepTerm c f T hT Ω R t' Λ hm).boundaryField y⟩ :=
  rfl

/-- The fluctuation fields of the new term are those of `τ_t` at the fibre point. -/
@[simp]
theorem fluct_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).fluct y = t.fluct (t.stepTermBase c f T Ω R Λ y) := by
  rw [fluct_apply, state_stepTerm]

/-- The pending variables of the new term are those of `τ_t` at the fibre point. -/
@[simp]
theorem pending_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).pending y = t.pending (t.stepTermBase c f T Ω R Λ y) := by
  rw [pending_apply, state_stepTerm]

/-- **The boundary fields of the new term are those of its formation at its background** (the
clause `IsDensityTerm.boundaryField_eq` of `def:other-terms`(ii)), with no hypothesis. -/
theorem boundaryField_stepTerm_eq :
    (t.stepTerm c f T hT Ω R t' Λ hm).boundaryField y =
      (t.stepTerm c f T hT Ω R t' Λ hm).formation.boundaryFields c.boundaryParams
        ((t.stepTerm c f T hT Ω R t' Λ hm).backgroundField y) :=
  rfl

/-- **The background of the new term is the background of its label at its data**
(`HasAxialBackground`, with the transport rule of the tests), with no hypothesis. -/
theorem hasAxialBackground_stepTerm :
    (t.stepTerm c f T hT Ω R t' Λ hm).HasAxialBackground c c.historyTests.𝔱 :=
  fun _ _ ↦ rfl

end CoreTerm

end WilsonLoop

end CoreLean
