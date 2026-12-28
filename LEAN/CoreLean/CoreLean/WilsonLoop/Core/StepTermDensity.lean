module

public import CoreLean.WilsonLoop.Core.StepChangeMeasurability
public import CoreLean.WilsonLoop.Core.StepTermIntegrand
public import CoreLean.WilsonLoop.Core.TermConstruction

@[expose] public section

/-!
# The new term `T^{(n+1)}` of a region of the step — `lem:step-term`

The step of a term `τ_t` of a density of the order `n` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`) is a sum over the regions `Ω_{n+1}`,
the sets `𝖱` and the unions `Λ_{n+1}` of terms of the order `n + 1`: the operation `𝐓_{n+1}` of
`def:step-operation` applied to `χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀(Ω_{n+1})} 𝖨`, with the
fields of the components of `Z_n` (`∏_X τ_X`), the field `V^{out}_n` (Haar), the field `W` on
`𝖼(Ω_{n+1})` (Haar, with `𝟏_reg`) and the outer variable `A'^{out}` (Lebesgue on `𝒜'_out`).
This file builds that term as a `CoreTerm` of the order `n + 1`, with the label `ℓ_{n+1}` of the
step, its formation, and the data and background of the new sequence.

## Main definitions

* `HistoryTests.StepIdentitySetting.stepTermIntegrand`: at a fibre `(W, V^{out}_n)` of the setting
  of `thm:step-identity` and an outer variable `A'^{out}`, the function under the operation of the
  new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`: `𝟏_reg 𝟏_{𝒜'_out} χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` times the
  outer factor (`|det DΨ_{n+1}|` and the tests of the outer variable) times the integral over the
  inner variable of the factors of the integrand over `A` of the old term.
* `CoreTerm.stepTermField`: the fields `(φ, V^{out}_n, W, A'^{out})` of the new term;
  `CoreTerm.stepTermIntegrand`: its integrand, `stepTermIntegrand` at the setting of the fibre of
  `φ` with `Φ` of the fibre (`fibreExpExponent`).
* `CoreTerm.stepTerm`: **the new term `T^{(n+1)}` of `(Ω_{n+1}, 𝖱, Λ_{n+1})`**, a `CoreTerm` of the
  order `n + 1` (`CoreTerm.ofComponents`).

## Main statements

* `CoreTerm.measurable_stepTermIntegrand`: the integrand of the new term is Borel, under the
  hypotheses of `prop:boundary-change` (which make `Ψ_{n+1}` differentiable on `𝒜'`).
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
  action, the fluctuation fields and the pending variables are those of the old term at the fibre
  point `fibrePoint φ 1` (under `StateLocal` the same at every point of the fibre), as in the lift
  of `𝐑` (`CoreTerm.rOperationCoreTerm`); the Core's new term adds the outer variable and the
  boundary field `𝐇^{(n)}` to the label's fluctuation and boundary data (ledger).
* **The history set** is the set of the fields at which `W ∈ 𝒲` (the factor `𝟏_reg` of the Core's
  `𝐓_{n+1}`), on which the integrand is carried.  It does not ask the clauses `def:history`(ii)(b),
  (c), so `IsDensityTerm.hasHistory_of_mem` fails for it; the set planned in `Core/Density.lean`
  (the fields whose fibre of good inner fields has positive measure) is owed.  No clause of
  `IsDensityTerm` is claimed for the new term.
* **Comparing with the old term.**  As for `CoreTerm.rOperationCoreTerm`, compare the components
  of the new term with those of `τ_t` through the `simp` lemmas `data_stepTerm`, ..., never by
  `rfl`.

## References

* Core, `lem:step-term` and its proof, `def:step-operation`, `eq:step-operation`,
  `prop:boundary-change`, `def:history`(ii), `def:density`.
-/

open Finset MeasureTheory

open scoped ENNReal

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

/-- Off `𝒲` the function under the operation of the new term vanishes (`𝟏_reg`). -/
theorem stepTermIntegrand_of_notMem_regularSet (hw : w ∉ T.regularSet Ω Vout) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  rw [stepTermIntegrand, ite_eq_right fun h ↦ hw h.1]

/-- Off `𝒜'_out` the function under the operation of the new term vanishes. -/
theorem stepTermIntegrand_of_notMem_outerPreDomain
    (hA : Aout ∉ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  rw [stepTermIntegrand, ite_eq_right fun h ↦ hA h.2]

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

end HistoryTests.StepIdentitySetting

/-! ### The new term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (D : DensityCouplings N C) (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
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
`Φ` of the fibre (`fibreExpExponent`). -/
def stepTermIntegrand (y : t.stepTermField c f T Ω R Λ) : ℂ :=
  (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ
    (f.fibreExpExponent c D (stepTermFibre y)) (stepTermW y) (stepTermVout y) (stepTermAout y)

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

/-- The fields of the new term at which `W ∈ 𝒲` (the factor `𝟏_reg` of `𝐓_{n+1}`): its history
set. -/
def stepTermHistory : Set (t.stepTermField c f T Ω R Λ) :=
  {y | stepTermW y ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
    (f.fibreData (stepTermFibre y)) T.ε (stepTermOutField y)}

/-- The history set of the new term is a Borel set (`measurableSet_stepRegularSet_comp`). -/
theorem measurableSet_stepTermHistory : MeasurableSet (t.stepTermHistory c f T Ω R Λ) :=
  c.historyTests.measurableSet_stepRegularSet_comp (T.W Ω).sites T.ε
    (f.measurable_fibreData.comp measurable_stepTermFibre) measurable_stepTermW
    measurable_stepTermOutField

/-! ### The measurability of the integrand -/

/-- The reference field `V_n(0; W, V^{out}_n)` of the fibre of a field of the new term (the field
`eq:step-field` at `A = 0`, `StepIdentitySetting.fibreField` of the setting of the fibre of
`φ`). -/
abbrev stepTermFibreField (y : t.stepTermField c f T Ω R Λ) : GField G (C.cellNum n) :=
  c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y)) T.g 0
    (stepTermW y) (stepTermOutField y)

/-- **The fields of the new term at which its integrand can be nonzero**: those of the history set
(`W ∈ 𝒲`) at which the plaquette tests of `Ω^{∼2}_{n+1}` do not vanish at the reference field of
the fibre (so that the hypotheses of `prop:boundary-change` hold at the step of the fibre) and
`A'^{out} ∈ 𝒜'_out`. -/
def stepTermSupport : Set (t.stepTermField c f T Ω R Λ) :=
  t.stepTermHistory c f T Ω R Λ ∩
    {y | c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
        (t.stepTermFibreField c f T Ω R Λ y) ≠ 0 ∧
      stepTermAout y ∈ ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ)
        (stepTermW y) (stepTermVout y)).outerPreDomain Λ}

variable {t c D f T hT Ω R t' Λ} in
/-- **Off `stepTermSupport` the integrand of the new term vanishes**
(`stepTermIntegrand_of_notMem_regularSet`,
`stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero`,
`stepTermIntegrand_of_notMem_outerPreDomain`). -/
theorem stepTermIntegrand_eq_zero_of_notMem {y : t.stepTermField c f T Ω R Λ}
    (hy : y ∉ t.stepTermSupport c f T hT Ω R Λ) :
    t.stepTermIntegrand c D f T hT Ω R t' Λ y = 0 := by
  by_cases hw : y ∈ t.stepTermHistory c f T Ω R Λ
  swap
  · exact StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet hw
  by_cases hP : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
      (t.stepTermFibreField c f T Ω R Λ y) = 0
  · exact StepIdentitySetting.stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP
  exact StepIdentitySetting.stepTermIntegrand_of_notMem_outerPreDomain fun hA ↦ hy ⟨hw, hP, hA⟩

variable {S : DensitySpaces N C}

/-- **The support of the new term is a Borel set**: the history set is
(`measurableSet_stepTermHistory`), and on it the reference field of the fibre is Borel
(`measurable_stepField_comp`), hence so are the plaquette tests and `𝒜'_out`
(`measurableSet_outerPreDomain_comp`). -/
theorem measurableSet_stepTermSupport : MeasurableSet (t.stepTermSupport c f T hT Ω R Λ) := by
  set Q := t.stepTermHistory c f T Ω R Λ
  have hwt : ∀ y : Q, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) := fun y ↦ y.2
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
  have hP : MeasurableSet {y : Q | c.historyTests.plaquetteTestProduct n hk
      (t.label.stepTestRegion Ω) (t.stepTermFibreField c f T Ω R Λ y.1) ≠ 0} :=
    ((c.historyTests.cubeTest.measurable_testProduct (n + 1) hk _ _).comp
      ((measurable_stepAverage _ _ _ _).comp hVn)) (measurableSet_singleton 0).compl
  have hA : MeasurableSet {y : Q | stepTermAout y.1 ∈
      ((T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).withData (f.fibreData (stepTermFibre y.1))
        (t.stepTermFibreField c f T Ω R Λ y.1)).outerPreDomain Λ} :=
    (T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).measurableSet_outerPreDomain_comp
      T.minimiserSetting hV hVn (measurable_stepTermAout.comp measurable_subtype_coe)
  have e : t.stepTermSupport c f T hT Ω R Λ = Subtype.val '' ({y : Q |
      c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
        (t.stepTermFibreField c f T Ω R Λ y.1) ≠ 0} ∩ {y : Q | stepTermAout y.1 ∈
      ((T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).withData (f.fibreData (stepTermFibre y.1))
        (t.stepTermFibreField c f T Ω R Λ y.1)).outerPreDomain Λ}) := by
    ext y
    exact ⟨fun h ↦ ⟨⟨y, h.1⟩, ⟨h.2.1, h.2.2⟩, rfl⟩, fun ⟨z, hz, e⟩ ↦ e ▸ ⟨z.2, hz.1, hz.2⟩⟩
  rw [e]
  exact (measurableSet_stepTermHistory t c f T Ω R Λ).subtype_image (hP.inter hA)

variable {t c D f T hT Ω R t' Λ} in
/-- **The factors of the integrand over `A` of the old term, on the domain and extended by `0`, are
Borel jointly in the fields of the new term and the fluctuation**, on the fields at which the case
of a step holds and `W ∈ 𝒲` (`measurable_stepFluctFactor_comp`, with `Φ` of the fibre Borel,
`IsDensityTerm.measurable_fibreExpExponent`). -/
private theorem measurable_fluctFactor_indicator (ht : t.IsDensityTerm c D S)
    {P : Set (t.stepTermField c f T Ω R Λ)}
    (hfam : ∀ y : P, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1))
    (hwt : ∀ y : P, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1)) :
    Measurable (Function.uncurry fun (y : P) (A : t.label.regionUnitBonds Ω →
        LieSpace c.historyTests.cubeTest.hG) ↦
      (fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
        (fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
          (f.fibreData (stepTermFibre y.1)) T.g (f.fibreExpExponent c D (stepTermFibre y.1)) A
          (stepTermW y.1) (stepTermOutField y.1))
        A) := by
  set F := fun (y : P) (A : t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG) ↦
    (fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
      (fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y.1)) T.g (f.fibreExpExponent c D (stepTermFibre y.1)) A
        (stepTermW y.1) (stepTermOutField y.1))
      A with hF
  set s : Set (P × (t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG)) :=
    {p | p.2 ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)}
  have hs : MeasurableSet s := measurable_snd (measurableSet_fluctDomain _ _)
  have hval : Measurable fun p : s ↦ p.1.1.1 :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
  have hΦ : Measurable (Function.uncurry fun p : s ↦
      f.fibreExpExponent c D (stepTermFibre p.1.1.1)) :=
    (ht.measurable_fibreExpExponent f).comp (f := fun q : s × GField G (C.cellNum n) ↦ (stepTermFibre q.1.1.1.1, q.2))
      (((measurable_stepTermFibre.comp hval).comp measurable_fst).prodMk measurable_snd)
  have hfam' : ∀ p : s, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre p.1.1.1)) T.ε (stepTermOutField p.1.1.1) :=
    fun p ↦ hfam p.1.1
  have hwt' : ∀ p : s, stepTermW p.1.1.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω
      (T.W Ω).sites (f.fibreData (stepTermFibre p.1.1.1)) T.ε (stepTermOutField p.1.1.1) :=
    fun p ↦ hwt p.1.1
  have hAt : ∀ p : s, p.1.2 ∈
      fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n) := fun p ↦ p.2
  have h₁ : Measurable fun p : s ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre p.1.1.1)) T.g (f.fibreExpExponent c D (stepTermFibre p.1.1.1))
      p.1.2 (stepTermW p.1.1.1) (stepTermOutField p.1.1.1) :=
    c.historyTests.measurable_stepFluctFactor_comp T.minimiserSetting (T.W Ω) hfam' hwt'
      (f.measurable_fibreData.comp (measurable_stepTermFibre.comp hval))
      (measurable_stepTermW.comp hval) (measurable_stepTermOutField.comp hval)
      (measurable_snd.comp measurable_subtype_coe) T.hyp.mul_stepRadius_le T.hyp.g_pos.le
      (c.historyTests.stepRadius_nonneg O n) le_rfl hAt hΦ
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have e : s.domRestrict (Function.uncurry F) = fun p : s ↦ c.historyTests.stepFluctFactor
        t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre p.1.1.1)) T.g
        (f.fibreExpExponent c D (stepTermFibre p.1.1.1)) p.1.2 (stepTermW p.1.1.1)
        (stepTermOutField p.1.1.1) := by
      funext p
      simp only [Set.domRestrict_apply, Function.uncurry, hF]
      exact Set.indicator_of_mem (s := fluctDomain c.historyTests.cubeTest.hG T.g
        (c.historyTests.stepRadius O n)) p.2 _
    rw [e]
    exact h₁
  · have e : sᶜ.domRestrict (Function.uncurry F) = fun _ ↦ (0 : ℂ) := by
      funext p
      simp only [Set.domRestrict_apply, Function.uncurry, hF]
      exact Set.indicator_of_notMem (s := fluctDomain c.historyTests.cubeTest.hG T.g
        (c.historyTests.stepRadius O n)) p.2 _
    rw [e]
    exact measurable_const

variable {t c D f T hT Ω R t' Λ} in
/-- **The integrand of the new term is Borel on its support** (`stepTermSupport`): there the
hypotheses of `prop:boundary-change` hold at the step of the fibre (`hyp_toBoundaryChangeStep`),
so that `Ψ_{n+1}` is differentiable on `𝒜'` (`BoundaryChangeConstants.Holds.isDiffeomorphOn`), and
the factors are Borel in the data of the fibre and its reference field
(the step of the fibre is `BoundaryChangeStep.withData` at them, by definition;
`measurable_stepOuterWeight_comp`, `measurable_regionOuterFactor_comp`,
`measurable_regionInnerIntegral_comp`). -/
theorem measurable_domRestrict_stepTermIntegrand (ht : t.IsDensityTerm c D S)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) :
    Measurable ((t.stepTermSupport c f T hT Ω R Λ).domRestrict
      (t.stepTermIntegrand c D f T hT Ω R t' Λ)) := by
  set P := t.stepTermSupport c f T hT Ω R Λ
  have hval : Measurable fun y : P ↦ y.1 := measurable_subtype_coe
  have hV : Measurable fun y : P ↦ f.fibreData (stepTermFibre y.1) :=
    f.measurable_fibreData.comp (measurable_stepTermFibre.comp hval)
  have hw : Measurable fun y : P ↦ stepTermW y.1 := measurable_stepTermW.comp hval
  have hVo : Measurable fun y : P ↦ stepTermOutField y.1 := measurable_stepTermOutField.comp hval
  have hAout : Measurable fun y : P ↦ stepTermAout y.1 := measurable_stepTermAout.comp hval
  have hwt : ∀ y : P, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) := fun y ↦ y.2.1
  have hfam : ∀ y : P, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) :=
    fun y ↦ hT _ _ Ω (stepTermVout y.1)
  have hVn : Measurable fun y : P ↦ t.stepTermFibreField c f T Ω R Λ y.1 :=
    c.historyTests.measurable_stepField_comp T.minimiserSetting (T.W Ω) hfam hwt hV hw hVo
      measurable_const T.hyp.mul_stepRadius_le T.hyp.g_pos.le
      (c.historyTests.stepRadius_nonneg O n) le_rfl
      fun _ ↦ zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n)
  have hOW : Measurable fun y : P ↦ c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.g (stepTermW y.1) (stepTermOutField y.1) :=
    c.historyTests.measurable_stepOuterWeight_comp T.minimiserSetting (T.W Ω) hfam hwt hV hw hVo
      T.g
  set S₀ := T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1
  have hd : ∀ y : P, DifferentiableAt ℝ (c.historyTests.stepChange S₀.P t.label (.ofCascade Ω R Λ)
      S₀.hLR S₀.W.sites (f.fibreData (stepTermFibre y.1)) (t.stepTermFibreField c f T Ω R Λ y.1)
      S₀.g)
      (extendFluct S₀.P.hG ((Label.StepChoice.ofCascade Ω R Λ).outerBonds_subset_stepUnitBonds Λ)
        (stepTermAout y.1)) :=
    fun y ↦ by
      have hS := (T.componentFibre hT f (stepTermFibre y.1)).hyp_toBoundaryChangeStep
        (.ofCascade Ω R Λ) ((T.componentFibre hT f (stepTermFibre y.1)).boundaryChangeParams hN _
          hΛn) y.2.1 y.2.2.1
      have h := (T.boundaryChangeHolds hB).isDiffeomorphOn _ hS
      exact (h.contDiffOn.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds y.2.2.2)
  have hOF : Measurable fun y : P ↦ (S₀.withData (f.fibreData (stepTermFibre y.1))
      (t.stepTermFibreField c f T Ω R Λ y.1)).regionOuterFactor Λ (c.historyTests.ϑ n) t'
        (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y.1) :=
    S₀.measurable_regionOuterFactor_comp T.minimiserSetting hV hVn (Λ := Λ) (c.historyTests.ϑ n) t'
      (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) hAout hd
  have hII : Measurable fun y : P ↦ (S₀.withData (f.fibreData (stepTermFibre y.1))
      (t.stepTermFibreField c f T Ω R Λ y.1)).regionInnerIntegral Λ (c.historyTests.ϑ n)
        ((fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
          fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
            (f.fibreData (stepTermFibre y.1)) T.g (f.fibreExpExponent c D (stepTermFibre y.1)) A
            (stepTermW y.1) (stepTermOutField y.1))
        (stepTermAout y.1) :=
    S₀.measurable_regionInnerIntegral_comp T.minimiserSetting hV hVn (Λ := Λ) (c.historyTests.ϑ n)
      (measurable_fluctFactor_indicator ht hfam hwt) hAout
  have e : P.domRestrict (t.stepTermIntegrand c D f T hT Ω R t' Λ) = fun y : P ↦
      (c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
          (f.fibreData (stepTermFibre y.1)) T.g (stepTermW y.1) (stepTermOutField y.1) *
        (S₀.withData (f.fibreData (stepTermFibre y.1))
          (t.stepTermFibreField c f T Ω R Λ y.1)).regionOuterFactor Λ (c.historyTests.ϑ n) t'
          (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y.1)) •
      (S₀.withData (f.fibreData (stepTermFibre y.1))
        (t.stepTermFibreField c f T Ω R Λ y.1)).regionInnerIntegral Λ (c.historyTests.ϑ n)
        ((fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
          fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
            (f.fibreData (stepTermFibre y.1)) T.g (f.fibreExpExponent c D (stepTermFibre y.1)) A
            (stepTermW y.1) (stepTermOutField y.1))
        (stepTermAout y.1) :=
    funext fun y ↦ StepIdentitySetting.stepTermIntegrand_of_mem
      (T := T.componentFibre hT f (stepTermFibre y.1)) y.2.1 y.2.2.2
  rw [e]
  exact (hOW.mul hOF).smul hII

/-- **The integrand of the new term is Borel** (Core, implicit in `lem:step-term`: the new term is a
term of a density), for a term of a density, under the hypotheses of `prop:boundary-change`
(`IsBoundaryChangeConstants`, `BoundaryChangeNumbers`, `Λ_n ⊆ W(Ω_{n+1})`): it vanishes off its
support (`stepTermIntegrand_eq_zero_of_notMem`), a Borel set (`measurableSet_stepTermSupport`), on
which it is Borel (`measurable_domRestrict_stepTermIntegrand`). -/
theorem measurable_stepTermIntegrand (ht : t.IsDensityTerm c D S) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) :
    Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ) :=
  measurable_of_restrict_of_restrict_compl (t.measurableSet_stepTermSupport c f T hT Ω R Λ)
    (measurable_domRestrict_stepTermIntegrand ht hB hN hΛn)
    (by
      convert (measurable_const : Measurable fun _ : ((t.stepTermSupport c f T hT Ω R Λ)ᶜ :
        Set _) ↦ (0 : ℂ)) using 2 with y
      exact stepTermIntegrand_eq_zero_of_notMem y.2)

/-! ### The term -/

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
* the action, the fluctuation fields and the pending variables of `τ_t` at the fibre point
  `fibrePoint φ 1` (`stepTermBase`);
* the history set of the fields at which `W ∈ 𝒲` (`stepTermHistory`).

Two components are not yet those of the Core, and both are owed (ledger):

* the action, the fluctuation fields and the pending variables are the old term's values at the
  base point `stepTermBase`; the Core's new term adds the outer variable to the fluctuation fields
  of the label and carries the boundary field `𝐇^{(n)}`;
* the history set `{W ∈ 𝒲}` does not ask the clauses `def:history`(ii)(b),(c) (a field `V_n` whose
  old data have a history with `χ_n ≠ 0`, and the tests (i),(iii) of `Ω^{∼2}_{n+1}` passing at
  it), so `IsDensityTerm.hasHistory_of_mem` fails for it.  The set planned in `Core/Density.lean`
  (the fields whose fibre of good inner fields has positive measure, Core l.15036) is still to be
  adopted.

So no clause of `IsDensityTerm` is claimed for the new term; eq:step-term does not read them
(`IsDensityTerm.complexIntegral_eq_sum_complexIntegral_stepTerm`). -/
def stepTerm (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ)) : CoreTerm C G (n + 1) :=
  CoreTerm.ofComponents
    { Field := t.stepTermField c f T Ω R Λ
      measure := t.stepTermMeasure c f T Ω R Λ
      toBlock := t.stepTermToBlock c f T Ω R Λ
      measurable_toBlock := t.measurable_stepTermToBlock c f T Ω R Λ
      integrand := t.stepTermIntegrand c D f T hT Ω R t' Λ
      measurable_integrand := hm
      label := t.label.step (.ofCascade Ω R Λ) T.hLR }
    t.Pending t.action (t.stepTermData c f T Ω R Λ)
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
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR) (t.stepTermHistory c f T Ω R Λ)
    (t.measurableSet_stepTermHistory c f T Ω R Λ)

variable (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ))

/-- The labelled term of the new term.  Not a `simp` lemma (it changes the type of the fields
under the dependent projections); use it with `rw`. -/
theorem toDensityTerm_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).toDensityTerm =
      { Field := t.stepTermField c f T Ω R Λ
        measure := t.stepTermMeasure c f T Ω R Λ
        toBlock := t.stepTermToBlock c f T Ω R Λ
        measurable_toBlock := t.measurable_stepTermToBlock c f T Ω R Λ
        integrand := t.stepTermIntegrand c D f T hT Ω R t' Λ
        measurable_integrand := hm
        label := t.label.step (.ofCascade Ω R Λ) T.hLR } :=
  rfl

/-- **The label of the new term is the label of the step** of the choice
`ofCascade Ω_{n+1} 𝖱 Λ_{n+1}` (proved through `toDensityTerm_stepTerm`, so that `simp` uses it as a
rewrite). -/
@[simp]
theorem label_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).label = t.label.step (.ofCascade Ω R Λ) T.hLR :=
  congrArg DensityTerm.label (t.toDensityTerm_stepTerm c D f T hT Ω R t' Λ hm)

@[simp]
theorem toBlock_stepTerm (y : (t.stepTerm c D f T hT Ω R t' Λ hm).Field) :
    (t.stepTerm c D f T hT Ω R t' Λ hm).toBlock y = t.stepTermToBlock c f T Ω R Λ y :=
  rfl

@[simp]
theorem integrand_stepTerm (y : (t.stepTerm c D f T hT Ω R t' Λ hm).Field) :
    (t.stepTerm c D f T hT Ω R t' Λ hm).integrand y = t.stepTermIntegrand c D f T hT Ω R t' Λ y :=
  rfl

/-- The measure of the new term is `∏_X τ_X ⊗ Haar ⊗ Haar ⊗ Lebesgue`. -/
theorem measure_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).measure = t.stepTermMeasure c f T Ω R Λ :=
  rfl

@[simp]
theorem action_stepTerm : (t.stepTerm c D f T hT Ω R t' Λ hm).action = t.action :=
  rfl

/-- The new term is formed from `τ_t` by the step of the choice `ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`. -/
@[simp]
theorem formation_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).formation =
      t.formation.step hk (.ofCascade Ω R Λ) T.hLR :=
  rfl

@[simp]
theorem history_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).history = t.stepTermHistory c f T Ω R Λ :=
  rfl

/-- A field of the new term is in its history set iff `W ∈ 𝒲` at the fibre. -/
theorem mem_history_stepTerm {y : t.stepTermField c f T Ω R Λ} :
    (y : (t.stepTerm c D f T hT Ω R t' Λ hm).Field) ∈ (t.stepTerm c D f T hT Ω R t' Λ hm).history ↔
      stepTermW y ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y)) T.ε (stepTermOutField y) :=
  Iff.rfl

variable (y : (t.stepTerm c D f T hT Ω R t' Λ hm).Field)

/-- The data of the new term are those of the new sequence at the fibre. -/
@[simp]
theorem data_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).data y = t.stepTermData c f T Ω R Λ y :=
  rfl

/-- The background of the new term is that of its label at its data. -/
@[simp]
theorem background_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).background y =
      (t.label.step (.ofCascade Ω R Λ) T.hLR).background c.cubeTest c.historyTests.𝔱
        (t.stepTermData c f T Ω R Λ y) :=
  rfl

/-- The background field of the new term is that of its label at its data. -/
theorem backgroundField_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).backgroundField y =
      (t.label.step (.ofCascade Ω R Λ) T.hLR).backgroundField c.cubeTest c.historyTests.𝔱
        (t.stepTermData c f T Ω R Λ y) :=
  rfl

/-- The state of the new term. -/
theorem state_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).state y =
      ⟨t.stepTermData c f T Ω R Λ y, (t.stepTerm c D f T hT Ω R t' Λ hm).background y,
        t.fluct (t.stepTermBase c f T Ω R Λ y), t.pending (t.stepTermBase c f T Ω R Λ y),
        (t.stepTerm c D f T hT Ω R t' Λ hm).boundaryField y⟩ :=
  rfl

/-- The fluctuation fields of the new term are those of `τ_t` at the fibre point. -/
@[simp]
theorem fluct_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).fluct y = t.fluct (t.stepTermBase c f T Ω R Λ y) := by
  rw [fluct_apply, state_stepTerm]

/-- The pending variables of the new term are those of `τ_t` at the fibre point. -/
@[simp]
theorem pending_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).pending y = t.pending (t.stepTermBase c f T Ω R Λ y) := by
  rw [pending_apply, state_stepTerm]

/-- **The boundary fields of the new term are those of its formation at its background** (the
clause `IsDensityTerm.boundaryField_eq` of `def:other-terms`(ii)), with no hypothesis. -/
theorem boundaryField_stepTerm_eq :
    (t.stepTerm c D f T hT Ω R t' Λ hm).boundaryField y =
      (t.stepTerm c D f T hT Ω R t' Λ hm).formation.boundaryFields c.boundaryParams
        ((t.stepTerm c D f T hT Ω R t' Λ hm).backgroundField y) :=
  rfl

/-- **The background of the new term is the background of its label at its data**
(`HasAxialBackground`, with the transport rule of the tests), with no hypothesis. -/
theorem hasAxialBackground_stepTerm :
    (t.stepTerm c D f T hT Ω R t' Λ hm).HasAxialBackground c c.historyTests.𝔱 :=
  fun _ _ ↦ rfl

end CoreTerm

end WilsonLoop

end CoreLean
