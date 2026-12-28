module

public import CoreLean.WilsonLoop.Core.StepInnerGaussian
public import CoreLean.WilsonLoop.Core.StepTestsPass
public import CoreLean.WilsonLoop.Core.StepFieldLocality
public import CoreLean.WilsonLoop.Core.StepFibre

/-!
# The factors of the integrand of a step at a fibre — `lem:step-term`, "The Gaussian weight"

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The Gaussian
weight") writes, at a fibre `(W, V^{out}_n)` of the step identity, the factors of the integrand
over `A` as
`Φ(V_n) e^{-g_n⁻² 𝐆(Γ_{n+1}, V_n)} 𝒥/𝒥|_{A=0} = e^{𝒲(U_{n+1}) − E} exp(-½⟨A, Γ A⟩ + Θ(A))`
"wherever the other factors and `𝟏_reg` do not vanish. Indeed, there `χ_n(Ω_n) ≠ 0`", with `Γ`
positive definite on the inner fields (`thm:unit-lattice`(i)).  This file proves the pieces of
that paragraph at the step of a fibre (`StepIdentitySetting.fibreStep`); their assembly into the
term of a region is `Core/StepTermIntegrand.lean`.

## Main definitions

* `HistoryTests.BoundaryChangeStep.IsExpExponentAtStepField`: a function `Φ` is
  `e^{𝒲(U_n(A)) − E}` at the fields `V_n(A)` of a step at which `χ_n(Ω_n)` does not vanish.
* `HistoryTests.StepIdentitySetting.BackgroundsRegular`: the backgrounds `U_{n+1}` of the fibres lie
  in `𝔘(α)` on the supports of the steps;
  `StepIdentitySetting.InnerFormsPosDef`: `Γ` is positive definite on the inner fields at every
  fibre.
* `HistoryTests.StepIdentitySetting.zetaTestWeight`: the factors
  `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` at a fibre.

## Main statements

* `HistoryTests.BoundaryChangeStep.regionInnerIntegral_congr`: the integral over the inner variable
  reads its function where `χ^{(n)}(Λ)` does not vanish.
* `HistoryTests.StepIdentitySetting.exists_innerFormsPosDef`: `thm:unit-lattice`(i) at every fibre
  whose background lies in `𝔘(α)`.
* `HistoryTests.StepIdentitySetting.stepField_fibreStep_mem_extensions`: the field `eq:step-field`
  of the step of a fibre is the fixed field off the Haar bonds.
* `HistoryTests.StepIdentitySetting.fluctFactor_eq_mul_exp`: the identity of the Gaussian weight
  for the factors of the integrand over `A`.
* `HistoryTests.StepIdentitySetting.stronglyMeasurable_indicator_fluctFactor`,
  `StepIdentitySetting.aestronglyMeasurable_fluctFactor`,
  `StepIdentitySetting.exists_norm_fluctFactor_le`, `StepIdentitySetting.integrableOn_fluctFactor`:
  the factors of the integrand over `A` other than the tests are measurable (extended by `0` off
  the domain, and on it), bounded and integrable on the domain.
* `HistoryTests.StepIdentitySetting.labelTest_stepField_change_ne_zero`: `χ_n(Ω_n) ≠ 0` at the field
  of the step where the integrand of a region does not vanish (`lem:old-tests`(i), (iii) and
  `prop:boundary-change`(iii)).

## Implementation notes

* **`χ_n(Ω_n) ≠ 0` at `V_n(A)`.**  The integral of a region reads the tests at the variable
  `A' = A^in + A'^out`; `prop:boundary-change`(iii) moves them to `A = Ψ_{n+1}(A')`, where the
  tests of the step pass and `lem:old-tests`(i) gives `χ_n(Ω^∼_{n+1}) = 1`.
* **Positivity.**  `Γ` positive definite is the named predicate `InnerFormsPosDef`, which
  `exists_innerFormsPosDef` gives at backgrounds in `𝔘(α)` on the supports (`BackgroundsRegular`).

## References

* Core, `lem:step-term` and its proof ("The Gaussian weight"), `def:step-operation`,
  `def:inner-integral`, `eq:inner-exponent`, `thm:unit-lattice`(i), `lem:old-tests`(i), (iii),
  `prop:boundary-change`(iii).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The inner integral reads its function where `χ^{(n)}(Λ)` does not vanish -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The integral over the inner variable reads its function where `χ^{(n)}_t(Λ)` does not
vanish**: two functions which agree at the fields `A^in + A^out`, `A^out = Ψ_{n+1}(A'^out)` the
outer field, wherever `χ^{(n)}_t(Λ)` does not vanish at the variable `A^in + A'^out`, have the
same integral over the inner variable at `A'^out`. -/
theorem regionInnerIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ≥0∞} {f f' : (S.unitBonds → LieSpace S.P.hG) → E}
    {Aout : σ.outerBonds Λ → LieSpace S.P.hG}
    (h : ∀ Ain, fluctPassProduct hk t
        (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) ≠ 0 →
      f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) =
        f' (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))) :
    S.regionInnerIntegral Λ t f Aout = S.regionInnerIntegral Λ t f' Aout := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun Ain ↦ ?_)
  dsimp only
  rcases eq_or_ne (fluctPassProduct hk t
      (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ)) 0 with hχ | hχ
  · rw [hχ, zero_smul, zero_smul]
  · rw [h Ain hχ]

/-- **The outer factor of a union which is not a region of the cascade vanishes**: its indicator
`𝟏_Λ` is zero (`CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions`). -/
theorem regionOuterFactor_eq_zero_of_notMem_cascadeRegions {R : Finset (C.s (n + 1) hk).Idx}
    (hΛ : Λ ∉ C.cascadeRegions hk σ.region R) (t t' : ℝ≥0∞)
    (X : Finset (C.s (n + 1) hk).Idx) (r : ℝ) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionOuterFactor Λ t t' X R r Aout = 0 := by
  simp [regionOuterFactor, regionChangeWeight,
    CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions hΛ]

/-- **Where the outer factor does not vanish, the outer field lies in the domain**
`g_n ‖A^out‖_∞ ≤ r`: the outer factor carries its indicator. -/
theorem mem_fluctDomain_of_regionOuterFactor_ne_zero {t t' : ℝ≥0∞}
    {X R : Finset (C.s (n + 1) hk).Idx} {r : ℝ} {Aout : σ.outerBonds Λ → LieSpace S.P.hG}
    (h : S.regionOuterFactor Λ t t' X R r Aout ≠ 0) :
    S.outerField Λ Aout ∈ fluctDomain S.P.hG S.g r :=
  Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)

variable [NeZero N]

/-- **`Φ(V_n(A)) = e^{𝒲(U_n(A)) − E}` at the fields of a step at which `χ_n(Ω_n)` does not
vanish** (Core, the proof of `lem:step-term`, "The Gaussian weight": `Φ(V_n) = e^{𝒲(U_n) − E}`
"wherever the other factors do not vanish. Indeed, there `χ_n(Ω_n) ≠ 0`"), for a term `t` of the
order of the step, a field `x` of the term at which its fluctuation fields and pending variables
are read, a radius `r` and a function `Φ` of the gauge fields of `T^{(n)}`: at every fluctuation
`A` with `g_n ‖A‖_∞ ≤ r` at whose field `V_n(A)` (`stepField`) `χ_n(Ω_n)` does not vanish,
`Φ(V_n(A))` is the exponential of the exponent `𝒲 − E` of the term at `U_n(A)`
(`oldBackground`).  It is the hypothesis on `Φ` of the identity of a region at a fibre
(`StepIdentitySetting.centralFactorIn_smul_regionChangeIntegral_eq`); the function `Φ` of a fibre
of a term has it at almost every field of the step
(`CoreTerm.IsDensityTerm.ae_fibreExpExponent_stepField`). -/
def IsExpExponentAtStepField (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (x : t.Field) (r : ℝ) (Φ : GField G (C.cellNum n) → ℂ) : Prop :=
  ∀ A ∈ fluctDomain S.P.hG S.g r, H.labelTest ℓ (S.stepField A) ≠ 0 →
    Φ (S.stepField A) = Complex.exp (t.exponentAt c D x (S.oldBackground A))

end HistoryTests.BoundaryChangeStep

/-! ### The step of a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The steps of the fibres are in the setting of `def:step-setting`, with backgrounds in `𝔘(α)` on their supports** (Core, `thm:unit-lattice`(i),
as the proof of `lem:step-term` applies it at the new background `U_{n+1}`): at every choice `σ`, every field `V^{out}_n`, and every `W ∈ 𝒲`, the step of
the fibre (`fibreStep`), whose background is the minimal configuration `U_{n+1}(W, V^{out}_n)` (`background_fibreStep`), satisfies `IsRegularStep`.  It
gives the positivity of `Γ` on the inner fields at every fibre (`exists_innerFormsPosDef`). -/
def BackgroundsRegular (mw RW : ℕ) (α : ℝ) : Prop :=
  ∀ (σ : ℓ.StepChoice hk) (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier),
    w ∈ T.regularSet σ.region Vout → (T.fibreStep σ w Vout).IsRegularStep mw RW α

/-- **`Γ` is positive definite on the inner fields at every fibre** (Core, `thm:unit-lattice`(i),
as the proof of `lem:step-term` applies it: "with the form `Γ` positive definite on the functions
on `𝖡^in`"): at every choice `σ`, every field `V^{out}_n`, every
`W ∈ 𝒲` and every union `Λ`, the form `Γ` of the step of the fibre (`fibreStep`) is positive
definite on the inner fields of `Λ`.  It holds when the backgrounds of the fibres lie in `𝔘(α)` on
the supports with `M α` small (`exists_innerFormsPosDef`). -/
def InnerFormsPosDef : Prop :=
  ∀ (σ : ℓ.StepChoice hk) (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier),
    w ∈ T.regularSet σ.region Vout → ∀ Λ : Finset (C.r (n + 1) hk).Idx,
      ((T.fibreStep σ w Vout).innerGaussForm Λ).PosDef

variable {T} in
/-- **The field `eq:step-field` of the step of a fibre is the fixed field off the Haar bonds**
(Core, `thm:step-identity`: `V_n` is the fixed field off the Haar distributed bonds of the label):
it is `V^{out}_n` off `𝖻(Ω_{n+1})` (`stepField_mem_extensions`, twice: the field at `A` and the
reference field of the fibre), `V^{out}_n` is the fixed field off its bonds
(`GField.glue_mem_extensions`), and both sets of bonds are Haar bonds
(`Label.stepBonds_subset_haarBonds`). -/
theorem stepField_fibreStep_mem_extensions (σ : ℓ.StepChoice hk)
    (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    (T.fibreStep σ w Vout).stepField A ∈ GField.extensions ℓ.haarBonds T.F := by
  have hB := ℓ.stepBonds_subset_haarBonds σ.region
  have h₁ : (T.fibreStep σ w Vout).stepField A ∈
      GField.extensions ℓ.haarBonds (T.fibreField σ.region w (T.outField σ.region Vout)) :=
    GField.extensions_mono hB _ (stepField_mem_extensions _ _)
  have h₂ : T.fibreField σ.region w (T.outField σ.region Vout) ∈
      GField.extensions ℓ.haarBonds (T.outField σ.region Vout) :=
    GField.extensions_mono hB _ (stepField_mem_extensions _ _)
  have h₃ : T.outField σ.region Vout ∈ GField.extensions ℓ.haarBonds T.F :=
    GField.extensions_mono sdiff_subset _ (GField.glue_mem_extensions _ _ _)
  rw [← GField.extensions_eq_of_mem h₃, ← GField.extensions_eq_of_mem h₂]
  exact h₁

/-- **The factors `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` at a fibre** (Core, `def:step-operation`,
the factors of the measure of `𝐓^{(n+1)}` other than the tests and the Gaussian weight): at a
choice `σ`, a field `W`, a field `V^{out}_n` and a fluctuation `A`, `ζ(Ω^c_{n+1})` at the field
`V_n(A)` of the step of the fibre (`fibreStep`) and the field `(W, M(V^{out}_n))`, times
`χ_n(Ω_n \ Ω^∼_{n+1})` at `V_n(A)`.  They are the factors of the weight `stepFieldWeight` other
than `e^{-g_n⁻² 𝐆}`, and read the outer field only (`zetaTestWeight_innerOuterFluct`). -/
def zetaTestWeight (σ : ℓ.StepChoice hk)
    (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
    (Vout : ℓ.stepOutBonds σ.region → G.carrier)
    (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) : ℝ :=
  H.stepZeta ℓ hk T.g σ.region ((T.fibreStep σ w Vout).stepField A)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
    H.regionTest n hk.le (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge σ.region))
      ((T.fibreStep σ w Vout).stepField A)

variable {T} {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}

/-- **The factors of the integrand over `A` at a fibre, with the Gaussian weight of the step**
(Core, the proof of `lem:step-term`, "The Gaussian weight":
`Φ(V_n) e^{-g_n⁻² 𝐆(Γ_{n+1}, V_n)} 𝒥/𝒥|_{A=0} = e^{𝒲(U_{n+1}) - E} exp(-½⟨A, Γ A⟩ + Θ(A))`):
at a field `W ∈ 𝒲`, a fluctuation `A` of the domain and the coupling `g_n` of the density, for a
function `Φ` which is `e^{𝒲(U_n(A)) - E}` at `V_n(A)` where `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})`
does not vanish, the factors `ζ χ_n e^{-g_n⁻² 𝐆} (𝒥/𝒥|_{A=0}) Φ(V_n(A))` (`fluctFactor`) are
`ζ χ_n e^{𝒲(U_{n+1}) - E} exp(-½⟨A, Γ A⟩ + Θ(A))`, with `Θ = innerExponent` at the field `x` of
the term (`fluctFactor_eq_fibreStep`, `stepGaussian_eq_fibreStep`). -/
theorem fluctFactor_eq_mul_exp (hw : w ∈ T.regularSet σ.region Vout) {t : CoreTerm C G n}
    {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field)
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) (hg : T.g ^ 2 = D.coupling n ^ 2)
    {Φ : GField G (C.cellNum n) → ℂ}
    (hΦ : T.zetaTestWeight σ w Vout A ≠ 0 → Φ ((T.fibreStep σ w Vout).stepField A) =
      Complex.exp (t.exponentAt c D x ((T.fibreStep σ w Vout).oldBackground A))) :
    T.fluctFactor σ.region Φ A w (T.outField σ.region Vout) =
      (T.zetaTestWeight σ w Vout A : ℂ) *
        (Complex.exp (t.exponentAt c D x (T.fibreStep σ w Vout).background) *
          Complex.exp (-((T.fibreStep σ w Vout).gaussForm A : ℂ) / 2 +
            (T.fibreStep σ w Vout).innerExponent t c D x A)) := by
  rw [T.fluctFactor_eq_fibreStep hw]
  rcases eq_or_ne (T.zetaTestWeight σ w Vout A) 0 with h0 | h0
  · rw [zetaTestWeight] at h0
    rw [zetaTestWeight, h0, zero_mul, zero_smul, Complex.ofReal_zero, zero_mul]
  · rw [hΦ h0, ← T.stepGaussian_eq_fibreStep hw x hA hg, Complex.real_smul, zetaTestWeight]
    push_cast
    ring

/-- **`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` at a fibre reads the outer field only** (Core,
`def:step-operation`, where these factors stand outside the inner integral), for a union
`Λ ⊆ Ω^{∼-1}_{n+1}` (`stepZeta_stepField_innerOuterFluct`,
`regionTest_sdiff_unionSites_enlarge_stepField`). -/
theorem zetaTestWeight_innerOuterFluct (hw : w ∈ T.regularSet σ.region Vout)
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ shrink 1 σ.region.1)
    (Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG)
    (Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG) :
    T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ Ain Aout) =
      T.zetaTestWeight σ w Vout (σ.innerOuterFluct H.cubeTest.hG Λ 0 Aout) := by
  rw [zetaTestWeight, zetaTestWeight, T.stepField_fibreStep hw, T.stepField_fibreStep hw,
    H.stepZeta_stepField_innerOuterFluct σ Ain Aout hΛ,
    H.regionTest_sdiff_unionSites_enlarge_stepField,
    H.regionTest_sdiff_unionSites_enlarge_stepField]

/-- **`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` vanishes on the domain where the plaquette tests of
`Ω^{∼2}_{n+1}` fail and `χ_{n+1}(Ω_{n+1})` does not vanish**: the factors of the integrand other
than the tests vanish there (`fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero`, with `Φ = 1`),
and `e^{-g_n⁻² 𝐆}` and the Jacobian ratio do not (`stepJacobianRatio_pos`). -/
theorem zetaTestWeight_eq_zero_of_plaquetteTestProduct_eq_zero
    (hw : w ∈ T.regularSet σ.region Vout)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region)
      (T.fibreField σ.region w (T.outField σ.region Vout)) = 0)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    T.zetaTestWeight σ w Vout A = 0 := by
  have h := T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero σ.region hw hP hχ
    (fun _ ↦ (1 : ℝ)) hA
  rw [fluctFactor, stepFluctFactor, smul_eq_mul, mul_one, stepFieldWeight] at h
  rw [zetaTestWeight, T.stepField_fibreStep hw]
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
    (T.stepJacobianRatio_pos σ.region hw hA).ne')).resolve_right (Real.exp_pos _).ne'

variable (T) in
/-- **The factors of the integrand over `A` other than the tests, on the domain and extended by `0`,
are strongly measurable**, at a field `W ∈ 𝒲` and a field `V^{out}_n`, for a strongly measurable
`Φ`: on the domain they are the weight `stepFieldWeight` times the Jacobian ratio, which are Borel
on `T₃` (`measurable_stepFieldWeight`, `measurable_stepJacobianRatio_domRestrict`), times `Φ` at the
field `eq:step-field` (`measurable_stepField_domRestrict`), read along the slice
`A ↦ ((V^{out}_n, W), A)`; off it they are `0`. -/
theorem stronglyMeasurable_indicator_fluctFactor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ)
    (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout) :
    StronglyMeasurable ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator
      fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) := by
  have hfam := T.isStepReferenceFamily Ω
  have hfield := measurable_stepField_domRestrict T.F T.minimiserSetting (T.W Ω) hfam
    T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl
  have hnew := (measurable_stepNewField_glue (H := H) (hLR := T.hLR) (Ω := Ω) T.F).comp
    (measurable_fst.comp (measurable_subtype_coe (p := (· ∈ H.stepDomain ℓ T.hLR Ω (T.W Ω).sites
      T.V T.F T.ε T.g (H.stepRadius O n)))))
  have hweight : Measurable ((H.stepDomain ℓ T.hLR Ω (T.W Ω).sites T.V T.F T.ε T.g
      (H.stepRadius O n)).domRestrict fun q ↦
        H.stepFieldWeight ℓ Ω T.g
          (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g q.2 q.1.2 (T.outField Ω q.1.1))
          (H.stepNewField ℓ T.hLR Ω q.1.2 (T.outField Ω q.1.1)) *
        H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g q.2 q.1.2 (T.outField Ω q.1.1)) := by
    exact (((H.measurable_stepFieldWeight ℓ T.minimiserSetting Ω T.g).comp
      (hfield.prodMk hnew)).mul (H.measurable_stepJacobianRatio_domRestrict T.minimiserSetting T.F
        (T.W Ω) hfam T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl) :)
  set D := fluctDomain (β := ℓ.regionUnitBonds Ω) H.cubeTest.hG T.g (H.stepRadius O n)
  have hD : MeasurableSet D := measurableSet_fluctDomain _ _
  have hι : Measurable fun A : D ↦ (⟨((Vout, w), A.1), mem_stepDomain.2
      ⟨T.mem_outerDomain.2 hw, A.2⟩⟩ : H.stepDomain ℓ T.hLR Ω (T.W Ω).sites T.V T.F T.ε T.g
        (H.stepRadius O n)) :=
    (measurable_const.prodMk measurable_subtype_coe).subtype_mk
  have h₁ : StronglyMeasurable fun A : D ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout) :=
    ((hweight.comp hι).stronglyMeasurable.smul (hΦ.comp_measurable (hfield.comp hι)) :)
  refine stronglyMeasurable_of_restrict_of_restrict_compl hD ?_ ?_
  · convert h₁ using 1
    funext A
    exact Set.indicator_of_mem A.2 _
  · convert (stronglyMeasurable_const : StronglyMeasurable fun _ : (Dᶜ : Set _) ↦ (0 : E)) using 1
    funext A
    exact Set.indicator_of_notMem A.2 _

variable (T) in
/-- **The factors of the integrand over `A` other than the tests are measurable on the domain**,
at a field `W ∈ 𝒲` and a field `V^{out}_n`, for a strongly measurable `Φ`
(`stronglyMeasurable_indicator_fluctFactor`). -/
theorem aestronglyMeasurable_fluctFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (Ω : ℓ.newRegions hk)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    AEStronglyMeasurable (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout))
      (volume.restrict (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))) :=
  (T.stronglyMeasurable_indicator_fluctFactor hΦ Ω Vout hw).aestronglyMeasurable.congr
    (indicator_ae_eq_restrict (measurableSet_fluctDomain _ _).nullMeasurableSet)

variable (T) in
/-- **The factors of the integrand over `A` other than the tests are bounded on the domain**, for
a bounded function `Φ`, uniformly in the fields `W ∈ 𝒲` and `V^{out}_n`: by
`c_ζ |𝒥 / 𝒥|_{A=0}| c_Φ` (`stepFieldWeight_le_stepZeta`, `stepZeta_le`,
`exists_forall_abs_stepJacobianRatio_le`). -/
theorem exists_norm_fluctFactor_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : GField G (C.cellNum n) → E} (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        ‖T.fluctFactor Ω Φ A w (T.outField Ω Vout)‖ ≤ c := by
  obtain ⟨cΦ, hcΦ⟩ := hΦb
  obtain ⟨cJ, hcJ⟩ := T.exists_forall_abs_stepJacobianRatio_le Ω
  obtain ⟨cζ, hcζ⟩ : ∃ c, ∀ Vn Vn', H.stepZeta ℓ hk T.g Ω Vn Vn' ≤ c :=
    ⟨_, H.stepZeta_le ℓ hk T.g Ω⟩
  refine ⟨cζ * cJ * cΦ, fun Vout w hw A hA ↦ ?_⟩
  have h₀ := H.stepFieldWeight_nonneg ℓ Ω T.g
    (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
    (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))
  have h₁ := (H.stepFieldWeight_le_stepZeta ℓ hk T.g Ω
    (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
    (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))).trans (hcζ _ _)
  have hJ := hcJ Vout w hw A hA
  rw [fluctFactor, stepFluctFactor, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
  exact mul_le_mul (mul_le_mul h₁ hJ (abs_nonneg _) (h₀.trans h₁)) (hcΦ _) (norm_nonneg _)
    (mul_nonneg (h₀.trans h₁) ((abs_nonneg _).trans hJ))

variable (T) in
/-- **The factors of the integrand over `A` other than the tests are integrable on the domain**,
at a field `W ∈ 𝒲` and a field `V^{out}_n`, for a bounded Borel function `Φ`: they are measurable
(`aestronglyMeasurable_fluctFactor`), bounded (`exists_norm_fluctFactor_le`), and the domain is
compact. -/
theorem integrableOn_fluctFactor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
    (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout) :
    IntegrableOn (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout))
      (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) := by
  obtain ⟨c, hc⟩ := T.exists_norm_fluctFactor_le hΦb Ω
  exact IntegrableOn.of_bound (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top
    (T.aestronglyMeasurable_fluctFactor hΦ Ω Vout hw) c
    ((ae_restrict_iff' (measurableSet_fluctDomain _ _)).2
      (Filter.Eventually.of_forall (hc Vout w hw)))

/-- **The tests of the step pass and `χ_n(Ω_n)` does not vanish at the field of the step where the integrand of a region does not
vanish** (Core, the proof of `lem:step-term`, "The Gaussian weight": "Indeed, there
`χ_n(Ω_n) ≠ 0`"), at a field `W ∈ 𝒲` at which `χ_{n+1}(Ω_{n+1}) ≠ 0` and the hypotheses of
`prop:boundary-change` hold at the step of the fibre: at a variable `A' ∈ 𝒜'` at which the weight
of the region does not vanish, with `A = Ψ_{n+1}(A')` in the domain and
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) ≠ 0` at `V_n(A)`.  The tests of the fluctuation and
`χ'^{loc}_n(S_{n+1})` at `A'` are those at `A` (`prop:boundary-change`(iii):
`fluctPassProduct_stepChange`, `fluctFailProduct_stepChange`, `deviationTestProduct_eq`), so that
the tests of the step pass at `V_n(A)` (`stepTestsPass_stepField`), and `χ_n(Ω_n)` is
`χ_n(Ω_n \ Ω^∼_{n+1})` there (`lem:old-tests`(i), `labelTest_eq_regionTest_sdiff`). -/
theorem stepTestsPass_stepField_change {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}
    {A' : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA' : A' ∈ (T.fibreStep σ w Vout).preDomain)
    (hA : (T.fibreStep σ w Vout).change A' ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hne : (T.fibreStep σ w Vout).regionChangeWeight (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R Λ
      ((T.fibreStep σ w Vout).fluct A') ≠ 0)
    (hz : T.zetaTestWeight σ w Vout ((T.fibreStep σ w Vout).change A') ≠ 0) :
    H.StepTestsPass ℓ σ ((T.fibreStep σ w Vout).stepField ((T.fibreStep σ w Vout).change A')) ∧
      H.labelTest ℓ ((T.fibreStep σ w Vout).stepField ((T.fibreStep σ w Vout).change A')) ≠ 0 := by
  have h := T.boundaryChangeHolds hB
  obtain ⟨A, hAA⟩ : ∃ A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG,
      (T.fibreStep σ w Vout).change A' = A := ⟨_, rfl⟩
  rw [hAA] at hA hz ⊢
  have hV' := T.stepField_isStepField σ hw hA
  have e₁ : fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A))
      (ℓ.stepInnerCubes σ \ σ.R) = fluctPassProduct hk (H.ϑ n)
        (fluctMagnitude T.g (ℓ.regionFluct σ.region A')) (ℓ.stepInnerCubes σ \ σ.R) := by
    rw [← hAA]
    exact h.fluctPassProduct_stepChange hS hA' le_rfl sdiff_subset
  have e₂ : fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) σ.R =
      fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A')) σ.R := by
    rw [← hAA]
    exact h.fluctFailProduct_stepChange hS hA' le_rfl σ.R_subset
  have e₃ : H.deviationTestProduct n hk σ.newS
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout)) =
      localDeviationProduct hk H.κs (H.ϑ n) T.g (ℓ.regionFluct σ.region A')
        (T.fibreStep σ w Vout).localisedField (T.fibreStep σ w Vout).referenceField
        (T.fibreStep σ w Vout).testCubes := by
    subst hAA
    exact h.deviationTestProduct_eq hS hA' hV'
  have hweight : H.stepFluctWeight σ.region σ.R (fluctMagnitude T.g (ℓ.regionFluct σ.region A))
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout)) ≠ 0 := by
    change fluctPassProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A))
        (ℓ.stepInnerCubes σ \ σ.R) *
      fluctFailProduct hk (H.ϑ n) (fluctMagnitude T.g (ℓ.regionFluct σ.region A)) σ.R *
      H.deviationTestProduct n hk σ.newS
        (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
          (T.outField σ.region Vout)) ≠ 0
    rw [e₁, e₂, e₃]
    exact right_ne_zero_of_mul hne
  unfold zetaTestWeight at hz
  rw [T.stepField_fibreStep hw] at hz
  have hT := T.stepTestsPass_stepField σ hw hA (Φ := fun _ ↦ (1 : ℝ)) hχ (by
    rw [fluctIntegrand, stepFluctIntegrand, stepFluctFactor, stepFieldWeight]
    refine smul_ne_zero hweight (smul_ne_zero (mul_ne_zero (mul_ne_zero hz (Real.exp_pos _).ne')
      (T.stepJacobianRatio_pos σ.region hw hA).ne') one_ne_zero))
  rw [T.stepField_fibreStep hw]
  refine ⟨hT, ?_⟩
  rw [T.holds.labelTest_eq_regionTest_sdiff T.hyp.numbers hT]
  exact right_ne_zero_of_mul hz

/-- `χ_n(Ω_n)` does not vanish at the field of the step where the integrand of a region does not vanish (`stepTestsPass_stepField_change`). -/
theorem labelTest_stepField_change_ne_zero {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}
    {A' : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA' : A' ∈ (T.fibreStep σ w Vout).preDomain)
    (hA : (T.fibreStep σ w Vout).change A' ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hne : (T.fibreStep σ w Vout).regionChangeWeight (H.ϑ n) t' (ℓ.stepInnerCubes σ \ σ.R) σ.R Λ
      ((T.fibreStep σ w Vout).fluct A') ≠ 0)
    (hz : T.zetaTestWeight σ w Vout ((T.fibreStep σ w Vout).change A') ≠ 0) :
    H.labelTest ℓ ((T.fibreStep σ w Vout).stepField ((T.fibreStep σ w Vout).change A')) ≠ 0 :=
  (T.stepTestsPass_stepField_change hB hw hS hχ hA' hA hne hz).2

/-- **Where the factors of the integrand over `A` other than the tests do not vanish, neither do
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1})` and `Φ` at the field `V_n(A)` of the step.** -/
theorem zetaTestWeight_ne_zero_of_fluctFactor_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hw : w ∈ T.regularSet σ.region Vout) {Φ : GField G (C.cellNum n) → E}
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (h : T.fluctFactor σ.region Φ A w (T.outField σ.region Vout) ≠ 0) :
    T.zetaTestWeight σ w Vout A ≠ 0 ∧ Φ ((T.fibreStep σ w Vout).stepField A) ≠ 0 := by
  rw [fluctFactor, stepFluctFactor, smul_ne_zero_iff, stepFieldWeight] at h
  rw [zetaTestWeight, T.stepField_fibreStep hw]
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h.1), h.2⟩

end HistoryTests.StepIdentitySetting

namespace HistoryTests.StepIdentitySetting

variable [NeZero N]

/-- **`Γ` is positive definite on the inner fields at every fibre whose background lies in `𝔘(α)` on the support** (Core, `thm:unit-lattice`(i), as the
proof of `lem:step-term` applies it: "with the form `Γ` positive definite on the functions on `𝖡^in`"): for a connected `G`, an odd `L ≥ 3`, and a
logarithm radius `r` there are `M_c`, `m₁`, `R₁`, and `a₉ > 0`, depending on `L`, `G`, and `r` only, such that in every setting of `thm:step-identity` with
the scale factor `L`, the radius `r`, and the block size `M ≥ M_c` which satisfies `BackgroundsRegular` with `0 < α`, `M α ≤ a₉`, and
`(24 + 5R₁)L^{m₁} ≤ L^{m_w}`, the form `Γ` of the step of every fibre is positive definite on the inner fields of every union `Λ` (`InnerFormsPosDef`;
`BoundaryChangeStep.exists_posDef_unitRealForm`). -/
theorem exists_innerFormsPosDef [ConnectedSpace G.carrier] {r : ℝ} (hr₀ : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL3 : 3 ≤ L) (hLo : Odd L) :
    ∃ (Mc m₁ R₁ : ℕ) (a₉ : ℝ), 0 < a₉ ∧
      ∀ {C : CubeSystem} {H : HistoryTests C G} {O : OldTestsConstants} {r' : ℝ} {L' : ℕ}
        {K : MinimiserConstants G r' L'} {hr : G.IsLogRadius r'} {hG' : G.LieInput} {eMc n : ℕ}
        {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG' eMc ℓ hk),
        C.L = L → H.cubeTest.r = r → Mc ≤ C.M → ∀ {mw RW : ℕ}, (24 + 5 * R₁) * C.L ^ m₁ ≤ C.L ^ mw →
        ∀ {α : ℝ}, 0 < α → (C.M : ℝ) * α ≤ a₉ → T.BackgroundsRegular mw RW α → T.InnerFormsPosDef := by
  obtain ⟨Mc, m₁, R₁, a₉, ha₉, h⟩ := BoundaryChangeStep.exists_posDef_unitRealForm (N := N) hr₀ hG L hL3 hLo
  exact ⟨Mc, m₁, R₁, a₉, ha₉, fun T hL hr' hM _ _ hmw _ hα hMα hU σ Vout w hw Λ ↦ h (T.fibreStep σ w Vout) hL hr' hM hmw hα hMα (hU σ Vout w hw)
    (σ.innerBonds Λ) (σ.innerBonds_subset_stepUnitBonds Λ)⟩

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
