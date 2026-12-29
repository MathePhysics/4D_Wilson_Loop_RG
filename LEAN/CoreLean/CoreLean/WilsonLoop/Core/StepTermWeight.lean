module

public import CoreLean.WilsonLoop.Core.StepInnerHistory
public import CoreLean.WilsonLoop.Core.StepWeightIdentity

@[expose] public section

/-!
# The integrand of the new term is its weight times an exponential

Core, `eq:step-operation` and the proof of `thm:step-density`: at almost every field of the new term with `χ_{n+1}(Ω_{n+1}) ≠ 0` the function under the
operation of the step is the product of the weights of the components of `Z_{n+1}` (`LocalWeights.step`, `LocalWeights.gauss`) and of the exponential of
`E₀ + log z^{(n)}_out + 𝒲(U_{n+1}) − E + 𝒥 + 𝔕(A^out) + 𝔚(A', 𝐇) + ∑_b 𝗃_b(A'(b), 𝐇(b))` (`eq:step-exponent`).

* `CoreTerm.stepLocalWeights`: the local factors of the new term, and `CoreTerm.total_stepLocalWeights`: their product.
* `CoreTerm.stepTermExponentAt`: the exponent.
* `CoreTerm.exists_stepTermIntegrand_eq_weight_smul`: the identity at a field; by `CoreTerm.IsDensityTerm.ae_mem_history` its hypothesis on the histories
  holds at almost every field.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n) (m : ℕ) (γw : ℝ)

/-- **The local factors of the weight of the new term** (Core, `eq:step-operation`): those of the operation of the step (`LocalWeights.step`) and the Gaussian
weights of the components (`LocalWeights.gauss`). -/
def stepLocalWeights (hM : (C.L + 9) * C.M₂ ≤ C.M) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hf : f.StateLocal) (t' : ℝ≥0∞) :
    LocalWeights f T Ω R Λ :=
  (LocalWeights.step hM hΛ hf t').mul (LocalWeights.gauss A₀ hγr hSb m γw)

/-- The step of the fibre at a field of the new term. -/
abbrev fieldStep (hT : T.HasReferenceFamilies) (y : t.stepTermField c f T Ω R Λ) :
    c.historyTests.BoundaryChangeStep K.eM₁ K.R₂ (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ) :=
  fibreStepAt R Λ hT (stepTermFibre y) (stepTermVout y) (stepTermW y)

/-- **The exponent of the new term at a field, without its constants** (Core, `eq:step-exponent`): `𝒲(U_{n+1}) − E + 𝒥 + 𝔕 + 𝔚 + ∑_b 𝗃_b`, for a value `𝒥` of
the logarithm of the inner integral. -/
def stepTermExponentAt (D : DensityCouplings N C) (hT : T.HasReferenceFamilies) (𝒥 : ℂ) (y : t.stepTermField c f T Ω R Λ) : ℂ :=
  t.exponentAt c D (f.fibrePoint (stepTermFibre y) 1) (fieldStep hT y).background + 𝒥 +
    (fieldStep hT y).changeExponent Λ (unitComp T Ω R Λ) (compQuad A₀ hγr hSb m (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y)) (stepTermAout y)

/-- **The product of the local factors at a field** at which `χ_{n+1}(Ω_{n+1}) ≠ 0`: the densities of the old components, and for `W ∈ 𝒲` and
`A'^{out} ∈ 𝒜'_out` the tests, the weights of the components, and `ζ χ_n`, if the forms of the components are at least `½γ_w ∑_b |A(b)|²` for `W ∈ 𝒲`. -/
theorem total_stepLocalWeights (hT : T.HasReferenceFamilies) {B : BoundaryChangeConstants} (hBc : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hBl : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hr' : B.c_bc ≤ c.historyTests.cubeTest.r)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n)
    (hR : R ⊆ t.label.regionInnerCubes Ω) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛR : Λ ⊆ C.cascadeStart hk Ω R)
    (hf : f.StateLocal) (y : t.stepTermField c f T Ω R Λ)
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0)
    (hlow : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y) →
      ∀ X, 1 / 2 * γw * outerMass T Ω R Λ X (stepTermAout y) ≤ compWeightForm A₀ hγr hSb m X (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y)) :
    ((((stepLocalWeights A₀ hγr hSb m γw hN.M_le hΛ hf t').toStepWeights hΛ).total hΛ y : ℝ≥0) : ℝ) =
      f.totalWeight (stepTermFibre y) (stepTermOutField y) *
          ((T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)).indicator (fun _ =>
            ((fieldStep hT y).outerPreDomain Λ).indicator (fun A => (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R
              (c.historyTests.stepRadius O n) A * (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)
                ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ 0 ((fieldStep hT y).outerField Λ A)))
                  (stepTermAout y)) (stepTermW y) *
        (fieldStep hT y).componentWeights Λ (unitComp T Ω R Λ)
          (compQuad A₀ hγr hSb m (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y)) (stepTermAout y) := by
  have h1 := LocalWeights.prod_step_eq hT hBc hBl hr' hN hΛn hϑ ht' hR hΛ hΛR hf (φ := stepTermFibre y) (v := stepTermVout y) (w := stepTermW y) hχ (stepTermAout y)
  rw [LocalWeights.total_toStepWeights, stepLocalWeights, LocalWeights.prod_mul, NNReal.coe_mul]
  by_cases hw : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)
  · have h2 := LocalWeights.prod_gauss A₀ hγr hSb m hΛ (V := t.stepTermToBlock c f T Ω R Λ y) (φ := stepTermFibre y) (v := stepTermVout y) (A := stepTermAout y) (hlow hw)
    refine congrArg₂ (· * ·) (h1.trans (congrArg _ ?_)) h2
    rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hw, mul_zero, zero_mul]
    refine mul_eq_zero_of_left (h1.trans (mul_eq_zero_of_right _ ?_)) _
    exact Set.indicator_of_notMem hw _

/-- **The product of the local factors vanishes** where the product with the weights `e^{-½𝔨_𝒳}` does. -/
theorem total_stepLocalWeights_eq_zero_of (hT : T.HasReferenceFamilies) {B : BoundaryChangeConstants} (hBc : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hBl : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hr' : B.c_bc ≤ c.historyTests.cubeTest.r)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n)
    (hR : R ⊆ t.label.regionInnerCubes Ω) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛR : Λ ⊆ C.cascadeStart hk Ω R)
    (hf : f.StateLocal) (y : t.stepTermField c f T Ω R Λ)
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0)
    (h0 : f.totalWeight (stepTermFibre y) (stepTermOutField y) *
          ((T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)).indicator (fun _ =>
            ((fieldStep hT y).outerPreDomain Λ).indicator (fun A => (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R
              (c.historyTests.stepRadius O n) A * (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)
                ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ 0 ((fieldStep hT y).outerField Λ A)))
                  (stepTermAout y)) (stepTermW y) *
        (fieldStep hT y).componentWeights Λ (unitComp T Ω R Λ)
          (compQuad A₀ hγr hSb m (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y)) (stepTermAout y) = 0) :
    ((((stepLocalWeights A₀ hγr hSb m γw hN.M_le hΛ hf t').toStepWeights hΛ).total hΛ y : ℝ≥0) : ℝ) = 0 := by
  have h1 := LocalWeights.prod_step_eq hT hBc hBl hr' hN hΛn hϑ ht' hR hΛ hΛR hf (φ := stepTermFibre y) (v := stepTermVout y) (w := stepTermW y) hχ (stepTermAout y)
  rw [LocalWeights.total_toStepWeights, stepLocalWeights, LocalWeights.prod_mul, NNReal.coe_mul]
  refine mul_eq_zero_of_left (h1.trans ?_) _
  refine Eq.trans (congrArg _ ?_) ((mul_eq_zero.1 h0).resolve_right (Finset.prod_pos fun X _ => Real.exp_pos _).ne')
  by_cases hw : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]

/-- **Off the support of the new term the product of the local factors vanishes**, at a field at which `χ_{n+1}(Ω_{n+1}) ≠ 0`. -/
theorem total_stepLocalWeights_eq_zero (hT : T.HasReferenceFamilies) {B : BoundaryChangeConstants} (hBc : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hBl : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (hr' : B.c_bc ≤ c.historyTests.cubeTest.r)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n)
    (hR : R ⊆ t.label.regionInnerCubes Ω) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (hΛR : Λ ⊆ C.cascadeStart hk Ω R)
    (hf : f.StateLocal) {y : t.stepTermField c f T Ω R Λ}
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0)
    (hy : y ∉ t.stepTermSupport c f T hT Ω R Λ) :
    ((((stepLocalWeights A₀ hγr hSb m γw hN.M_le hΛ hf t').toStepWeights hΛ).total hΛ y : ℝ≥0) : ℝ) = 0 := by
  refine total_stepLocalWeights_eq_zero_of A₀ hγr hSb m γw hT hBc hBl hr' hN hΛn hϑ ht' hR hΛ hΛR hf y hχ ?_
  refine mul_eq_zero.2 (.inl (mul_eq_zero.2 (.inr ?_)))
  refine Set.indicator_apply_eq_zero.2 fun hw => ?_
  refine Set.indicator_apply_eq_zero.2 fun hA => ?_
  have hP : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω) (t.stepTermFibreField c f T Ω R Λ y) = 0 :=
    not_not.1 fun hP => hy ⟨hw, hP, hA⟩
  by_cases hO : (fieldStep hT y).outerField Λ (stepTermAout y) ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)
  · exact mul_eq_zero_of_right _ ((T.componentFibre hT f (stepTermFibre y)).zetaTestWeight_eq_zero_of_plaquetteTestProduct_eq_zero (σ := .ofCascade Ω R Λ)
      hw hP hχ ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.2
        ⟨zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n), hO⟩))
  · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (Set.indicator_of_notMem hO _)) _

/-- **`Φ` of the fibre at almost every inner variable** (Core, the proof of `lem:step-term`): at a field of the support at which the old data have a history at
almost every inner variable (`IsDensityTerm.ae_mem_history`) and the densities of the old components do not vanish. -/
theorem IsDensityTerm.ae_fibreTermExp_eq {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (hax : t.HasAxialBackground c c.historyTests.𝔱)
    (hw1 : t.weight = 1) (hf : f.StateLocal) (hT : T.HasReferenceFamilies)
        {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ t.stepTermSupport c f T hT Ω R Λ)
    (ha : f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0) (hH : ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ) :
    ∀ᵐ Ain, stepInnerFluct hT y Ain ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n) →
      c.historyTests.labelTest t.label (stepOldField y (stepInnerFluct hT y Ain)) ≠ 0 →
        f.fibreTermExp c D (stepTermFibre y) (stepOldField y (stepInnerFluct hT y Ain)) =
          Complex.exp (t.exponentAt c D (f.fibrePoint (stepTermFibre y) 1) (t.label.backgroundField c.historyTests.cubeTest c.historyTests.𝔱
            (Function.update (f.fibreData (stepTermFibre y)) n (stepOldField y (stepInnerFluct hT y Ain))))) :=
  hH.mono fun Ain h1 hA hl => ht.fibreTermExp_stepField hax hw1 hf T hT (stepTermFibre y) Ω
      (stepTermVout y) hy.1 (stepInnerFluct hT y Ain)
    (fun h2 => not_not.1 fun h3 => h1 ⟨hy, hA, ha, h2, h3⟩) hl

/-- **The densities of the old components are a constant factor of the integrand of the new term.** -/
theorem IsDensityTerm.stepTermIntegrand_eq_totalWeight_smul {S : DensitySpaces N C}
    (ht : t.IsDensityTerm c D S) (hT : T.HasReferenceFamilies) (t' : ℝ≥0∞)
    {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ t.stepTermSupport c f T hT Ω R Λ) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = (f.totalWeight (stepTermFibre y)
        (stepTermOutField y) : ℝ) •
      (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ (f.fibreTermExp c D (stepTermFibre y)) (stepTermW y) (stepTermVout y)
        (stepTermAout y) := by
  rw [CoreTerm.stepTermIntegrand, ht.fibreReducedIntegrand_eq f]
  refine StepIdentitySetting.stepTermIntegrand_eq_smul R t' Λ (stepTermW y)
      (stepTermVout y) (fun A ↦ ?_)
    (stepTermAout y)
  rw [← NNReal.smul_def]
  exact congrArg (· • _) (totalWeight_stepField T hT (stepTermFibre y) Ω (stepTermVout y) hy.1 A)

/-- The constants of the integrand of the new term at a field: `e^{E₀} z^{(n)}_out`. -/
def stepTermConstant (hT : T.HasReferenceFamilies) (y : t.stepTermField c f T Ω R Λ) : ℝ :=
  Real.exp (stepConstant c.historyTests.cubeTest.hG C.toScales n hk T.g (c.historyTests.ε n).toReal ((C.r (n + 1) hk).unionSites Ω)) *
    (fieldStep hT y).centralFactorOut Λ

/-- Where `χ_{n+1}(Ω_{n+1}) = 0` the integrand of the new term vanishes. -/
theorem stepTermIntegrand_eq_zero_of_regionTest_eq_zero (hT : T.HasReferenceFamilies) (t' : ℝ≥0∞)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {y : t.stepTermField c f T Ω R Λ}
    (hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) = 0) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = 0 := by
  by_cases hy : y ∈ t.stepTermSupport c f T hT Ω R Λ
  swap
  · exact stepTermIntegrand_eq_zero_of_notMem hy
  have hw : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y) := hy.1
  have h1 : c.historyTests.stepOuterWeight t.label T.hLR Ω ((T.componentFibre hT f (stepTermFibre y)).W Ω).sites (T.componentFibre hT f (stepTermFibre y)).V T.g
      (stepTermW y) ((T.componentFibre hT f (stepTermFibre y)).outField Ω (stepTermVout y)) = 0 := by
    unfold stepOuterWeight
    exact mul_eq_zero_of_left (mul_eq_zero_of_left hχ _) _
  have h2 := StepIdentitySetting.stepTermIntegrand_eq_indicator (R := R) (t' := t') (Λ :=
      Λ) hw hϑ (f.fibreReducedIntegrand c (stepTermFibre y))
  refine (congrFun h2 (stepTermAout y)).trans (Set.indicator_apply_eq_zero.2 fun _ => ?_)
  exact smul_eq_zero_of_left h1 _

/-- **The integrand of the new term at a field of its support** (Core, `eq:step-term`): `stepTermIntegrand_eq_of_ae_inner` for `Φ` of the fibre. -/
theorem IsDensityTerm.stepTermIntegrand_eq_mul {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (hax : t.HasAxialBackground c c.historyTests.𝔱)
    (hw1 : t.weight = 1) (hf : f.StateLocal) (hT : T.HasReferenceFamilies)
        {B : BoundaryChangeConstants} (hBc : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) (t' : ℝ≥0∞) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hg : T.g ^ 2 = D.coupling n ^ 2) {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ t.stepTermSupport c f T hT Ω R Λ)
    (hH : ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ) (hΓ : ((fieldStep hT y).innerGaussForm Λ).PosDef)
    (ha : f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y =
      ((f.totalWeight (stepTermFibre y) (stepTermOutField y) : ℝ) * (stepTermConstant hT y *
        c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y))) •
          (fieldStep hT y).regionOuterFactor Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) •
            (((T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)
                ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ 0
                  ((fieldStep hT y).outerField Λ (stepTermAout y))) : ℂ) *
              Complex.exp (t.exponentAt c D (f.fibrePoint (stepTermFibre y) 1) (fieldStep hT y).background) *
              Complex.exp (-((fieldStep hT y).outerForm Λ ((fieldStep hT y).outerField Λ (stepTermAout y)) : ℂ) / 2) *
              (fieldStep hT y).innerIntegral Λ (c.historyTests.ϑ n) ((fieldStep hT y).innerExponent t c D (f.fibrePoint (stepTermFibre y) 1))
                ((fieldStep hT y).outerField Λ (stepTermAout y))) := by
  have h1 := StepIdentitySetting.stepTermIntegrand_eq_of_ae_inner (T :=
      T.componentFibre hT f (stepTermFibre y)) hBc hN
    (((T.componentFibre hT f (stepTermFibre y)).containsBoundaryHull_iff_stepOuter_subset _).2 hΛn)
        hR t' Λ hy.1 hϑ (fun _ => hΓ)
    (t := t) (c := c) (D := D) (f.fibrePoint (stepTermFibre y) 1) hg
        (ht.ae_fibreTermExp_eq hax hw1 hf hT hy ha hH)
  rw [Set.indicator_of_mem hy.2.2, smul_smul] at h1
  rw [ht.stepTermIntegrand_eq_totalWeight_smul hT t' hy]
  have e : ∀ (a χ E z : ℝ) (Z : ℂ), a • (χ * E * z) • Z = (a * (E * z * χ)) • Z := fun a χ E z Z => by
    rw [smul_smul]
    exact congrArg (fun q : ℝ => q • Z) (by ring)
  rw [h1]
  unfold stepTermConstant stepTermToBlock
  have hgT : (T.componentFibre hT f (stepTermFibre y)).g = T.g := rfl
  have ho : (T.componentFibre hT f (stepTermFibre y)).outField Ω (stepTermVout y) = stepTermOutField y := rfl
  refine (e _ _ _ _ _).trans ?_
  rw [hgT, ho]

/-- **The integrand of the new term is its weight times an exponential** (Core, `eq:step-term`, `eq:step-operation`, and `eq:step-exponent`; the proof of
`thm:step-density`): with an absolute constant `K₁`, at a field at which the old data have a history at almost every inner variable, where the inner integral is
`e^𝒥`,

`stepTermIntegrand = e^{E₀} z^{(n)}_out χ_{n+1}(Ω_{n+1}) (∏_𝒳 weights) exp(𝒲(U_{n+1}) − E + 𝒥 + 𝔕 + 𝔚 + ∑_b 𝗃_b)`.

The weight of the term (`CoreTerm.weight`) is `1` (the stop-gap of
`StepFrame.IsStepDensity.weight_one`).

The hypotheses on the inner form, on `𝐇^{(n)}`, and on the inner integral are for the fields of the support of the new term. -/
theorem exists_stepTermIntegrand_eq_weight_smul :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
      {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
      {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
      {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
      (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
      (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n) (m : ℕ) (γw : ℝ) {S : DensitySpaces N C} (_ : t.IsDensityTerm c D S)
      (_ : t.HasAxialBackground c c.historyTests.𝔱) (_ : t.weight = 1) (hf : f.StateLocal)
          (hT : T.HasReferenceFamilies)
      {B : BoundaryChangeConstants}
      (_ : K.IsBoundaryChangeConstants hr hG eMc O B) (_ : B.LocalisedFieldClose O c.historyTests K.eM₁ K.R₂) (_ : B.c_bc ≤ c.historyTests.cubeTest.r)
      (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (_ : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
      (_ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞} (_ : t' ≤ c.historyTests.ϑ n)
      (_ : R ⊆ t.label.regionInnerCubes Ω) (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ) (_ : Λ ⊆ C.cascadeStart hk Ω R)
      (_ : T.g ^ 2 = D.coupling n ^ 2) (_ : 0 < (c.historyTests.ϑ n).toReal) (_ : (c.historyTests.ϑ n).toReal ≤ 1 / 64) {y : t.stepTermField c f T Ω R Λ}
      (_ : ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ)
      (_ : y ∈ t.stepTermSupport c f T hT Ω R Λ → c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 →
        f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0 →
        (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0 →
        (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) ≠ 0 →
          ((fieldStep hT y).innerGaussForm Λ).PosDef)
      (_ : y ∈ t.stepTermSupport c f T hT Ω R Λ → c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 →
        f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0 →
        (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0 →
        (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) ≠ 0 →
          ∀ b ∈ (fieldStep hT y).boundaryBonds,
        K₁ * ‖val ((fieldStep hT y).boundaryField b)‖ ≤ (c.historyTests.ϑ n).toReal)
      (_ : y ∈ t.stepTermSupport c f T hT Ω R Λ → c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 →
        f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0 →
        (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0 →
        (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) ≠ 0 →
          ∀ X, 1 / 2 * γw * outerMass T Ω R Λ X (stepTermAout y) ≤ compWeightForm A₀ hγr hSb m X (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y) (stepTermAout y))
      {𝒥 : ℂ}
      (_ : y ∈ t.stepTermSupport c f T hT Ω R Λ → c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 →
        f.totalWeight (stepTermFibre y) (stepTermOutField y) ≠ 0 →
        (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) ≠ 0 →
        (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) ≠ 0 →
          (fieldStep hT y).innerIntegral Λ (c.historyTests.ϑ n) ((fieldStep hT y).innerExponent t c D (f.fibrePoint (stepTermFibre y) 1))
            ((fieldStep hT y).outerField Λ (stepTermAout y)) = Complex.exp 𝒥),
      t.stepTermIntegrand c f T hT Ω R t' Λ y =
        (stepTermConstant hT y * (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) *
          (((stepLocalWeights A₀ hγr hSb m γw hN.M_le hΛ hf t').toStepWeights hΛ).total hΛ y : ℝ≥0))) •
            Complex.exp (stepTermExponentAt A₀ hγr hSb m D hT 𝒥 y) := by
  obtain ⟨K₁, hK₁, key⟩ := exists_outerFactor_smul_eq
  refine ⟨K₁, hK₁, ?_⟩
  intro N C G _ _ n t c D f r L O K hr hG eMc hk T Ω R Λ rM F hj mw hmw hC γ CD ΩD _ A₀ hγr hSb m γw
      S ht hax hw1 hf hT B hBc hBl hr' hN hΛn hϑ t' ht' hR hΛ hΛR hg hϑ0
    hϑ1 y hH hΓ hbf hlow 𝒥 h𝒥
  by_cases hy : y ∈ t.stepTermSupport c f T hT Ω R Λ
  swap
  · rw [stepTermIntegrand_eq_zero_of_notMem hy]
    by_cases hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) = 0
    · rw [hχ, zero_mul, mul_zero, zero_smul]
    · rw [total_stepLocalWeights_eq_zero A₀ hγr hSb m γw hT hBc hBl hr' hN hΛn hϑ ht' hR hΛ hΛR hf hχ hy, mul_zero, mul_zero, zero_smul]
  by_cases hχ : c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) = 0
  · rw [stepTermIntegrand_eq_zero_of_regionTest_eq_zero hT t' hϑ hχ, hχ, zero_mul, mul_zero, zero_smul]
  have h0 := total_stepLocalWeights_eq_zero_of A₀ hγr hSb m γw hT hBc hBl hr' hN hΛn hϑ ht' hR hΛ hΛR hf y hχ
  have hw : stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y) := hy.1
  have hA : stepTermAout y ∈ (fieldStep hT y).outerPreDomain Λ := hy.2.2
  rw [Set.indicator_of_mem hw, Set.indicator_of_mem hA] at h0
  by_cases ha : f.totalWeight (stepTermFibre y) (stepTermOutField y) = 0
  · rw [h0 (by rw [ha, NNReal.coe_zero, zero_mul, zero_mul]), mul_zero, mul_zero, zero_smul,
      ht.stepTermIntegrand_eq_totalWeight_smul hT t' hy, ha, NNReal.coe_zero, zero_smul]
  by_cases ho : (fieldStep hT y).outerTests Λ (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y) = 0
  · -- the outer tests are a factor of both sides
    have k1 : t.stepTermIntegrand c f T hT Ω R t' Λ y = 0 := by
      rw [ht.stepTermIntegrand_eq_totalWeight_smul hT t' hy]
      refine smul_eq_zero_of_right _ ((congrFun (StepIdentitySetting.stepTermIntegrand_eq_indicator (T := T.componentFibre hT f (stepTermFibre y)) (R := R) (t' := t') (Λ := Λ) hw hϑ
        (f.fibreTermExp c D (stepTermFibre y))) (stepTermAout y)).trans (Set.indicator_apply_eq_zero.2 fun _ => ?_))
      refine smul_eq_zero_of_right _ ?_
      have k2 := ((fieldStep hT y).regionOuterFactor_eq (Λ := Λ) (c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y)).trans
        (mul_eq_zero_of_right _ ho)
      exact smul_eq_zero_of_left k2 _
    rw [k1, h0 (by rw [ho, zero_mul, mul_zero, zero_mul]), mul_zero, mul_zero, zero_smul]
  by_cases hz : (T.componentFibre hT f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hT y 0) = 0
  · -- so is the factor of the tests of the old label
    have k1 : t.stepTermIntegrand c f T hT Ω R t' Λ y = 0 := by
      have hσ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R = R := Label.StepChoice.ofCascade_R_of_subset hR
      rw [ht.stepTermIntegrand_eq_totalWeight_smul hT t' hy,
          StepIdentitySetting.stepTermIntegrand_of_mem hw hA]
      refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun Ain => smul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun _ => ?_))))
      have hz1 := ((T.componentFibre hT f (stepTermFibre y)).zetaTestWeight_innerOuterFluct (σ := .ofCascade Ω R Λ) hw
        (((hσ.symm ▸ hΛR : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R).trans CubeSystem.cascadeStart_subset_shrink_two).trans (shrink_anti_left (by omega) _))
        Ain ((fieldStep hT y).outerField Λ (stepTermAout y))).trans hz
      unfold StepIdentitySetting.zetaTestWeight at hz1
      rw [(T.componentFibre hT f (stepTermFibre y)).stepField_fibreStep (σ := .ofCascade Ω R Λ) hw] at hz1
      exact smul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left hz1 _) _) _
    rw [k1, h0 (mul_eq_zero_of_left (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hz)) _), mul_zero, mul_zero, zero_smul]
  have h3 := total_stepLocalWeights A₀ hγr hSb m γw hT hBc hBl hr' hN hΛn hϑ ht' hR hΛ hΛR hf y hχ (fun _ => hlow hy hχ ha ho hz)
  rw [Set.indicator_of_mem hw, Set.indicator_of_mem hA] at h3
  have h1 := ht.stepTermIntegrand_eq_mul hax hw1 hf hT hBc hN hΛn hϑ t' hR hg hy hH
      (hΓ hy hχ ha ho hz) ha
  have hσR : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R = R := Label.StepChoice.ofCascade_R_of_subset hR
  have h2 := key (T := T.componentFibre hT f (stepTermFibre y)) t' (hσR.symm ▸ hΛR) (D := D) (f.fibrePoint (stepTermFibre y) 1) (unitComp T Ω R Λ)
    (compQuad A₀ hγr hSb m (t.stepTermToBlock c f T Ω R Λ y) (stepTermFibre y) (stepTermVout y)) T.hyp.g_pos hϑ0 hϑ1 (hbf hy hχ ha ho hz) hy.2.2 (fun ho => h𝒥 hy hχ ha ho hz)
  have e : ∀ {a q χ τ v ζ T : ℝ} (_ : T = a * (τ * ζ) * v) (Z : ℂ), (a * (q * χ)) • (τ * v * ζ) • Z = (q * (χ * T)) • Z := fun {a q χ τ v ζ T} h Z => by
    rw [smul_smul, h]
    exact congrArg (fun q : ℝ => q • Z) (by ring)
  rw [h1, h2]
  exact e h3 _

end CoreTerm

end WilsonLoop

end CoreLean

end
