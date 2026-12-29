module

public import CoreLean.WilsonLoop.Core.StepTermExponent
public import CoreLean.WilsonLoop.Core.StepTermIntegrable

@[expose] public section

/-!
# The integrand of the new term at an outer variable

`lem:step-term` before the integral over the outer variable (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-term`, "The Gaussian
weight", and the proof of `thm:step-density`, "The operation and the history"): the function under the operation of the new term, formed with the integral
over the inner variable (`HistoryTests.StepIdentitySetting.stepTermIntegrand`), is the function under the operation of
`eq:step-exponent`.

* `IsDiffeomorphOn.ae_restrict_comp`: a property of almost every point of the target holds at the image of almost every point of the source.
* `BoundaryChangeConstants.Holds.ae_outerField`: a property of almost every fluctuation holds at `A^in + A^out`, `A^out = Ψ_{n+1}(A'^out)`, for almost every
  outer and almost every inner variable.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_eq_of_ae_inner`: the identity at an outer variable.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_eq_smul`: a constant factor of `Φ`.
-/

open Finset MeasureTheory

open scoped ENNReal

/-- **A property of almost every point of the target of a diffeomorphism holds at the image of almost every point of the source**: the inverse maps null sets
onto null sets. -/
theorem IsDiffeomorphOn.ae_restrict_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : WithTop ℕ∞} {f : E → E} {s t : Set E} (h : IsDiffeomorphOn ℝ n f s t) (hn : n ≠ 0) (μ : Measure E) [μ.IsAddHaarMeasure] {p : E → Prop}
    (hp : ∀ᵐ y ∂μ.restrict t, p y) : ∀ᵐ x ∂μ.restrict s, p (f x) := by
  rw [ae_restrict_iff' h.isOpen.measurableSet]
  have h0 : μ {y | ¬(y ∈ t → p y)} = 0 := (ae_restrict_iff' (h.isOpen_target hn).measurableSet).1 hp
  have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (f := (h.toOpenPartialHomeomorph hn).symm) (s := {y | ¬(y ∈ t → p y)})
    (((h.symm hn).contDiffOn.differentiableOn hn).mono fun y hy => by_contra fun h' => hy fun h'' => absurd h'' h') h0
  refine measure_mono_null (fun x hx => ?_) h1
  have hxs : x ∈ s := by_contra fun h' => hx fun h'' => absurd h'' h'
  exact ⟨f x, fun h' => hx fun _ => h' (h.mapsTo hxs), (h.toOpenPartialHomeomorph hn).left_inv hxs⟩

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A property of almost every fluctuation of `𝒜` holds at `A^in + A^out`, `A^out = Ψ_{n+1}(A'^out)`, for almost every outer variable of `𝒜'_out` and almost
every inner variable of `𝒜`** (Core, the proof of `thm:step-density`, "The history": the change of variables "maps null sets onto null sets", and "Fubini's
theorem"). -/
theorem BoundaryChangeConstants.Holds.ae_outerField {H : HistoryTests C G} {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
    (h : B.Holds O H eM₁ R₂) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} (hS : S.Hyp B O)
    {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) {p : (S.unitBonds → LieSpace S.P.hG) → Prop}
    (hp : ∀ᵐ A ∂(volume : Measure (S.unitBonds → LieSpace S.P.hG)).restrict (boundaryDomain S.g), p A) :
    ∀ᵐ Aout ∂(volume : Measure (σ.outerBonds Λ → LieSpace S.P.hG)).restrict (S.outerPreDomain Λ),
      ∀ᵐ Ain ∂(volume : Measure (σ.innerBonds Λ → LieSpace S.P.hG)).restrict (boundaryDomain S.g),
        p (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) := by
  have h1 := (h.isDiffeomorphOn S hS).ae_restrict_comp (by simp) volume hp
  have he := σ.measurePreserving_innerOuterEquiv (hG := S.P.hG) (Λ := Λ)
  have h2 := (he.restrict_preimage_emb (σ.innerOuterEquiv S.P.hG Λ).toHomeomorph.measurableEmbedding S.preDomain).quasiMeasurePreserving.ae h1
  rw [S.innerOuterEquiv_preimage_preDomain hΛ, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  refine (Measure.ae_ae_of_ae_prod h2).mono fun Aout h3 => h3.mono fun Ain h4 => ?_
  rw [Label.StepChoice.innerOuterEquiv_apply, S.change_innerOuterFluct hΛ] at h4
  exact h4

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}

/-- **The integrand of the new term at an outer variable** (Core, `eq:step-term` before the integral over the outer variable): at a region
`Ω_{n+1}`, a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, a union `Λ` of cubes of `𝗋_{n+1}`, a field `V^{out}_n`, and a field `W ∈ 𝒲`, under the hypotheses of
`outerFactor_smul_regionChangeTerm_eq_of_ae`, for a function `Φ` which is `e^{𝒲(U_n(A)) − E}` at the field `V_n(A)`, `A = A^in + A^out`, of almost every
inner variable at which `A` lies in the domain and `χ_n(Ω_n)` does not vanish,

`stepTermIntegrand Φ = χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}_out 𝟏_{𝒜'_out} (outer factor) ζ χ_n e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨(A^out)`. -/
theorem stepTermIntegrand_eq_of_ae_inner {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
        (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (hΓ : Λ ⊆ C.cascadeStart hk Ω R → ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerGaussForm Λ).PosDef) {t : CoreTerm C G n}
    {c : DensityConstants C G} {D : DensityCouplings N C} (x : t.Field) (hg : T.g ^ 2 = D.coupling n ^ 2) {Φ : GField G (C.cellNum n) → ℂ}
    {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (hΦ : ∀ᵐ Ain : (Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace H.cubeTest.hG,
      (Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout) ∈
          fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) →
        H.labelTest ℓ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain
          ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) w (T.outField Ω Vout)) ≠ 0 →
        Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain
          ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) w (T.outField Ω Vout)) = Complex.exp (t.exponentAt c D x
            (ℓ.backgroundField H.cubeTest H.𝔱 (Function.update T.V n (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g
              ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ Ain ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) w
                (T.outField Ω Vout)))))) :
      T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout =
        (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
            Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal ((C.r (n + 1) hk).unionSites Ω))) •
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).centralFactorOut Λ •
            ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ).indicator (fun Aout ↦
              (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
                ((T.zetaTestWeight (.ofCascade Ω R Λ) w Vout ((Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct H.cubeTest.hG Λ 0
                    ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout)) : ℂ) *
                  Complex.exp (t.exponentAt c D x (T.fibreStep (.ofCascade Ω R Λ) w Vout).background) *
                  Complex.exp (-((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerForm Λ ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout) : ℂ) / 2) *
                  (T.fibreStep (.ofCascade Ω R Λ) w Vout).innerIntegral Λ (H.ϑ n) ((T.fibreStep (.ofCascade Ω R Λ) w Vout).innerExponent t c D x)
                    ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerField Λ Aout))) Aout := by
  set S := T.fibreStep (.ofCascade Ω R Λ) w Vout with hSdef
  by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0
  · rw [stepTermIntegrand_eq_indicator hw hϑ, hχ, zero_mul, zero_smul, Set.indicator_apply_eq_zero]
    intro _
    rw [stepOuterWeight, hχ, zero_mul, zero_mul, zero_smul]
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω) (T.fibreField Ω w (T.outField Ω Vout)) = 0
  · rw [stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP]
    refine (smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun _ => ?_))).symm
    rcases eq_or_ne (S.regionOuterFactor Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout) 0 with h0 | h0
    · exact smul_eq_zero_of_left h0 _
    have hA := (Label.StepChoice.ofCascade Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.2
      ⟨zero_mem_fluctDomain (H.stepRadius_nonneg O n), S.mem_fluctDomain_of_regionOuterFactor_ne_zero h0⟩
    refine smul_eq_zero_of_right _ ?_
    rw [T.zetaTestWeight_eq_zero_of_plaquetteTestProduct_eq_zero (σ := .ofCascade Ω R Λ) hw hP hχ hA, Complex.ofReal_zero, zero_mul, zero_mul, zero_mul]
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  swap
  · rw [stepTermIntegrand_eq_zero_of_notMem_cascadeRegions
      (CubeSystem.notMem_cascadeRegions_of_not_subset hΛ)]
    refine (smul_eq_zero_of_right _ (smul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun _ => ?_))).symm
    exact smul_eq_zero_of_left (S.regionOuterFactor_eq_zero_of_notMem_cascadeRegions
      (CubeSystem.notMem_cascadeRegions_of_not_subset hΛ) _ _ _ _ _) _
  have hS : S.Hyp B O := T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP
  have hσR : (Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).R = R := Label.StepChoice.ofCascade_R_of_subset hR
  rw [stepTermIntegrand_eq_indicator hw hϑ]
  by_cases hA : Aout ∈ S.outerPreDomain Λ
  swap
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, smul_zero, smul_zero]
  rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
  have key := T.centralFactorIn_smul_outerFactor_smul_eq (σ := .ofCascade Ω R Λ) hB hw hS hχ hϑ hσR hΛ (hΓ hΛ) t' x hg (Φ := Φ) hA
    (hΦ.mono fun Ain h2 => by
      rw [T.stepField_fibreStep (σ := .ofCascade Ω R Λ) hw]
      exact fun hAd hl => (h2 hAd hl).trans (congrArg (fun V => Complex.exp (t.exponentAt c D x (ℓ.backgroundField H.cubeTest H.𝔱 V)))
        (T.fieldData_fibreStep (σ := .ofCascade Ω R Λ) hw _).symm))
  have hO := T.outerFactor_eq_fibreStep (σ := .ofCascade Ω R Λ) hw (fun _ => 1) Λ
  simp only [StepIdentitySetting.outerFactor, stepOuterFactor, one_mul] at hO
  rw [← hSdef] at key hO
  have e : ∀ (a zi zo q : ℝ) (I J : ℂ), zi • q • I = J → (a * (zi * zo)) • q • I = a • zo • J := fun a zi zo q I J hJ => by
    rw [← hJ, mul_smul, mul_comm, mul_smul]
  exact (congrArg (· • _) hO).trans (e _ _ _ _ _ _ key)

/-- **A constant factor of `Φ`**: if `Φ = a Φ₁` at the fields of the step, the integrands of the new term have the same relation. -/
theorem stepTermIntegrand_eq_smul {Ω : ℓ.newRegions hk} (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Φ Φ₁ : GField G (C.cellNum n) → ℂ} {a : ℝ} (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (h : ∀ A, Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) =
      a • Φ₁ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)))
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = a • T.stepTermIntegrand Ω R t' Λ Φ₁ w Vout Aout := by
  have h1 : ∀ A, (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) A =
      a • (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator (fun A ↦ T.fluctFactor Ω Φ₁ A w (T.outField Ω Vout)) A := fun A ↦ by
    by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, fluctFactor, fluctFactor, stepFluctFactor, stepFluctFactor, h A, smul_comm]
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, smul_zero]
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hw, stepTermIntegrand_of_notMem_regularSet hw, smul_zero]
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · rw [stepTermIntegrand_of_notMem_outerPreDomain hA, stepTermIntegrand_of_notMem_outerPreDomain hA, smul_zero]
  rw [stepTermIntegrand_of_mem hw hA, stepTermIntegrand_of_mem hw hA, smul_comm a]
  refine congrArg _ ((integral_congr_ae (ae_of_all _ fun Ain ↦ ?_)).trans (integral_smul a _))
  exact (congrArg (fun z : ℂ ↦ _ • z) (h1 _)).trans (smul_comm _ a _)

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean

end
