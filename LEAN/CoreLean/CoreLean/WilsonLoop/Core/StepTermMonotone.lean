module

public import CoreLean.WilsonLoop.Core.DensityStep

/-!
# The integrand of a new term is monotone and linear in `Φ` — `lem:step-term`, `eq:carried-step`

The integrand of a new term of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
at a fibre (`HistoryTests.StepIdentitySetting.stepTermIntegrand`) is formed from the function `Φ`
of the old term by the factors of the integrand over `A` and an integral over the inner variable at
a fixed outer variable.  This file shows that this integral is that of an integrable function at
*every* outer variable (not only almost every one, as Fubini's theorem gives), for a bounded Borel
function on the fluctuations: the tests `χ^{(n)}(Λ)` confine the inner variable to a compact set
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`).  Hence the integrand of a new term is
monotone and real-linear in `Φ`.

This is what [WL] uses in the proof of `prop:step-identity`: the inner integral with the carried
factor `F` "equals `𝖨⟨F⟩`", the expectation of `F` under the positive inner integral, so that
`|𝖨⟨F⟩| ≤ sup |F| · 𝖨` (`norm_stepTermIntegrand_mul_le`): the new term of a positive term with a
bounded factor is bounded by the new term of the term times the bound of the factor.

## Main statements

* `HistoryTests.BoundaryChangeStep.integrable_regionInnerIntegrand`: the function under the integral
  over the inner variable is integrable at every outer variable.
* `HistoryTests.BoundaryChangeStep.norm_regionInnerIntegral_le_mul_measureReal`: the integral over
  the inner variable of a function bounded by `c` is at most `c` times the volume of the domain.
* `HistoryTests.BoundaryChangeStep.regionInnerIntegral_mono`,
  `BoundaryChangeStep.regionInnerIntegral_smul`: the integral over the inner variable is monotone
  and linear.
* `HistoryTests.StepIdentitySetting.stepTermIntegrand_mono`,
  `StepIdentitySetting.stepTermIntegrand_smul`: the integrand of a new term is monotone and linear
  in `Φ`.
* `HistoryTests.StepIdentitySetting.norm_stepTermIntegrand_mul_le`: **[WL] `prop:step-identity`,
  `|𝖨⟨F⟩| ≤ sup |F| · 𝖨`**, for a nonnegative bounded Borel `Φ` and a bounded factor `F`.

## References

* Core, `lem:step-term`, `def:step-operation`; [WL] `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The integral over the inner variable at a fixed outer variable -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) {Λ : Finset (C.r (n + 1) hk).Idx}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The function under the integral over the inner variable is bounded by the function**:
`χ^{(n)}_t(Λ)` takes its values in `[0, 1]`. -/
theorem norm_regionInnerIntegrand_le {t : ℝ≥0∞} {f : (S.unitBonds → LieSpace S.P.hG) → E} {c : ℝ}
    (hc : ∀ A, ‖f A‖ ≤ c) (Ain : σ.innerBonds Λ → LieSpace S.P.hG)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    ‖fluctPassProduct hk t (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
      f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))‖ ≤ c := by
  rw [norm_smul, Real.norm_of_nonneg (fluctPassProduct_mem_Icc ..).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (fluctPassProduct_mem_Icc ..).2).trans (hc _)

/-- **The function under the integral over the inner variable vanishes off the domain**
`g ‖A^in‖_∞ ≤ r`, for a threshold `t ≤ r`: where `χ^{(n)}_t(Λ)` does not vanish the inner variable
lies in the domain (`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`). -/
theorem regionInnerIntegrand_eq_zero_of_notMem_fluctDomain {t : ℝ≥0∞} {r : ℝ}
    (htr : t ≤ ENNReal.ofReal r) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    {Ain : σ.innerBonds Λ → LieSpace S.P.hG} (hAin : Ain ∉ fluctDomain S.P.hG S.g r)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    fluctPassProduct hk t (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
      f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) = 0 := by
  refine smul_eq_zero_of_left (by_contra fun h ↦ hAin ?_) _
  rw [S.fluct_innerOuterFluct] at h
  exact CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr h

/-- **The function under the integral over the inner variable is integrable at every outer
variable** (Core, implicit in `def:step-operation` and the proof of `lem:step-term`), for a bounded
strongly measurable function `f` of the fluctuation, a coupling `g > 0` and a threshold
`t ≤ r`: where `χ^{(n)}_t(Λ)` does not vanish the inner variable lies in the compact set
`g ‖A^in‖_∞ ≤ r` (`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`), and there the
function is bounded and measurable.  Fubini's theorem gives this only at almost every outer
variable. -/
theorem integrable_regionInnerIntegrand (hg : 0 < S.g) {t : ℝ≥0∞} {r : ℝ}
    (htr : t ≤ ENNReal.ofReal r) {f : (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : StronglyMeasurable f) (hfb : ∃ c, ∀ A, ‖f A‖ ≤ c)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    Integrable fun Ain ↦ fluctPassProduct hk t
        (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
      f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) := by
  obtain ⟨c, hc⟩ := hfb
  have hio : ∀ A₀ : σ.outerBonds Λ → LieSpace S.P.hG,
      Continuous fun Ain : σ.innerBonds Λ → LieSpace S.P.hG ↦ σ.innerOuterFluct S.P.hG Λ Ain A₀ :=
    fun A₀ ↦ (LinearMap.continuous_of_finiteDimensional
      (extendFluct S.P.hG (σ.innerBonds_subset_stepUnitBonds Λ))).add continuous_const
  have hχ : Measurable fun Ain : σ.innerBonds Λ → LieSpace S.P.hG ↦ fluctPassProduct hk t
      (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) :=
    measurable_fluctPassProduct (fun b ↦ (continuous_fluctMagnitude_apply S.g b).measurable.comp
      ((measurable_pi_iff.2 fun b' ↦ (Scales.continuous_fluctOnBonds_apply b').measurable).comp
        (hio Aout).measurable)) t _
  have hK := isCompact_fluctDomain (β := σ.innerBonds Λ) (hG := S.P.hG) hg r
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (s := fluctDomain S.P.hG S.g r) ?_ fun Ain hAin ↦ ?_
  · refine Measure.integrableOn_of_bounded (M := c) hK.measure_lt_top.ne
      (hχ.stronglyMeasurable.smul (hf.comp_measurable (hio _).measurable)).aestronglyMeasurable
      (ae_of_all _ fun Ain ↦ S.norm_regionInnerIntegrand_le hc Ain Aout)
  · exact S.regionInnerIntegrand_eq_zero_of_notMem_fluctDomain htr f hAin Aout

/-- **The integral over the inner variable of a function bounded by `c` is at most `c` times the
volume of the domain** `g ‖A^in‖_∞ ≤ r` (Core, the proof of `lem:step-term`, "The change of
variables"), at every outer variable, for a coupling `g > 0` and a threshold `t ≤ r`: the function
under the integral vanishes off that compact set
(`regionInnerIntegrand_eq_zero_of_notMem_fluctDomain`) and is bounded by `c`
(`norm_regionInnerIntegrand_le`).  No measurability is needed. -/
theorem norm_regionInnerIntegral_le_mul_measureReal (hg : 0 < S.g) {t : ℝ≥0∞} {r : ℝ}
    (htr : t ≤ ENNReal.ofReal r) {f : (S.unitBonds → LieSpace S.P.hG) → E} {c : ℝ}
    (hc : ∀ A, ‖f A‖ ≤ c) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    ‖S.regionInnerIntegral Λ t f Aout‖ ≤
      c * volume.real (fluctDomain S.P.hG S.g r : Set (σ.innerBonds Λ → LieSpace S.P.hG)) := by
  rw [regionInnerIntegral, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun Ain hAin ↦
    S.regionInnerIntegrand_eq_zero_of_notMem_fluctDomain htr f hAin Aout]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_fluctDomain hg r).measure_lt_top
    fun Ain _ ↦ S.norm_regionInnerIntegrand_le hc Ain Aout

/-- **The integral over the inner variable is monotone** on the nonnegative functions, at every
outer variable, the larger function being bounded and strongly measurable
(`integrable_regionInnerIntegrand`). -/
theorem regionInnerIntegral_mono (hg : 0 < S.g) {t : ℝ≥0∞} {r : ℝ} (htr : t ≤ ENNReal.ofReal r)
    {f₁ f₂ : (S.unitBonds → LieSpace S.P.hG) → ℝ} (hf₁ : ∀ A, 0 ≤ f₁ A)
    (h₁₂ : ∀ A, f₁ A ≤ f₂ A) (hf₂ : StronglyMeasurable f₂) (hf₂b : ∃ c, ∀ A, ‖f₂ A‖ ≤ c)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionInnerIntegral Λ t f₁ Aout ≤ S.regionInnerIntegral Λ t f₂ Aout :=
  integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ smul_nonneg (fluctPassProduct_mem_Icc ..).1 (hf₁ _))
    (S.integrable_regionInnerIntegrand hg htr hf₂ hf₂b Aout)
    (ae_of_all _ fun _ ↦ smul_le_smul_of_nonneg_left (h₁₂ _) (fluctPassProduct_mem_Icc ..).1)

/-- **The integral over the inner variable is linear**: it commutes with a constant factor. -/
theorem regionInnerIntegral_smul (t : ℝ≥0∞) (a : ℝ) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionInnerIntegral Λ t (fun A ↦ a • f A) Aout = a • S.regionInnerIntegral Λ t f Aout := by
  simp only [regionInnerIntegral, smul_comm _ a, integral_smul]

end HistoryTests.BoundaryChangeStep

/-! ### The integrand of a new term at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}
  {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- **The integrand of a new term is linear in `Φ`**: it commutes with a constant real factor
(`BoundaryChangeStep.regionInnerIntegral_smul`). -/
theorem stepTermIntegrand_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ)
    (Φ : GField G (C.cellNum n) → E) :
    T.stepTermIntegrand Ω R t' Λ (fun V ↦ a • Φ V) w Vout Aout =
      a • T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hw, stepTermIntegrand_of_notMem_regularSet hw,
      smul_zero]
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · rw [stepTermIntegrand_of_notMem_outerPreDomain hA,
      stepTermIntegrand_of_notMem_outerPreDomain hA, smul_zero]
  rw [stepTermIntegrand_of_mem hw hA, stepTermIntegrand_of_mem hw hA, smul_comm a]
  refine congrArg _ (Eq.trans ?_ (BoundaryChangeStep.regionInnerIntegral_smul _ _ a _ Aout))
  congr 1
  funext A
  by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
  · simp only [Set.indicator_of_mem hA, fluctFactor, stepFluctFactor]
    exact smul_comm _ _ _
  · simp only [Set.indicator_of_notMem hA, smul_zero]

/-- **The integrand of a new term is monotone in `Φ`** on the nonnegative real functions, the
larger one being bounded and Borel, for a threshold `ϑ_n ≤ (π/2) C₁₂ ε_n`: the factors of the
integrand over `A` are nonnegative multiples of `Φ` on the domain (`norm_fluctFactor_eq`), and the
integral over the inner variable is monotone (`BoundaryChangeStep.regionInnerIntegral_mono`, the
function being bounded, `exists_norm_fluctFactor_le`, and Borel,
`stronglyMeasurable_indicator_fluctFactor`). -/
theorem stepTermIntegrand_mono (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ₁ Φ₂ : GField G (C.cellNum n) → ℝ} (hΦ₁ : ∀ V, 0 ≤ Φ₁ V) (h₁₂ : ∀ V, Φ₁ V ≤ Φ₂ V)
    (hΦ₂ : Measurable Φ₂) (hΦ₂b : ∃ c, ∀ V, ‖Φ₂ V‖ ≤ c) :
    T.stepTermIntegrand Ω R t' Λ Φ₁ w Vout Aout ≤ T.stepTermIntegrand Ω R t' Λ Φ₂ w Vout Aout := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hw, stepTermIntegrand_of_notMem_regularSet hw]
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · rw [stepTermIntegrand_of_notMem_outerPreDomain hA,
      stepTermIntegrand_of_notMem_outerPreDomain hA]
  rw [stepTermIntegrand_of_mem hw hA, stepTermIntegrand_of_mem hw hA]
  refine smul_le_smul_of_nonneg_left ?_ (mul_nonneg (stepOuterWeight_nonneg ..)
    (BoundaryChangeStep.regionOuterFactor_nonneg ..))
  obtain ⟨c, hc⟩ := T.exists_norm_fluctFactor_le hΦ₂b Ω
  set D := fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
  have h₁ : ∀ A, 0 ≤ D.indicator (fun A ↦ T.fluctFactor Ω Φ₁ A w (T.outField Ω Vout)) A :=
    Set.indicator_nonneg fun A hA ↦ fluctFactor_nonneg hw hA hΦ₁
  have h₂ : ∀ A, D.indicator (fun A ↦ T.fluctFactor Ω Φ₁ A w (T.outField Ω Vout)) A ≤
      D.indicator (fun A ↦ T.fluctFactor Ω Φ₂ A w (T.outField Ω Vout)) A := by
    intro A
    by_cases hA : A ∈ D
    · simp only [Set.indicator_of_mem hA, fluctFactor, stepFluctFactor, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h₁₂ _) (mul_nonneg (H.stepFieldWeight_nonneg ℓ _ T.g _ _)
        (T.stepJacobianRatio_pos Ω hw hA).le)
    · simp only [Set.indicator_of_notMem hA, le_refl]
  have hb : ∃ c, ∀ A, ‖D.indicator (fun A ↦ T.fluctFactor Ω Φ₂ A w (T.outField Ω Vout)) A‖ ≤ c := by
    refine ⟨max c 0, fun A ↦ ?_⟩
    by_cases hA : A ∈ D
    · rw [Set.indicator_of_mem hA]
      exact (hc Vout w hw A hA).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hA, norm_zero]
      exact le_max_right _ _
  exact BoundaryChangeStep.regionInnerIntegral_mono _ T.hyp.g_pos hϑ h₁ h₂
    (T.stronglyMeasurable_indicator_fluctFactor hΦ₂.stronglyMeasurable Ω Vout hw) hb Aout

/-- **At a nonnegative complex function `Φ`, the integrand of a new term is the real integrand at
`‖Φ‖`**, in norm (`stepTermIntegrand_ofReal`, `stepTermIntegrand_nonneg`). -/
theorem norm_stepTermIntegrand_of_nonneg {Φ : GField G (C.cellNum n) → ℂ} (hΦ : ∀ V, 0 ≤ Φ V) :
    ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ =
      T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout := by
  have hre : Φ = fun V ↦ ((‖Φ V‖ : ℝ) : ℂ) :=
    funext fun V ↦ (Complex.norm_of_nonneg' (hΦ V)).symm
  conv_lhs => rw [hre]
  rw [stepTermIntegrand_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (stepTermIntegrand_nonneg (fun _ ↦ norm_nonneg _) _ _ _)]

/-- **[WL] `prop:step-identity`: the new term of a positive term with a bounded factor is bounded
by the new term of the term times the bound of the factor**, at a fibre (the inner integral with the
factor `F` "equals `𝖨⟨F⟩`", the expectation of `F` under the positive inner integral `𝖨`, so that
`|𝖨⟨F⟩| ≤ sup |F| · 𝖨`): for a nonnegative bounded Borel `Φ`, a factor `u` with `‖u‖ ≤ B` and a
threshold `ϑ_n ≤ (π/2) C₁₂ ε_n`,
`‖stepTermIntegrand (Φ u)‖ ≤ B ‖stepTermIntegrand Φ‖`.  The integrand at `Φ u` is at most the
real integrand at `‖Φ u‖ ≤ B ‖Φ‖` in norm (`norm_stepTermIntegrand_le`), which is monotone and
linear in the function (`stepTermIntegrand_mono`, `stepTermIntegrand_smul`). -/
theorem norm_stepTermIntegrand_mul_le (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → ℂ} (hΦ : ∀ V, 0 ≤ Φ V) (hΦm : Measurable Φ)
    (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) {u : GField G (C.cellNum n) → ℂ} {B : ℝ} (hu : ∀ V, ‖u V‖ ≤ B) :
    ‖T.stepTermIntegrand Ω R t' Λ (fun V ↦ Φ V * u V) w Vout Aout‖ ≤
      B * ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ := by
  obtain ⟨c, hc⟩ := hΦb
  calc ‖T.stepTermIntegrand Ω R t' Λ (fun V ↦ Φ V * u V) w Vout Aout‖
      ≤ T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V * u V‖) w Vout Aout :=
        norm_stepTermIntegrand_le _ _ _ _
    _ ≤ T.stepTermIntegrand Ω R t' Λ (fun V ↦ B • ‖Φ V‖) w Vout Aout := by
        refine stepTermIntegrand_mono hϑ (fun _ ↦ norm_nonneg _) (fun V ↦ ?_)
          (hΦm.norm.const_smul B) ⟨|B| * c, fun V ↦ ?_⟩
        · rw [norm_mul, smul_eq_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hu V) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, norm_norm]
          exact mul_le_mul_of_nonneg_left (hc V) (abs_nonneg _)
    _ = B * ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ := by
        rw [stepTermIntegrand_smul, norm_stepTermIntegrand_of_nonneg hΦ, smul_eq_mul]

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
