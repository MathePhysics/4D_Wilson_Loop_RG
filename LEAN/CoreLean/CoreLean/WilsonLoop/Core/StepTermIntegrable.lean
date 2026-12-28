module

public import CoreLean.WilsonLoop.Core.StepTermDensity
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

/-!
# The integrand of a new term is integrable — `lem:step-term`

The new terms of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) are terms of the
density `ϱ_{n+1}`, whose measures `F 𝐓_{n+1}` are finite for bounded Borel `F` (`def:density`(iv),
`thm:inductive`(i)).  This is implicit in the Core: its proof of `thm:inductive`(i) ("The positivity
of the terms") shows that the new measures are positive, and the total mass is conserved, `T ϱ_n`
being the image of `ϱ_n` under a map.  The argument here applies `thm:step-identity` to `‖Φ‖`, the
norm form of the positivity of the terms: since the other factors are nonnegative, it bounds the sum
over the regions of the integrals of the norms of the new integrands by `∫ ‖χ_n(Ω_n) Φ‖ dτ < ∞`.

* **At a fibre** (a setting `StepIdentitySetting`, a field `W ∈ 𝒲` and a field `V^{out}_n`), the
  integrand of the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})` is bounded in norm by the same integrand
  formed with `‖Φ‖` (`norm_stepTermIntegrand_le`), which is nonnegative: the factors
  `χ_{n+1} e^{E₀} z^{(n)}`, `|det DΨ_{n+1}|`, the tests and `ζ χ_n e^{-g_n⁻² 𝐆}` are, and the ratio
  `𝒥/𝒥|_{A=0}` is positive on the domain.  For a bounded Borel `Φ` it is integrable over the outer
  variable (`integrable_stepTermIntegrand`), by `prop:boundary-change`(ii) and Fubini's theorem on
  `𝒜' = 𝒜'_out × 𝒜` (`Holds.integrableOn_regionOuterFactor_smul_regionInnerIntegral`), and its
  integral against `f` is the term of the region (`outerFactor_smul_regionChangeTerm_eq_integral`).
* **Over the fibre**, the lower integrals over `(V^{out}_n, W, A'^{out})` of the norms of the new
  integrands, summed over `Ω_{n+1}`, `𝖱` and `Λ_{n+1}`, are at most the lower integral of the norm
  of `χ_n(Ω_n) Φ` over the Haar bonds (`sum_lintegral_enorm_stepTermIntegrand_le`): each is at most
  the term of its region for `‖Φ‖` (`lintegral_enorm_stepTermIntegrand_le`), and these sum to the
  left side of `eq:step-identity` for `‖Φ‖` (`integral_labelTest_eq_sum_regionChangeTerm` at
  `E = ℝ`).  No lower-integral form of `thm:step-identity` is needed: at a fibre every function is
  integrable since `Φ` is bounded.
* **Over the fields of the components** (Tonelli's theorem, `lintegral_prod_le`, and
  `DensityTerm.ComponentForm.lintegral_eq_lintegral_fibrePoint`), the new integrands of a term of a
  density have lower integrals of their norms summing to at most `∫⁻ ‖t.integrand‖`
  (`CoreTerm.IsDensityTerm.sum_lintegral_enorm_stepTermIntegrand_le`), and each is integrable when
  the old integrand is (`CoreTerm.IsDensityTerm.integrable_stepTermIntegrand`).

## Main statements

* `HistoryTests.StepIdentitySetting.norm_stepTermIntegrand_le`,
  `StepIdentitySetting.stepTermIntegrand_nonneg`: the pointwise comparison with `‖Φ‖`.
* `HistoryTests.StepIdentitySetting.regionChangeTerm_nonneg`,
  `StepIdentitySetting.outerFactor_smul_regionChangeTerm_nonneg`: the terms of the regions at a
  nonnegative function are nonnegative.
* `HistoryTests.StepIdentitySetting.integrable_stepTermIntegrand`: the integrand of a new term is
  integrable over the outer variable at a fibre, for a bounded Borel `Φ`.
* `HistoryTests.StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq_integral`: the term of a
  region is the integral over the outer variable of the integrand of the new term.
* `HistoryTests.StepIdentitySetting.sum_lintegral_enorm_stepTermIntegrand_le`: the bound at a
  fibre.
* `CoreTerm.IsDensityTerm.sum_lintegral_enorm_stepTermIntegrand_le`,
  `CoreTerm.IsDensityTerm.integrable_stepTermIntegrand`: the bound and the integrability for the
  terms of a density.

## Implementation notes

* `StepIdentitySetting.stepTermIntegrand` takes `Φ` with values in any real normed space, so that
  the comparison function `‖Φ‖` is real; the new terms use the complex `Φ` of the old term.
* `Label.IsStepGaugeInvariant.comp` and
  `DensityTerm.ComponentForm.lintegral_eq_lintegral_fibrePoint` belong next to
  `Label.IsStepGaugeInvariant` (`Core/StepField.lean`) and
  `ComponentForm.integral_eq_integral_fibrePoint` (`Core/TermFibre.lean`); they are stated here to
  keep those widely imported files unchanged.

## References

* Core, `lem:step-term` and its proof ("The change of variables"), `thm:step-identity`,
  `thm:inductive`(i) and its proof ("The positivity of the terms"), `def:density`(iv),
  `def:step-operation`, `prop:boundary-change`(ii).
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Functions of an invariant function -/

namespace Label

variable {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **A function of an invariant function is invariant** under the gauge transformations of
`thm:step-identity`. -/
theorem IsStepGaugeInvariant.comp {α β : Type*} {F : GField G (C.cellNum n)}
    {Φ : GField G (C.cellNum n) → α} (h : ℓ.IsStepGaugeInvariant hk F Φ) (g : α → β) :
    ℓ.IsStepGaugeInvariant hk F fun V ↦ g (Φ V) :=
  fun P ↦ (h P).mono fun _ hV ↦ hV.mono fun _ hu ↦ congrArg g hu

end Label

/-! ### Bounded functions -/

/-- The norm of a bounded function is bounded. -/
theorem exists_forall_norm_norm_le {α E : Type*} [SeminormedAddGroup E] {Φ : α → E}
    (h : ∃ c, ∀ x, ‖Φ x‖ ≤ c) : ∃ c, ∀ x, ‖‖Φ x‖‖ ≤ c :=
  let ⟨c, hc⟩ := h
  ⟨c, fun x ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hc x)⟩

/-! ### The inner integral on the domain -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
  {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **Where the outer factor does not vanish, the integral over the inner variable reads its
function on the domain only**: for a threshold `t ≤ r` of the tests, at the fields
`A^in + A^out` at which `χ^{(n)}_t(Λ)` does not vanish, `g ‖A^in‖ ≤ r`
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`), and where the outer factor does not
vanish `g ‖A^out‖ ≤ r` (`mem_fluctDomain_of_regionOuterFactor_ne_zero`); so the function and its
restriction to the domain `g ‖A‖_∞ ≤ r` have the same integral (`regionInnerIntegral_congr`). -/
theorem regionOuterFactor_smul_regionInnerIntegral_indicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t t' : ℝ≥0∞} {r : ℝ} (htr : t ≤ ENNReal.ofReal r)
    (X R : Finset (C.s (n + 1) hk).Idx) (f : (S.unitBonds → LieSpace S.P.hG) → E)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionOuterFactor Λ t t' X R r Aout •
        S.regionInnerIntegral Λ t ((fluctDomain S.P.hG S.g r).indicator f) Aout =
      S.regionOuterFactor Λ t t' X R r Aout • S.regionInnerIntegral Λ t f Aout := by
  rcases eq_or_ne (S.regionOuterFactor Λ t t' X R r Aout) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  refine congrArg _ (S.regionInnerIntegral_congr fun Ain hχ ↦ Set.indicator_of_mem ?_ _)
  exact σ.innerOuterFluct_mem_fluctDomain_iff.2
    ⟨CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero htr hχ,
      S.mem_fluctDomain_of_regionOuterFactor_ne_zero h0⟩

end HistoryTests.BoundaryChangeStep

/-! ### The integrand of a new term at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Pointwise

variable {T} {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds Ω → G.carrier}

/-- **For a union outside the start of the cascade the integrand of the new term vanishes**: its
outer factor carries `𝟏_Λ = 0` (`regionOuterFactor_eq_zero_of_not_subset`). -/
theorem stepTermIntegrand_eq_zero_of_not_subset (hΛ : ¬Λ ⊆ C.cascadeStart hk Ω R)
    (Φ : GField G (C.cellNum n) → E)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = 0 := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact stepTermIntegrand_of_notMem_regularSet hw
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact stepTermIntegrand_of_notMem_outerPreDomain hA
  exact (stepTermIntegrand_of_mem hw hA).trans (smul_eq_zero_of_left (mul_eq_zero_of_right _
    ((T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor_eq_zero_of_not_subset hΛ _ _ _ _ _))
    _)

/-- **The integrand of a new term on `𝒜'_out`**: at a field `W ∈ 𝒲`, for a threshold
`ϑ_n ≤ (π/2) C₁₂ ε_n`, the integrand of the new term is, on `𝒜'_out`, the factors
`χ_{n+1} e^{E₀} z^{(n)}` times the outer factor times the integral over the inner variable of the
factors of the integrand over `A`, the indicator of the domain dropped
(`BoundaryChangeStep.regionOuterFactor_smul_regionInnerIntegral_indicator`), and `0` off
`𝒜'_out`. -/
theorem stepTermIntegrand_eq_indicator (hw : w ∈ T.regularSet Ω Vout)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (Φ : GField G (C.cellNum n) → E) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout =
      ((T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ).indicator fun Aout ↦
        H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) •
          ((T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
              (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
            (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ (H.ϑ n)
              (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout) := by
  funext Aout
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  · refine (stepTermIntegrand_of_mem hw hA).trans (Eq.trans ?_ (Set.indicator_of_mem hA _).symm)
    exact (mul_smul _ _ _).trans (congrArg _
      (BoundaryChangeStep.regionOuterFactor_smul_regionInnerIntegral_indicator
        (T.fibreStep (.ofCascade Ω R Λ) w Vout) hϑ _ _ _ Aout))
  · exact (stepTermIntegrand_of_notMem_outerPreDomain hA).trans
      (Set.indicator_of_notMem hA _).symm

/-- **The norm of the factors of the integrand over `A` is the same factors at `‖Φ‖`**, on the
domain and at a field `W ∈ 𝒲`: `ζ χ_n e^{-g_n⁻² 𝐆} ≥ 0` (`stepFieldWeight_nonneg`) and
`𝒥/𝒥|_{A=0} > 0` there (`stepJacobianRatio_pos`). -/
theorem norm_fluctFactor_eq (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) (Φ : GField G (C.cellNum n) → E) :
    ‖T.fluctFactor Ω Φ A w (T.outField Ω Vout)‖ =
      T.fluctFactor Ω (fun V ↦ ‖Φ V‖) A w (T.outField Ω Vout) := by
  simp only [fluctFactor, stepFluctFactor]
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg
    (H.stepFieldWeight_nonneg ℓ _ T.g _ _) (T.stepJacobianRatio_pos Ω hw hA).le)]

/-- **The factors of the integrand over `A` at a nonnegative real function are nonnegative**, on
the domain and at a field `W ∈ 𝒲` (`norm_fluctFactor_eq`). -/
theorem fluctFactor_nonneg (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → ℝ}
    (hΦ : ∀ V, 0 ≤ Φ V) : 0 ≤ T.fluctFactor Ω Φ A w (T.outField Ω Vout) := by
  have hΦ' : (fun V ↦ ‖Φ V‖) = Φ := funext fun V ↦ Real.norm_of_nonneg (hΦ V)
  exact (norm_nonneg _).trans_eq ((norm_fluctFactor_eq hw hA Φ).trans (by rw [hΦ']))

/-- **The term of a region at a nonnegative real function is nonnegative**, at a field `W ∈ 𝒲`:
its function is nonnegative (`fluctFactor_nonneg`), and so is the term of a region of any
nonnegative function (`BoundaryChangeStep.regionChangeIntegral_nonneg`). -/
theorem regionChangeTerm_nonneg (hw : w ∈ T.regularSet Ω Vout) {Φ : GField G (C.cellNum n) → ℝ}
    (hΦ : ∀ V, 0 ≤ Φ V) : 0 ≤ T.regionChangeTerm Ω R t' Λ Φ w Vout :=
  BoundaryChangeStep.regionChangeIntegral_nonneg _ _ _ _ _ _
    (Set.indicator_nonneg fun _ hA ↦ fluctFactor_nonneg hw hA hΦ)

/-- **The term of a region at a nonnegative function, times nonnegative outer factors, is
nonnegative**, at a field `W ∈ 𝒲`: `χ_{n+1} e^{E₀} z^{(n)} ≥ 0` (`stepOuterWeight_nonneg`) and
`regionChangeTerm_nonneg`. -/
theorem outerFactor_smul_regionChangeTerm_nonneg (hw : w ∈ T.regularSet Ω Vout)
    {Φ : GField G (C.cellNum n) → ℝ} (hΦ : ∀ V, 0 ≤ Φ V) {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hf : ∀ V, 0 ≤ f V) : 0 ≤ T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout :=
  smul_nonneg (mul_nonneg (hf _) (stepOuterWeight_nonneg ..)) (regionChangeTerm_nonneg hw hΦ)

/-- **The integrand of a new term at a nonnegative real function is nonnegative**: the factors
`χ_{n+1} e^{E₀} z^{(n)}`, the outer factor, the tests and `ζ χ_n e^{-g_n⁻² 𝐆}` are nonnegative, and
`𝒥/𝒥|_{A=0} > 0` on the domain (`stepJacobianRatio_pos`). -/
theorem stepTermIntegrand_nonneg {Φ : GField G (C.cellNum n) → ℝ} (hΦ : ∀ V, 0 ≤ Φ V)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    0 ≤ T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact (stepTermIntegrand_of_notMem_regularSet hw).ge
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact (stepTermIntegrand_of_notMem_outerPreDomain hA).ge
  rw [stepTermIntegrand_of_mem hw hA]
  refine smul_nonneg (mul_nonneg (stepOuterWeight_nonneg ..)
    (BoundaryChangeStep.regionOuterFactor_nonneg ..))
    (BoundaryChangeStep.regionInnerIntegral_nonneg _ _
      (fun _ ↦ Set.indicator_nonneg (fun A hA ↦ ?_) _) _)
  exact fluctFactor_nonneg hw hA hΦ

/-- **The integrand of a new term is bounded in norm by the integrand at `‖Φ‖`** (implicit in the
Core; the argument here applies `thm:step-identity` to `‖Φ‖`, the norm form of the positivity of
the terms (proof of `thm:inductive`(i))), at every point: the scalar factors are
nonnegative, `‖∫ χ^{(n)}(Λ) F‖ ≤ ∫ χ^{(n)}(Λ) ‖F‖` (`norm_regionInnerIntegral_le`), and
`‖F‖` is `F` at `‖Φ‖` on the domain (`norm_fluctFactor_eq`). -/
theorem norm_stepTermIntegrand_le (Φ : GField G (C.cellNum n) → E)
    (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ ≤
      T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · rw [stepTermIntegrand_of_notMem_regularSet hw, stepTermIntegrand_of_notMem_regularSet hw,
      norm_zero]
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · rw [stepTermIntegrand_of_notMem_outerPreDomain hA,
      stepTermIntegrand_of_notMem_outerPreDomain hA, norm_zero]
  have h₀ : 0 ≤ H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
        (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout :=
    mul_nonneg (stepOuterWeight_nonneg ..) (BoundaryChangeStep.regionOuterFactor_nonneg ..)
  rw [stepTermIntegrand_of_mem hw hA, stepTermIntegrand_of_mem hw hA, norm_smul, smul_eq_mul,
    Real.norm_of_nonneg h₀]
  refine mul_le_mul_of_nonneg_left ((BoundaryChangeStep.norm_regionInnerIntegral_le ..).trans_eq
    (BoundaryChangeStep.regionInnerIntegral_congr _ fun Ain _ ↦ ?_)) h₀
  exact (norm_indicator_eq_indicator_norm ..).trans
    (congrFun (Set.indicator_congr fun A hA ↦ norm_fluctFactor_eq hw hA Φ) _)

end Pointwise

/-! ### The integrand of a new term over the outer variable -/

/-- **The integrand of a new term is integrable over the outer variable** (Core, implicit in the
proof of `lem:step-term`), at a field `W ∈ 𝒲` and a field `V^{out}_n`, under the hypotheses of
`prop:boundary-change` on the numbers with `Λ_n ⊆ W(Ω_{n+1})` and `ϑ_n ≤ (π/2) C₁₂ ε_n`, for a set
`𝖱` of cubes of `Ω^{∼-1}_{n+1}` and a bounded Borel function `Φ`: where the plaquette tests of
`Ω^{∼2}_{n+1}` fail, or `Λ` lies outside the start of the cascade, it vanishes; elsewhere it is
`χ_{n+1} e^{E₀} z^{(n)}` times the integrand over the outer variable of the term of the region on
`𝒜'_out` (`stepTermIntegrand_eq_indicator`), which is integrable there
(`Holds.integrableOn_regionOuterFactor_smul_regionInnerIntegral`, by `prop:boundary-change`(ii)),
the factors of the integrand over `A` being integrable on the domain
(`integrableOn_fluctFactor`). -/
theorem integrable_stepTermIntegrand {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → E} (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) :
    Integrable (T.stepTermIntegrand Ω R t' Λ Φ w Vout) := by
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0
  · rw [show T.stepTermIntegrand Ω R t' Λ Φ w Vout = 0 from
      funext fun _ ↦ stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP]
    exact integrable_zero _ _ _
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  swap
  · rw [show T.stepTermIntegrand Ω R t' Λ Φ w Vout = 0 from
      funext fun _ ↦ stepTermIntegrand_eq_zero_of_not_subset hΛ Φ _]
    exact integrable_zero _ _ _
  have hS : (T.fibreStep (.ofCascade Ω R Λ) w Vout).Hyp B O :=
    T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP
  have h := T.boundaryChangeHolds hB
  have hΛ' : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade Ω R Λ).R := by
    rw [Label.StepChoice.ofCascade_R_of_subset hR]
    exact hΛ
  rw [stepTermIntegrand_eq_indicator hw hϑ]
  refine (integrable_indicator_iff (h.isOpen_outerPreDomain hS Λ).measurableSet).2 ?_
  exact (h.integrableOn_regionOuterFactor_smul_regionInnerIntegral hS hΛ' le_rfl hϑ t'
    (CubeSystem.refine_subset_innerCubes_sdiff hΛ) R
    (T.integrableOn_fluctFactor hΦm hΦb Ω Vout hw)).smul _

/-- **The term of a region of the identity of the step is the integral over the outer variable of
the integrand of the new term** (Core, the proof of `lem:step-term`, "The change of variables"), at
a field `W ∈ 𝒲` and a field `V^{out}_n`, under the hypotheses of `prop:boundary-change` on the
numbers with `Λ_n ⊆ W(Ω_{n+1})` and `ϑ_n ≤ (π/2) C₁₂ ε_n`, for a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}`, a bounded Borel function `Φ` and every function `f` of the gauge fields of
`T^{(n+1)}`:

`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm =
  ∫ f · stepTermIntegrand(A'^{out}) dA'^{out}`.

Where the plaquette tests of `Ω^{∼2}_{n+1}` fail at the reference field of the fibre both sides
vanish (`fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero`,
`stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero`); for a union outside the start of the
cascade `𝟏_Λ ≡ 0`; elsewhere the hypotheses of `prop:boundary-change` hold at the step of the fibre
(`hyp_toBoundaryChangeStep`), and the term of the region is the integral over `𝒜'_out` of the outer
factor times the integral over the inner variable
(`Holds.regionChangeIntegral_eq_setIntegral_outerPreDomain`), which is the integrand of the new term
there (`stepTermIntegrand_eq_indicator`). -/
theorem outerFactor_smul_regionChangeTerm_eq_integral {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → E} (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c)
    (f : GField G (C.cellNum (n + 1)) → ℝ) :
    T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout =
      ∫ Aout, f (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) •
        T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout := by
  rw [integral_smul]
  by_cases hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) = 0
  · rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Aout ↦
      stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP), smul_zero]
    by_cases hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) = 0
    · rw [outerFactor, stepOuterFactor, stepOuterWeight, hχ, zero_mul, zero_mul, mul_zero,
        zero_smul]
    rw [T.regionChangeTerm_eq_zero_of_forall_fluctFactor_eq_zero t' fun A hA ↦
      T.fluctFactor_eq_zero_of_plaquetteTestProduct_eq_zero Ω hw hP hχ Φ hA, smul_zero]
  by_cases hΛ : Λ ⊆ C.cascadeStart hk Ω R
  swap
  · rw [T.regionChangeTerm_eq_zero_of_not_subset t' Φ hΛ, smul_zero,
      integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Aout ↦
        stepTermIntegrand_eq_zero_of_not_subset hΛ Φ Aout), smul_zero]
  have hS : (T.fibreStep (.ofCascade Ω R Λ) w Vout).Hyp B O :=
    T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP
  have h := T.boundaryChangeHolds hB
  have hΛ' : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade Ω R Λ).R := by
    rw [Label.StepChoice.ofCascade_R_of_subset hR]
    exact hΛ
  have key : T.regionChangeTerm Ω R t' Λ Φ w Vout =
      ∫ Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG in
        (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ,
        (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
            (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout •
          (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral Λ (H.ϑ n)
            (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) Aout :=
    h.regionChangeIntegral_eq_setIntegral_outerPreDomain hS hΛ' le_rfl hϑ t'
      (CubeSystem.refine_subset_innerCubes_sdiff hΛ) R
      (T.integrableOn_fluctFactor hΦm hΦb Ω Vout hw)
  rw [key, stepTermIntegrand_eq_indicator hw hϑ, outerFactor, stepOuterFactor, mul_smul]
  exact congrArg _ ((integral_smul _ _).symm.trans
    (integral_indicator (h.isOpen_outerPreDomain hS Λ).measurableSet).symm)

/-! ### The bound at a fibre -/

/-- **The lower integral of the norm of the integrand of a new term is at most the term of its
region at `‖Φ‖`** (implicit in the Core; the argument here applies
`thm:step-identity` to `‖Φ‖`, the norm form of the positivity of the terms (proof of
`thm:inductive`(i))), at a fibre, under the hypotheses of
`prop:boundary-change` on the numbers with `Λ_n ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n` and a
threshold `t' ≤ ϑ_n`, for a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}` and a bounded Borel `Φ`:

`∫⁻∫⁻∫⁻ ‖stepTermIntegrand Φ‖ dA'^{out} dW dV^{out}_n ≤
  ∫∫_{W ∈ 𝒲} χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm ‖Φ‖ dW dV^{out}_n`.

The norm is at most the integrand at `‖Φ‖` (`norm_stepTermIntegrand_le`), which is nonnegative and
integrable over `A'^{out}` (`integrable_stepTermIntegrand`) with integral the term of the region
(`outerFactor_smul_regionChangeTerm_eq_integral`); this is nonnegative and integrable on `T₂`
(`integrableOn_smul_regionChangeTerm`), so its iterated lower integral is that of its integral
(`lintegral_lintegral_indicator_ofReal`). -/
theorem lintegral_enorm_stepTermIntegrand_le {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    {Ω : ℓ.newRegions hk} (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → E} (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) :
    ∫⁻ Vout, ∫⁻ w, ∫⁻ Aout, ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ₑ
        ∂volume ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal (∫ Vout, ∫ w in T.regularSet Ω Vout,
        T.outerFactor Ω (fun _ ↦ 1) w Vout • T.regionChangeTerm Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)) := by
  have hΨm : StronglyMeasurable fun V ↦ ‖Φ V‖ := hΦm.norm
  have hΨb := exists_forall_norm_norm_le hΦb
  have hfib : ∀ Vout, ∀ w ∈ T.regularSet Ω Vout,
      T.outerFactor Ω (fun _ ↦ 1) w Vout • T.regionChangeTerm Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout =
        ∫ Aout, T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout := fun Vout w hw ↦ by
    simpa only [one_smul] using
      T.outerFactor_smul_regionChangeTerm_eq_integral hB hN hΛn hR t' Λ hw hϑ hΨm hΨb fun _ ↦ 1
  refine (lintegral_mono fun Vout ↦ lintegral_mono fun w ↦ ?_).trans
    (lintegral_lintegral_indicator_ofReal (T.measurableSet_outerDomain Ω)
      (T.integrableOn_smul_regionChangeTerm hB hN Ω hΛn hR ht' Λ hΨm hΨb measurable_const
        ⟨1, fun _ ↦ by simp⟩)
      fun _ hp ↦ outerFactor_smul_regionChangeTerm_nonneg hp (fun _ ↦ norm_nonneg _)
        fun _ ↦ zero_le_one).le
  by_cases hw : w ∈ T.regularSet Ω Vout
  · rw [Set.indicator_of_mem (show (Vout, w) ∈ T.outerDomain Ω from hw), hfib Vout w hw,
      ofReal_integral_eq_lintegral_ofReal
        (T.integrable_stepTermIntegrand hB hN hΛn hR t' Λ hw hϑ hΨm hΨb)
        (ae_of_all _ fun _ ↦ stepTermIntegrand_nonneg (fun _ ↦ norm_nonneg _) _ _ _)]
    exact lintegral_mono fun Aout ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_stepTermIntegrand_le Φ w Vout Aout)
  · rw [Set.indicator_of_notMem (show (Vout, w) ∉ T.outerDomain Ω from hw)]
    simp only [stepTermIntegrand_of_notMem_regularSet hw, eNorm_zero, lintegral_zero, le_refl]

/-- **At a fibre, the lower integrals of the norms of the new integrands sum to at most the lower
integral of the norm of `χ_n(Ω_n) Φ`** (implicit in the Core; the argument here applies
`thm:step-identity` to `‖Φ‖`, the norm form of the positivity of the terms (proof of
`thm:inductive`(i))), under the hypotheses of `integral_labelTest_eq_sum_regionChangeTerm` with
`ϑ_n ≤ (π/2) C₁₂ ε_n`, for a bounded Borel `Φ`:

`Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫⁻∫⁻∫⁻ ‖stepTermIntegrand Φ‖ dA'^{out} dW dV^{out}_n ≤
  ∫⁻ ‖χ_n(Ω_n) Φ(V_n)‖ dV_n`.

Each summand is at most the term of its region at `‖Φ‖` (`lintegral_enorm_stepTermIntegrand_le`),
these terms are nonnegative, and their sum is the left side of `eq:step-identity` at `‖Φ‖`
(`integral_labelTest_eq_sum_regionChangeTerm` at `E = ℝ` and `f = 1`); `‖Φ‖` satisfies the
hypotheses of `thm:step-identity` where `Φ` does. -/
theorem sum_lintegral_enorm_stepTermIntegrand_le {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : ℓ.newRegions hk, ℓ.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    {Φ : GField G (C.cellNum n) → E} (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        H.StepTestsPass ℓ σ (GField.glue ℓ.haarBonds Vj T.F) → IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε)) :
    ∑ Ω : ℓ.newRegions hk, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ,
        ∫⁻ Vout, ∫⁻ w, ∫⁻ Aout, ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ₑ
          ∂volume ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) ≤
      ∫⁻ Vj : ℓ.haarBonds → G.carrier,
        ‖H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F)‖ₑ
        ∂(Measure.pi fun _ ↦ haar G) := by
  have hΨm : StronglyMeasurable fun V ↦ ‖Φ V‖ := hΦm.norm
  have hΨb := exists_forall_norm_norm_le hΦb
  let I (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (Λ : Finset (C.r (n + 1) hk).Idx) :
      ℝ :=
    ∫ Vout, ∫ w in T.regularSet Ω Vout, T.outerFactor Ω (fun _ ↦ 1) w Vout •
      T.regionChangeTerm Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout
      ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)
  have hI : ∀ Ω R Λ, 0 ≤ I Ω R Λ := fun Ω R Λ ↦ integral_nonneg fun Vout ↦
    setIntegral_nonneg (T.isStepReferenceFamily Ω Vout).measurableSet fun _ hw ↦
      outerFactor_smul_regionChangeTerm_nonneg hw (fun _ ↦ norm_nonneg _) fun _ ↦ zero_le_one
  have hsum : ∑ Ω, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ, ENNReal.ofReal (I Ω R Λ) =
      ENNReal.ofReal (∑ Ω, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ, I Ω R Λ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun Ω _ ↦ sum_nonneg fun R _ ↦ sum_nonneg fun Λ _ ↦
      hI Ω R Λ]
    refine Finset.sum_congr rfl fun Ω _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ ↦ sum_nonneg fun Λ _ ↦ hI Ω R Λ]
    exact Finset.sum_congr rfl fun R _ ↦ (ENNReal.ofReal_sum_of_nonneg fun Λ _ ↦ hI Ω R Λ).symm
  have hid := integral_labelTest_eq_sum_regionChangeTerm T hB hN hΛ ht' hΨm hΨb (hΦu.comp _)
    (fun σ Vj hne ↦ hreg σ Vj (smul_ne_zero (left_ne_zero_of_smul hne)
      (norm_ne_zero_iff.1 (right_ne_zero_of_smul hne)))) (f := fun _ ↦ 1) measurable_const
    ⟨1, fun _ ↦ by simp⟩
  refine (sum_le_sum fun Ω _ ↦ sum_le_sum fun R hR ↦ sum_le_sum fun Λ _ ↦
    T.lintegral_enorm_stepTermIntegrand_le hB hN (hΛ Ω) (mem_powerset.1 hR) ht' Λ hϑ hΦm
      hΦb).trans ?_
  refine hsum.trans_le ((congrArg ENNReal.ofReal hid.symm).trans_le ?_)
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun Vj ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm, norm_smul, norm_smul, norm_norm, one_mul]

end HistoryTests.StepIdentitySetting

/-! ### Lower integrals over the fibres of a term -/

namespace DensityTerm.ComponentForm

variable {n : ℕ} {t : DensityTerm C G n} (f : t.ComponentForm)

/-- **The lower integral over the fields of a term is the lower integral over the fields of the
components of the lower integral over the Haar bonds** (Tonelli's theorem for the product
`τ_{V_n} × ∏_X τ_X` of `def:density`(iv), with the densities of the components in the integrand), for an a.e.-measurable function: the companion of
`integral_eq_integral_fibrePoint` for lower integrals. -/
theorem lintegral_eq_lintegral_fibrePoint {F : t.Field → ℝ≥0∞} (hF : AEMeasurable F t.measure) :
    ∫⁻ x, F x ∂t.measure =
      ∫⁻ φ, ∫⁻ Vj, (f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) : ℝ≥0∞) * F (f.fibrePoint φ Vj)
        ∂(Measure.pi fun _ ↦ haar G) ∂f.componentMeasure := by
  have hs := f.measurePreserving_splitWeight.symm
  have hm := f.measurable_splitWeight.coe_nnreal_ennreal
  have hF' := (hs.aemeasurable_comp_iff f.split.symm.measurableEmbedding).2 hF
  rw [← hs.lintegral_comp_emb f.split.symm.measurableEmbedding]
  refine (lintegral_withDensity_eq_lintegral_mul₀' hm.aemeasurable hF').trans ?_
  exact lintegral_prod_symm _ ((aemeasurable_withDensity_ennreal_iff f.measurable_splitWeight).1 hF')

end DensityTerm.ComponentForm

/-! ### The new terms of a term of a density -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {S : DensitySpaces N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

variable {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx} in
/-- **Tonelli's theorem for the new term**: the lower integral of the norm of its integrand is at
most the iterated lower integral over the fields `φ` of the components and the variables
`(V^{out}_n, W, A'^{out})` of the step of the integrand at the fibre of `φ`
(`lintegral_prod_le`). -/
theorem lintegral_enorm_stepTermIntegrand_le_lintegral_fibre :
    ∫⁻ y, ‖t.stepTermIntegrand c D f T hT Ω R t' Λ y‖ₑ ∂(t.stepTermMeasure c f T Ω R Λ) ≤
      ∫⁻ φ, ∫⁻ Vout, ∫⁻ w, ∫⁻ Aout,
        ‖(T.componentFibre hT f φ).stepTermIntegrand Ω R t' Λ (f.fibreExpExponent c D φ) w Vout
          Aout‖ₑ ∂volume ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)
        ∂f.componentMeasure :=
  (lintegral_prod_le _).trans (lintegral_mono fun _ ↦ (lintegral_prod_le _).trans
    (lintegral_mono fun _ ↦ lintegral_prod_le _))

/-- **The lower integrals of the norms of the new integrands of a term sum to at most that of its
integrand** (implicit in the Core; the argument here applies
`thm:step-identity` to `‖Φ‖`, the norm form of the positivity of the terms (proof of
`thm:inductive`(i))), under the hypotheses of the identity of the step for a term
(`IsDensityTerm.complexIntegral_eq_integral_regionChangeSum`) with `ϑ_n ≤ (π/2) C₁₂ ε_n`, but no
integrability:

`Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫⁻ ‖stepTermIntegrand‖ d𝐓_{n+1} ≤ ∫⁻ ‖χ_n(Ω_n) Φ‖ dτ`.

Tonelli's theorem over the fields `φ` of the components and the variables of the step
(`lintegral_prod_le`), the sums inside the lower integral over `φ` (`le_lintegral_finsetSum`), the
bound at almost every fibre (`StepIdentitySetting.sum_lintegral_enorm_stepTermIntegrand_le`, where
`Φ` is invariant), and Tonelli's theorem for the splitting of the fields of the term
(`lintegral_eq_lintegral_fibrePoint`). -/
theorem IsDensityTerm.sum_lintegral_enorm_stepTermIntegrand_le (ht : t.IsDensityTerm c D S)
    (hf : f.StateLocal) (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M)
    (hΦu : f.IsStepGaugeInvariant c D hk)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.DataRegularAtStep c (fun Ω => (T.W Ω).sites) (c.historyTests.newDataConstant T.ε))
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : t.label.newRegions hk, t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) :
    ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
        ∫⁻ y, ‖t.stepTermIntegrand c D f T hT Ω R t' Λ y‖ₑ ∂(t.stepTermMeasure c f T Ω R Λ) ≤
      ∫⁻ x, ‖t.integrand x‖ₑ ∂t.measure := by
  refine (sum_le_sum fun Ω _ ↦ sum_le_sum fun R _ ↦ sum_le_sum fun Λ _ ↦
    lintegral_enorm_stepTermIntegrand_le_lintegral_fibre).trans ?_
  refine ((sum_le_sum fun Ω _ ↦ (sum_le_sum fun R _ ↦ le_lintegral_finsetSum _ _).trans
    (le_lintegral_finsetSum _ _)).trans (le_lintegral_finsetSum _ _)).trans ?_
  rw [f.lintegral_eq_lintegral_fibrePoint t.measurable_integrand.eNorm.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [hΦu] with φ hφ
  have he : ∀ Vj : t.haarBonds → G.carrier, (f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) : ℝ≥0∞) * ‖t.integrand (f.fibrePoint φ Vj)‖ₑ =
      ‖c.historyTests.labelTest t.label (GField.glue t.haarBonds Vj (f.rest φ)) •
        f.fibreExpExponent c D φ (GField.glue t.haarBonds Vj (f.rest φ))‖ₑ := fun Vj ↦ by
    rw [← ht.integrand_fibrePoint f, NNReal.smul_def, eNorm_smul, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  simp_rw [he]
  exact (T.componentFibre hT f φ).sum_lintegral_enorm_stepTermIntegrand_le hB hN hΛ hϑ ht'
    (ht.measurable_fibreExpExponent_right f φ).stronglyMeasurable (f.exists_norm_fibreExpExponent_le hΦb φ) hφ
    fun σ Vj hne hP ↦ hreg.isRegularData_fibre hf φ Vj hne σ hP

/-- **The integrand of each new term is integrable** (Core, `lem:step-term`, `def:density`(iv) and
`thm:inductive`(i) with its proof, "The positivity of the terms": the new terms are terms of
`ϱ_{n+1}`, whose measures `F 𝐓_{n+1}` are finite for bounded Borel `F`), under the
hypotheses of the identity of the step for a term
(`IsDensityTerm.complexIntegral_eq_sum_complexIntegral_stepTerm`), for a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}`: it is Borel (`measurable_stepTermIntegrand`), and the lower integral of its norm is
at most that of the old integrand (`IsDensityTerm.sum_lintegral_enorm_stepTermIntegrand_le`), which
is finite (`hint`). -/
theorem IsDensityTerm.integrable_stepTermIntegrand (ht : t.IsDensityTerm c D S)
    (hf : f.StateLocal) (hint : Integrable t.integrand t.measure)
    (hΦb : ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M) (hΦu : f.IsStepGaugeInvariant c D hk)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.DataRegularAtStep c (fun Ω => (T.W Ω).sites) (c.historyTests.newDataConstant T.ε))
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω : t.label.newRegions hk, t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) (Ω : t.label.newRegions hk) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ∈ (t.label.regionInnerCubes Ω).powerset) (Λ : Finset (C.r (n + 1) hk).Idx) :
    Integrable (t.stepTermIntegrand c D f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ) := by
  refine ⟨(t.measurable_stepTermIntegrand c D f T hT Ω R t' Λ ht hB hN (hΛ Ω)).aestronglyMeasurable,
    lt_of_le_of_lt ?_ hint.2⟩
  refine le_trans ?_
    (ht.sum_lintegral_enorm_stepTermIntegrand_le hf hΦb hΦu T hT hreg hB hN hΛ hϑ ht')
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (mem_univ Ω))
  refine le_trans ?_ (single_le_sum (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) hR)
  exact single_le_sum (f := fun Λ ↦ ∫⁻ y, ‖t.stepTermIntegrand c D f T hT Ω R t' Λ y‖ₑ
    ∂(t.stepTermMeasure c f T Ω R Λ)) (fun _ _ ↦ zero_le) (mem_univ Λ)

end CoreTerm

end WilsonLoop

end CoreLean
