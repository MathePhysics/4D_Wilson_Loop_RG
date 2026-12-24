module

public import CoreLean.WilsonLoop.Core.StepTermSum

@[expose] public section

/-!
# The sum over the regions `Λ_{n+1}` outside the integrals over `V^{out}_n` and `W` — `eq:step-term`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`, `eq:step-term`) writes the
step as a sum over `Ω_{n+1}`, `𝖱` and the unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`, each term an
integral of its own over `V^{out}_n`, `W` and the outer variable.  `Core/StepTermSum.lean` forms
the term of `(Ω_{n+1}, 𝖱, Λ)` at each fibre `(V^{out}_n, W)`; this file takes the sum over `Λ` out
of the integrals over `W ∈ 𝒲(V^{out}_n)` and `V^{out}_n`.  The proof of `lem:step-term` does so
without comment; the exchange needs each summand to be integrable on the domain
`T₂ = {(V^{out}_n, W) | W ∈ 𝒲(V^{out}_n)}` of the two integrals, which this file proves.

* **Bounds uniform on `T₂`.**  The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`
  (`outerFactor`) are bounded for a bounded `f`: the test lies in `[0, 1]`, `E₀` does not depend on
  the fibre, and `z^{(n)}` at the reference field is at most `(L^{3d} e^{d/3})^{#𝖼'}`
  (`lem:jacobian-factor`(ii),(iv), `centralFactor_stepReference_le`).  The term of
  `(Ω_{n+1}, 𝖱, Λ)` before the change of variables is at most the volume of the domain of the
  integral over `A` times the uniform bound of the integrand over `A`
  (`exists_forall_norm_fluctIntegrand_le`).
* **Integrability.**  The summand of `Λ` is Borel on `T₂`
  (`aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp`, with the weight `𝟏_Λ`)
  and bounded, and the product of the Haar measures is finite.  After the change of variables it
  is the same function on `T₂` (`integrableOn_smul_regionChangeTerm`).
* **The exchange.**  Fubini on the Borel set `T₂` (`integral_setIntegral_finsetSum`) takes the sum
  out of both integrals at once.  This needs no hypothesis of `prop:boundary-change`: it holds for
  the terms before the change of variables (`term_eq_sum_integral_regionFluctIntegral`).  The
  change of variables of each region is then applied fibre by fibre
  (`outerFactor_smul_regionFluctIntegral_eq`).

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.exists_forall_abs_stepOuterWeight_le`,
  `StepIdentitySetting.exists_forall_abs_outerFactor_le`,
  `StepIdentitySetting.exists_forall_norm_regionFluctIntegral_le`: the bounds uniform on `T₂`.
* `StepIdentitySetting.outerFactor_smul_regionFluctIntegral_eq`: the summand of `Λ` after the
  change of variables, at every `W ∈ 𝒲`.
* `StepIdentitySetting.integrableOn_smul_regionFluctIntegral`,
  `StepIdentitySetting.integrableOn_smul_regionChangeTerm`: the summand of `Λ`, before and after
  the change of variables, is integrable on `T₂`.
* `StepIdentitySetting.term_eq_sum_integral_regionFluctIntegral`,
  `StepIdentitySetting.term_eq_sum_integral_regionChangeTerm`: the term of `(Ω_{n+1}, 𝖱)` is the
  sum over `Λ` of the integrals of the terms of `(Ω_{n+1}, 𝖱, Λ)`, before and after the change of
  variables.
* `HistoryTests.integral_labelTest_eq_sum_regionChangeTerm`: `eq:step-identity` followed by the
  change of variables of every region, with the three sums of `eq:step-term` outside the
  integrals.

## Implementation notes

* **Product form or ratio.**  The outer factors and the term of `Λ` are bounded separately: the
  bound of `z^{(n)}` at the reference field (`centralFactor_le`) and that of the Jacobian ratio
  (`exists_forall_abs_stepJacobianRatio_le`) are both uniform, so the bound of their product
  (`exists_forall_centralFactor_mul_abs_stepJacobianRatio_le`) is not needed here.

## References

* Core, `lem:step-term` and its proof ("We insert `1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}`", "The change of
  variables"), `eq:step-term`, the remark after `def:step-operation`, `thm:step-identity`,
  `lem:jacobian-factor`(ii),(iv).
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}

namespace StepIdentitySetting

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : GField G (C.cellNum n) → E}

/-! ### Bounds uniform on `T₂` -/

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` of `eq:step-identity` are bounded uniformly on
`T₂`** (Core, `def:step-weights`(iii), `eq:step-constant`, `lem:jacobian-factor`(ii),(iv)): the
test lies in `[0, 1]` (`regionTest_mem_Icc`), `E₀` reads only `g_n`, `ε_n` and `Ω_{n+1}`, and the
factor `z^{(n)}` of the central bonds at the reference field of a field `W ∈ 𝒲` is at most
`(L^{3d} e^{d/3})^{#𝖼'}` (`centralFactor_stepReference_le`). -/
theorem exists_forall_abs_stepOuterWeight_le (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      |H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout)| ≤ c := by
  set d := Module.finrank ℝ (GaugeGroup.LieSpace H.cubeTest.hG)
  set e := Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
    ((C.r (n + 1) hk).unionSites Ω))
  have he : 0 < e := Real.exp_pos _
  refine ⟨e * ((C.L : ℝ) ^ (3 * d) * Real.exp (d / 3)) ^ (ℓ.stepCoordinateSets T.hLR Ω).coarse.card,
    fun Vout w hw ↦ ?_⟩
  rw [abs_of_nonneg (stepOuterWeight_nonneg ..), stepOuterWeight]
  exact mul_le_mul (mul_le_of_le_one_left he.le (H.regionTest_mem_Icc ..).2)
    (T.centralFactor_stepReference_le Ω hw) (T.centralFactor_stepReference_nonneg Ω Vout w) he.le

/-- **The outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are bounded uniformly on `T₂`**, for a
bounded function `f` (`exists_forall_abs_stepOuterWeight_le`). -/
theorem exists_forall_abs_outerFactor_le {f : GField G (C.cellNum (n + 1)) → ℝ}
    (hfb : ∃ c, ∀ V', |f V'| ≤ c) (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      |T.outerFactor Ω f w Vout| ≤ c := by
  obtain ⟨cf, hcf⟩ := hfb
  obtain ⟨cO, hcO⟩ := T.exists_forall_abs_stepOuterWeight_le Ω
  refine ⟨cf * cO, fun Vout w hw ↦ ?_⟩
  rw [outerFactor, stepOuterFactor, abs_mul]
  have hcf₀ := (abs_nonneg _).trans (hcf (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)))
  exact mul_le_mul (hcf _) (hcO Vout w hw) (abs_nonneg _) hcf₀

/-- **The term of `(Ω_{n+1}, 𝖱, Λ)` before the change of variables is bounded uniformly on `T₂`**
(Core, tacit in the proof of `lem:step-term`), for a bounded function `Φ`: by the volume of the
domain of the integral over `A` (compact, `isCompact_fluctDomain`) times the uniform bound of the
integrand over `A` (`exists_forall_norm_fluctIntegrand_le`), since `𝟏_Λ` is at most `1`.  The
constant serves every `Λ`. -/
theorem exists_forall_norm_regionFluctIntegral_le (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (Ω : ℓ.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) :
    ∃ c, ∀ (Λ : Finset (C.r (n + 1) hk).Idx) (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ‖T.regionFluctIntegral Ω R t' Λ Φ w Vout‖ ≤ c := by
  obtain ⟨M, hM⟩ := T.exists_forall_norm_fluctIntegrand_le hΦb Ω R
  refine ⟨M * volume.real (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)),
    fun Λ Vout w hw ↦ norm_setIntegral_le_of_norm_le_const
      (isCompact_fluctDomain T.hyp.g_pos _).measure_lt_top fun A hA ↦ ?_⟩
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) CubeSystem.norm_regionIndicator_le_one).trans
    (hM Vout w hw A hA)

/-! ### The change of variables of one region, with the outer factors -/

/-- **The summand of a region `Λ` after the change of variables, at every `W ∈ 𝒲`** (Core,
`lem:step-term`, "The change of variables"): the outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`
times the terms of `(Ω_{n+1}, 𝖱, Λ)` before and after the change of variables agree, under the
hypotheses of `prop:boundary-change` on the numbers and `Λ_n ⊆ W(Ω_{n+1})`
(`smul_regionFluctIntegral_eq_smul_regionChangeTerm`, `mul_smul`). -/
theorem outerFactor_smul_regionFluctIntegral_eq {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (Ω : ℓ.newRegions hk) (hΛ : ℓ.Λ n ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (Φ : GField G (C.cellNum n) → E)
    (f : GField G (C.cellNum (n + 1)) → ℝ) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout) :
    T.outerFactor Ω f w Vout • T.regionFluctIntegral Ω R t' Λ Φ w Vout =
      T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout := by
  rw [outerFactor, stepOuterFactor, mul_smul, mul_smul,
    T.smul_regionFluctIntegral_eq_smul_regionChangeTerm hB hN Ω hΛ hR ht' Λ Φ Vout hw]

/-! ### Integrability on `T₂` -/

/-- **The summand of a region `Λ` is integrable on `T₂`** (Core, tacit in the proof of
`lem:step-term`, which takes the sum over `Λ_{n+1}` out of the integrals over `V^{out}_n` and
`W`), for bounded Borel functions `Φ` and `f`: the outer factors `f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`
times the term of `(Ω_{n+1}, 𝖱, Λ)` before the change of variables is Borel on `T₂`
(`aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp` with the weight `𝟏_Λ`,
`measurable_regionIndicator_fluctOnBonds`), and bounded there (`exists_forall_abs_outerFactor_le`,
`exists_forall_norm_regionFluctIntegral_le`), for the finite product of the Haar measures. -/
theorem integrableOn_smul_regionFluctIntegral (Ω : ℓ.newRegions hk)
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)
    (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    IntegrableOn (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
      T.outerFactor Ω f p.2 p.1 • T.regionFluctIntegral Ω R t' Λ Φ p.2 p.1)
      (T.outerDomain Ω) ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) := by
  obtain ⟨cO, hcO⟩ := T.exists_forall_abs_outerFactor_le hfb Ω
  obtain ⟨cI, hcI⟩ := T.exists_forall_norm_regionFluctIntegral_le hΦb Ω R t'
  refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ (cO * cI)
    ((ae_restrict_iff' (T.measurableSet_outerDomain Ω)).2
      (Filter.Eventually.of_forall fun p hp ↦ ?_))
  · exact (H.aestronglyMeasurable_smul_setIntegral_smul_stepFluctIntegrand_comp T.minimiserSetting
      T.F (T.W Ω) (T.isStepReferenceFamily Ω) T.hyp.mul_stepRadius_le
      T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl hf R hΦ
      (CubeSystem.measurable_regionIndicator_fluctOnBonds _ R T.g t' Λ)
      (μ := (Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G))
      (T.measurableSet_outerDomain Ω) (ψ := fun p ↦ p) measurable_id' fun _ hp ↦ hp :)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hcO p.1 p.2 hp) (hcI Λ p.1 p.2 hp) (norm_nonneg _)
    ((abs_nonneg _).trans (hcO p.1 p.2 hp))

/-- **The summand of a region `Λ` after the change of variables is integrable on `T₂`** (Core,
tacit in the proof of `lem:step-term`), under the hypotheses of `prop:boundary-change` on the
numbers and `Λ_n ⊆ W(Ω_{n+1})`, for bounded Borel functions `Φ` and `f`: on `T₂` it is the summand
before the change of variables (`outerFactor_smul_regionFluctIntegral_eq`), which is integrable
there (`integrableOn_smul_regionFluctIntegral`). -/
theorem integrableOn_smul_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (Ω : ℓ.newRegions hk) (hΛ : ℓ.Λ n ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    IntegrableOn (fun p : (ℓ.stepOutBonds Ω → G.carrier) ×
        ((ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) ↦
      T.outerFactor Ω f p.2 p.1 • T.regionChangeTerm Ω R t' Λ Φ p.2 p.1)
      (T.outerDomain Ω) ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun _ ↦ haar G)) :=
  (T.integrableOn_smul_regionFluctIntegral Ω R t' Λ hΦ hΦb hf hfb).congr_fun
    (fun p hp ↦ T.outerFactor_smul_regionFluctIntegral_eq hB hN Ω hΛ hR ht' Λ Φ f p.1 hp)
    (T.measurableSet_outerDomain Ω)

/-! ### The exchange -/

/-- **A term of `eq:step-identity` is the sum over the regions `Λ` of the integrals of the terms
of `(Ω_{n+1}, 𝖱, Λ)` before the change of variables** (Core, the remark after
`def:step-operation`: "inserting `1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}` into a term of
`eq:step-identity`"), for bounded Borel functions `Φ` and `f`:

`term(Ω_{n+1}, 𝖱) = Σ_Λ ∫∫ f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionFluctIntegral dW dV^{out}_n`.

At every fibre the integral over `A` is the sum over `Λ`
(`integral_fluctIntegrand_eq_sum_regionFluctIntegral`, with `integrableOn_fluctIntegrand`), and
Fubini on `T₂` (`integral_setIntegral_finsetSum`) takes the sum out of both integrals, each summand
being integrable on `T₂` (`integrableOn_smul_regionFluctIntegral`).  It needs no hypothesis of
`prop:boundary-change`. -/
theorem term_eq_sum_integral_regionFluctIntegral (Ω : ℓ.newRegions hk)
    (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞) (hΦ : StronglyMeasurable Φ)
    (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c) {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f)
    (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    T.term Ω R f Φ =
      ∑ Λ, ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout,
        T.outerFactor Ω f w Vout • T.regionFluctIntegral Ω R t' Λ Φ w Vout
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
  have hfib : ∀ Vout, ∀ w ∈ T.regularSet Ω Vout, T.integrand Ω R f Φ w (T.outField Ω Vout) =
      ∑ Λ, T.outerFactor Ω f w Vout • T.regionFluctIntegral Ω R t' Λ Φ w Vout :=
    fun Vout w hw ↦ by
      rw [integrand_outField, ← Finset.smul_sum,
        ← T.integral_fluctIntegrand_eq_sum_regionFluctIntegral Ω R t' Vout
          (T.integrableOn_fluctIntegrand hΦ hΦb Ω R Vout hw)]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun Vout ↦
    setIntegral_congr_fun (measurable_prodMk_left (T.measurableSet_outerDomain Ω))
      (hfib Vout))).trans ?_
  exact integral_setIntegral_finsetSum _ (T.measurableSet_outerDomain Ω)
    (f := fun Λ p ↦ T.outerFactor Ω f p.2 p.1 • T.regionFluctIntegral Ω R t' Λ Φ p.2 p.1)
    fun Λ _ ↦ T.integrableOn_smul_regionFluctIntegral Ω R t' Λ hΦ hΦb hf hfb

/-- **A term of `eq:step-identity` after the change of variables of every region `Λ`, with the sum
over `Λ` outside the integrals** (Core, `lem:step-term` and its proof, "The change of variables",
"We insert `1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}`"; the sum over `Λ_{n+1}` of `eq:step-term`): at a region
`Ω_{n+1}` and a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`, under the hypotheses of `prop:boundary-change`
on the numbers (`BoundaryChangeNumbers`) and `Λ_n ⊆ W(Ω_{n+1})`, for a threshold `t' ≤ ϑ_n` of the
regions and bounded Borel functions `Φ` and `f`,

`term(Ω_{n+1}, 𝖱) = Σ_Λ ∫∫ f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm dW dV^{out}_n`,

the sum over the unions `Λ` of cubes of `𝗋_{n+1}`: `term_eq_sum_integral_regionFluctIntegral` and,
at every fibre, `outerFactor_smul_regionFluctIntegral_eq`. -/
theorem term_eq_sum_integral_regionChangeTerm {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (Ω : ℓ.newRegions hk) (hΛ : ℓ.Λ n ⊆ (T.W Ω).sites) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    T.term Ω R f Φ =
      ∑ Λ, ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout,
        T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout
        ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
  rw [T.term_eq_sum_integral_regionFluctIntegral Ω R t' hΦ hΦb hf hfb]
  exact Finset.sum_congr rfl fun Λ _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun Vout ↦
    setIntegral_congr_fun (measurable_prodMk_left (T.measurableSet_outerDomain Ω)) fun _ hw ↦
      T.outerFactor_smul_regionFluctIntegral_eq hB hN Ω hΛ hR ht' Λ Φ f Vout hw)

end StepIdentitySetting

/-! ### The step identity followed by the change of variables of every region -/

/-- **`eq:step-identity` followed by the change of variables of every region `Λ`, in the form of
`eq:step-term`** (Core, `lem:step-term` and its proof, "The change of variables", the remark after
`def:step-operation`): under the hypotheses of `thm:step-identity`
(`integral_labelTest_eq_sum_step`) and those of `prop:boundary-change` on the numbers
(`BoundaryChangeNumbers`) with `Λ_n ⊆ W(Ω_{n+1})` at every region, taken once, for a threshold
`t' ≤ ϑ_n` of the regions,

`∫ f(M(V_n)) χ_n(Ω_n) Φ(V_n) dV_n = Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}}
  ∫∫ f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm dW dV^{out}_n`,

the sums over the regions `Label.newRegions`, the sets `𝖱` of cubes of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}` and the unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`, outside the integrals, as in
`eq:step-term`, with the term of `(Ω_{n+1}, 𝖱, Λ)` (`StepIdentitySetting.regionChangeTerm`).  It
takes no hypothesis beyond those of the two results: the exchange of the sum over `Λ` with the
integrals rests on the integrability of each summand, which is proved
(`StepIdentitySetting.integrableOn_smul_regionFluctIntegral`).  The local form of the operation
`𝐓_{n+1}` and the exponent `𝒩` of `eq:step-term` are later steps. -/
theorem integral_labelTest_eq_sum_regionChangeTerm (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : H.BoundaryChangeNumbers B O n T.ε) (hΛ : ∀ Ω : ℓ.newRegions hk, ℓ.Λ n ⊆ (T.W Ω).sites)
    {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : GField G (C.cellNum n) → E} (hΦ : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V', ‖Φ V'‖ ≤ c)
    (hΦu : ℓ.IsStepGaugeInvariant hk T.F Φ)
    (hreg : ∀ (σ : ℓ.StepChoice hk) (Vj : ℓ.haarBonds → G.carrier),
      H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F) • Φ (GField.glue ℓ.haarBonds Vj T.F) ≠ 0 →
        IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
          (Function.update T.V n (GField.glue ℓ.haarBonds Vj T.F)) (H.newDataConstant T.ε))
    {f : GField G (C.cellNum (n + 1)) → ℝ} (hf : Measurable f) (hfb : ∃ c, ∀ V', |f V'| ≤ c) :
    ∫ Vj : ℓ.haarBonds → G.carrier,
        (f (stepAverage C.toScales H.cubeTest.hr n hk (GField.glue ℓ.haarBonds Vj T.F)) *
          H.labelTest ℓ (GField.glue ℓ.haarBonds Vj T.F)) • Φ (GField.glue ℓ.haarBonds Vj T.F)
        ∂(Measure.pi fun _ ↦ haar G) =
      ∑ Ω : ℓ.newRegions hk, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ,
        ∫ Vout : ℓ.stepOutBonds Ω → G.carrier, ∫ w in T.regularSet Ω Vout,
          T.outerFactor Ω f w Vout • T.regionChangeTerm Ω R t' Λ Φ w Vout
          ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) := by
  rw [integral_labelTest_eq_sum_step T hΦ hΦb hΦu hreg hf hfb]
  exact Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦
    T.term_eq_sum_integral_regionChangeTerm hB hN Ω (hΛ Ω) (mem_powerset.1 hR) ht' hΦ hΦb hf hfb

end HistoryTests

end WilsonLoop

end CoreLean
