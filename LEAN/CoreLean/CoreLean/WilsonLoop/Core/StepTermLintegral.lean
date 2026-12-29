module

public import CoreLean.WilsonLoop.Core.StepTermIntegrable
public import CoreLean.WilsonLoop.Core.StepTermMeasurable

/-!
# The integrand of a new term is integrable, without invariance and regularity

The new terms of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`) are
finite measures (`def:density`(iv)).  `Core/StepTermIntegrable.lean` bounds the sum of their masses
by `thm:step-identity` at `‖Φ‖`, which asks that `Φ` be invariant under the gauge transformations of
the step and that the data be regular where the integrand does not vanish.  Neither is needed for
the finiteness: a new term at a fibre reads `Φ` at the field `eq:step-field`, whose coordinates
`(V^{out}_n, W, A)` are coordinates of the full field `V_n` on the image of the chart of
`thm:fluctuation-coordinates`, and the invariance is only used to insert the gauge fixing, which is
here a bounded factor.

* The change of variables, read backwards, bounds the integral over `W ∈ 𝒲` and `A` of the Jacobian
  times a function `h ≥ 0` at the field `eq:step-field` by the integral of `h` over the values on
  `𝖻(Ω_{n+1})` (`lintegral_stepField_le`); it is an inequality because the image of the chart is
  not all fields.
* The new term at `‖Φ‖` is at most the integrand of the step before the decomposition by the
  tests of the fluctuation, which is the Jacobian times the reduced weight of the region times `‖Φ‖`
  (`stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor`).
* The reduced weight is `χ_n(Ω_n)` times the weight of the region
  (`OldTestsConstants.Holds.labelTest_mul_stepRegionWeight`), which is bounded by a number that
  depends on the label and the numbers of the step only (`exists_forall_abs_stepRegionWeight_le`).

So the lower integral of the norm of the new integrand is at most a number times that of the
integrand of the old term, in every component form.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.lintegral_stepField_le`: the change of
  variables of a step as a bound, for a nonnegative Borel function.
* `lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight`, in the namespace
  `HistoryTests.StepIdentitySetting`: the bound at a fibre.
* `CoreTerm.integrable_stepTermIntegrand`: the integrand of a new term is integrable
  if that of the old term is, in every component form.

## References

* Core `def:density`(iv), `thm:fluctuation-coordinates`(iii), `thm:step-identity`,
  `lem:old-tests`(i), `lem:step-term`, `thm:inductive`(i).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The weight of a region is bounded -/

namespace HistoryTests

/-- **The weight of a region is a bounded function of the field** (Core, `def:step-weights`(i),
`lem:gauge-fixing`): its tests lie in `[0, 1]`, the weight of the gauge fixing is at most
`z_n^{-(L⁴-1)#Γ}` (`TransportRule.gaugeFixingWeight_le`) and `ζ(Ω^c)` is bounded (`stepZeta_le`). -/
theorem exists_forall_abs_stepRegionWeight_le (H : HistoryTests C G) {n : ℕ} (ℓ : Label C n)
    {hk : n < C.k} (Ω : Finset (C.r (n + 1) hk).Idx) (g : ℝ) :
    ∃ c, ∀ Vn, |H.stepRegionWeight ℓ Ω g Vn| ≤ c := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ V W, H.stepZeta ℓ hk g Ω V W ≤ c := ⟨_, fun V W ↦ H.stepZeta_le ..⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ Vn, H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn ≤ m :=
    ⟨_, fun Vn ↦ H.𝔱.gaugeFixingWeight_le ..⟩
  refine ⟨m * c, fun Vn ↦ ?_⟩
  have ht := unitInterval.mul_mem
    (H.regionTest_mem_Icc (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
      (stepAverage C.toScales H.cubeTest.hr n hk Vn))
    (H.deviationTestProduct_mem_Icc n hk ((C.r (n + 1) hk).unionSites Ω) Vn)
  have hg := H.𝔱.gaugeFixingWeight_nonneg (hn := hk) g (H.ε n).toReal
    ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω)) Vn
  rw [abs_of_nonneg (H.stepRegionWeight_nonneg ..), stepRegionWeight]
  exact mul_le_mul ((mul_le_of_le_one_left hg ht.2).trans (hm Vn)) (hc ..)
    (H.stepZeta_nonneg ..) (hg.trans (hm Vn))

namespace StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The change of variables as a bound -/

/-- **The change of variables of a step as a bound** (Core, the proof of `thm:step-identity`, "The
change of variables"; `thm:fluctuation-coordinates`(ii), (iii)), at a fixed region `Ω_{n+1}` and a
fixed field `V^{out}_n`: for every Borel function `h ≥ 0` of the fields `V_n`,

`∫⁻_𝒲 ∫⁻_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})} 𝒥(W, g_n A) h(V_n) dA dW ≤
  ∫⁻ h(V_n) dV_n|_{𝖻(Ω_{n+1})}`,

on the left `V_n` being the field `eq:step-field` (`stepField`), on the right `V^{out}_n` off
`𝖻(Ω_{n+1})`.  The left side is at most the integral of `h` over the image of the chart
(`IsAdaptedChart.lintegral_eq`).  For a function which vanishes off the fields near the reference
field this is an equality (`integral_stepBonds_eq`). -/
theorem lintegral_stepField_le (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    {h : GField G (C.cellNum n) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w in T.regularSet Ω Vout, ∫⁻ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        ENNReal.ofReal (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) *
          h (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))
        ∂volume ∂(Measure.pi fun _ ↦ haar G) ≤
      ∫⁻ v, h (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout))
        ∂(Measure.pi fun _ ↦ haar G) := by
  let a := fluctCoordRadius H.cubeTest.r C.L
  have ha : 0 < a := fluctCoordRadius_pos H.cubeTest.hr.pos C.L_pos
  have ha₇ := mul_fluctCoordRadius_le H.cubeTest.hr.pos C.L_pos
  have hRa : H.stepRadius O n ≤ a / 4 := T.hyp.stepRadius_le_fluctCoordRadius_div_four
  have hS := C.L_mul_cellNum_succ (j := n) (by omega)
  have hB : ∀ b : Fin 4 × Site (C.cellNum n),
      (b.1, b.2.cast hS.symm) ∈ (ℓ.stepCoordinateSets T.hLR Ω).fine ↔ b ∈ C.stepBonds hk Ω :=
    fun b ↦ ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω
  have hfam := T.isStepReferenceFamily Ω Vout
  have hm := C.three_le_cellNum_succ hk
  have : NeZero (C.cellNum (n + 1)) := ⟨by omega⟩
  have hΨ := isAdaptedChart_fluctCoord (hG := H.cubeTest.hG) C.odd_L hm hfam ha₇
  rw [GField.lintegral_glue_cast hS.symm hB (haar G) h]
  set k : ((ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier) → ℝ≥0∞ := fun v ↦
    h ((GField.glue (ℓ.stepCoordinateSets T.hLR Ω).fine v
      ((T.outField Ω Vout).cast hS.symm)).cast hS)
  have hk' : Measurable k :=
    hh.comp ((GField.continuous_cast hS).measurable.comp (GField.measurable_glue_left _))
  refine le_trans ?_ (lintegral_mono (Set.indicator_le_self (Function.uncurry (fun W B ↦
    fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
      (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V W (T.outField Ω Vout)) B) ''
        T.regularSet Ω Vout ×ˢ {B | ‖lieForm H.cubeTest.hG _ B‖ ≤ a}) k))
  rw [hΨ.lintegral_eq (hk'.indicator hΨ.measurableSet_image)
    fun V hV ↦ Set.indicator_of_notMem hV _]
  refine setLIntegral_mono' hΨ.measurableSet_base fun w hw ↦ ?_
  have hs := H.setLIntegral_eq_mul_setLIntegral_stepScaledFluct (ℓ := ℓ) (hLR := T.hLR) (Ω := Ω)
    T.hyp.g_pos {B | ‖lieForm H.cubeTest.hG _ B‖ ≤ a}
  rw [hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) ⊆
      H.stepScaledFluct ℓ T.hLR Ω T.g ⁻¹' {B | ‖lieForm H.cubeTest.hG _ B‖ ≤ a} := fun A hA ↦
    (T.norm_lieForm_stepScaledFluct_le Ω hA).trans (by linarith)
  refine (setLIntegral_mono' (measurableSet_fluctDomain _ _) fun A hA ↦ ?_).trans
    (lintegral_mono_set hsub)
  have hA' : H.stepScaledFluct ℓ T.hLR Ω T.g A ∈ {B | ‖lieForm H.cubeTest.hG _ B‖ ≤ a} := hsub hA
  have hmem := Set.mem_image_of_mem (Function.uncurry fun W B ↦
    fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
      (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V W (T.outField Ω Vout)) B)
        (Set.mk_mem_prod hw hA')
  rw [Function.uncurry_apply_pair] at hmem
  rw [Set.indicator_of_mem hmem,
    chartJacobian_eq_fluctJacobian C.odd_L hm hfam ha₇ hw hA', ENNReal.ofReal_mul (by
      have := T.hyp.g_pos; positivity), mul_assoc, mul_comm (k _)]
  rfl

/-! ### The bound at a fibre -/

section Fibre

variable {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds Ω → G.carrier}

/-- **A summand of the identity of the step at a nonnegative function is at most the Jacobian times
the reduced weight** (Core, the proof of `thm:step-identity`, "The fluctuation"; proof of
`lem:step-term`), at a field `W ∈ 𝒲` and a fluctuation `A` of the domain, for a set `𝖱` of cubes of
`Ω^{∼-1}_{n+1}`, a union `Λ` and `Φ ≥ 0`: the factors `𝟏_Λ ≤ 1` and
`Σ_𝖱 χ^{(n)}(Ω^{∼-1} \ 𝖱) χ^{(n)c}(𝖱) χ'_n(S_{n+1}) = χ'_n(Ω_{n+1})`
(`regionTest_smul_sum_fluctIntegrand`), the summands being nonnegative, and
`stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor`. -/
theorem stepOuterWeight_mul_regionIndicator_mul_fluctIntegrand_le (hR : R ⊆ ℓ.regionInnerCubes Ω)
    (hw : w ∈ T.regularSet Ω Vout) {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → ℝ}
    (hΦ : ∀ V, 0 ≤ Φ V) :
    H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
        (C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) *
          T.fluctIntegrand Ω R Φ A w (T.outField Ω Vout)) ≤
      (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) *
        (H.stepReducedWeight ℓ Ω T.g
            (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) *
          Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) := by
  have h₀ : ∀ R', 0 ≤ T.fluctIntegrand Ω R' Φ A w (T.outField Ω Vout) := fun R' ↦
    smul_nonneg (stepFluctWeight_mem_Icc ..).1 (fluctFactor_nonneg hw hA hΦ)
  have hsum := T.regionTest_smul_sum_fluctIntegrand Φ Ω hw hA
  have hkey := T.stepOuterWeight_smul_deviationTestProduct_smul_fluctFactor Φ Ω hw hA
  simp only [smul_eq_mul] at hsum hkey
  rw [← hkey]
  calc _ ≤ H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
        ∑ R' ∈ (ℓ.regionInnerCubes Ω).powerset, T.fluctIntegrand Ω R' Φ A w (T.outField Ω Vout) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (h₀ R)
          ((le_abs_self _).trans CubeSystem.norm_regionIndicator_le_one)).trans
            (single_le_sum (fun R' _ ↦ h₀ R') (mem_powerset.2 hR))) (stepOuterWeight_nonneg ..)
    _ = _ := by
        simp only [stepOuterWeight]
        linear_combination (Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g
          (H.ε n).toReal ((C.r (n + 1) hk).unionSites Ω)) *
            centralFactor H.cubeTest.hG H.cubeTest.r C.L
              (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (ℓ.stepCoordinateSets T.hLR Ω).coarse) * hsum

/-- **The lower integral over `A'^{out}` of the norm of the integrand of a new term, at a field
`W ∈ 𝒲` and a field `V^{out}_n`** (implicit in the Core, the proof of `lem:step-term`), under the
hypotheses of `prop:boundary-change` on the numbers with `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`,
`ϑ_n ≤ (π/2) C₁₂ ε_n` and a threshold `t' ≤ ϑ_n`, for a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}` and a
bounded Borel `Φ`: at most the integral over the fluctuations `A` of the Jacobian times the norm of
the reduced weight times `Φ` at the field `eq:step-field`.  The norm is at most the integrand at
`‖Φ‖`, whose integral over `A'^{out}` is that over `A` of the term of the region
(`outerFactor_smul_regionChangeTerm_eq_integral`,
`smul_regionFluctIntegral_eq_smul_regionChangeTerm`). -/
theorem lintegral_enorm_stepTermIntegrand_apply_le {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) (hR : R ⊆ ℓ.regionInnerCubes Ω) (ht' : t' ≤ H.ϑ n)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → E}
    (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) (hw : w ∈ T.regularSet Ω Vout) :
    ∫⁻ Aout, ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ₑ ≤
      ∫⁻ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        ENNReal.ofReal (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) *
          ‖H.stepReducedWeight ℓ Ω T.g
              (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) •
            Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))‖ₑ := by
  have hΨm : StronglyMeasurable fun V ↦ ‖Φ V‖ := hΦm.norm
  have hΨb := exists_forall_norm_norm_le hΦb
  have h₀ : ∀ Aout, 0 ≤ T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout :=
    stepTermIntegrand_nonneg (fun _ ↦ norm_nonneg _) _ _
  have hint : ∫ Aout, T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout =
      ∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
          (C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) *
            T.fluctIntegrand Ω R (fun V ↦ ‖Φ V‖) A w (T.outField Ω Vout)) := by
    have h₁ := T.outerFactor_smul_regionChangeTerm_eq_integral hB hN hΛn hR t' Λ hw hϑ hΨm hΨb
      fun _ ↦ 1
    have h₂ := T.smul_regionFluctIntegral_eq_smul_regionChangeTerm hB hN Ω hΛn hR ht' Λ
      (fun V ↦ ‖Φ V‖) Vout hw
    simp only [one_smul, outerFactor, stepOuterFactor, one_mul] at h₁
    rw [← h₁, ← h₂, regionFluctIntegral, ← integral_smul]
    rfl
  calc _ ≤ ∫⁻ Aout, ENNReal.ofReal (T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout) :=
        lintegral_mono fun Aout ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_stepTermIntegrand_le Φ w Vout Aout)
    _ = ENNReal.ofReal (∫ Aout, T.stepTermIntegrand Ω R t' Λ (fun V ↦ ‖Φ V‖) w Vout Aout) :=
        (ofReal_integral_eq_lintegral_ofReal
          (T.integrable_stepTermIntegrand hB hN hΛn hR t' Λ hw hϑ hΨm hΨb) (ae_of_all _ h₀)).symm
    _ ≤ _ := by
        rw [← Real.eNorm_of_nonneg (integral_nonneg h₀), hint]
        refine (eNorm_integral_le_lintegral_eNorm _).trans
          (setLIntegral_mono' (measurableSet_fluctDomain _ _) fun A hA ↦ ?_)
        have hle := T.stepOuterWeight_mul_regionIndicator_mul_fluctIntegrand_le (t' := t') (Λ := Λ)
          hR hw hA (Φ := fun V ↦ ‖Φ V‖) fun _ ↦ norm_nonneg _
        have hnn : 0 ≤ H.stepOuterWeight ℓ T.hLR Ω (T.W Ω).sites T.V T.g w (T.outField Ω Vout) *
            (C.regionIndicator hk Ω R t' Λ (fluctMagnitude T.g (ℓ.regionFluct Ω A)) *
              T.fluctIntegrand Ω R (fun V ↦ ‖Φ V‖) A w (T.outField Ω Vout)) :=
          mul_nonneg (stepOuterWeight_nonneg ..) (mul_nonneg CubeSystem.regionIndicator_nonneg
            (smul_nonneg (stepFluctWeight_mem_Icc ..).1
              (fluctFactor_nonneg hw hA fun _ ↦ norm_nonneg _)))
        rw [Real.eNorm_of_nonneg hnn, ← ofReal_norm, norm_smul,
          Real.norm_of_nonneg (H.stepReducedWeight_nonneg ..), ← ENNReal.ofReal_mul' (by
            exact mul_nonneg (H.stepReducedWeight_nonneg ..) (norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hle

end Fibre

/-- **The lower integral of the norm of the integrand of a new term is at most that of the reduced
weight of its region times `Φ`** (implicit in the Core, the proof of `lem:step-term`), at a fibre,
under the hypotheses of `prop:boundary-change` on the numbers with `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`,
`ϑ_n ≤ (π/2) C₁₂ ε_n` and a threshold `t' ≤ ϑ_n`, for a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}` and a
bounded Borel `Φ`:

`∫⁻∫⁻∫⁻ ‖stepTermIntegrand Φ‖ dA'^{out} dW dV^{out}_n ≤
  ∫⁻ ‖(reduced weight of Ω_{n+1})(V_n) Φ(V_n)‖ dV_n`.

Neither the invariance of `Φ` nor the regularity of the data is asked
(`lintegral_enorm_stepTermIntegrand_apply_le`, `lintegral_stepField_le` and Tonelli's theorem). -/
theorem lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : H.BoundaryChangeNumbers B O n T.ε) {Ω : ℓ.newRegions hk}
    (hΛn : T.ContainsBoundaryHull Ω) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ H.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    {Φ : GField G (C.cellNum n) → E} (hΦm : StronglyMeasurable Φ) (hΦb : ∃ c, ∀ V, ‖Φ V‖ ≤ c) :
    ∫⁻ Vout, ∫⁻ w, ∫⁻ Aout, ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ₑ
        ∂volume ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G) ≤
      ∫⁻ Vj : ℓ.haarBonds → G.carrier,
        ‖H.stepReducedWeight ℓ Ω T.g (GField.glue ℓ.haarBonds Vj T.F) •
          Φ (GField.glue ℓ.haarBonds Vj T.F)‖ₑ ∂(Measure.pi fun _ ↦ haar G) := by
  have hm : Measurable fun V ↦ ‖H.stepReducedWeight ℓ Ω T.g V • Φ V‖ₑ :=
    ((H.measurable_stepReducedWeight ℓ T.minimiserSetting Ω T.g).stronglyMeasurable.smul
      hΦm).eNorm
  rw [GField.lintegral_glue_eq_lintegral_sdiff (fun _ ↦ haar G) (ℓ.stepBonds_subset_haarBonds Ω)
    T.F hm]
  refine lintegral_mono fun Vout ↦ le_trans ?_ (T.lintegral_stepField_le Ω Vout hm)
  rw [← lintegral_indicator (T.isStepReferenceFamily Ω Vout).measurableSet]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ T.regularSet Ω Vout
  · rw [Set.indicator_of_mem hw]
    exact T.lintegral_enorm_stepTermIntegrand_apply_le hB hN hΛn hR ht' hϑ hΦm hΦb hw
  · simp only [stepTermIntegrand_of_notMem_regularSet hw, eNorm_zero, lintegral_zero, zero_le]

end StepIdentitySetting

end HistoryTests

/-! ### The new terms of a term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}

/-- `χ_n(Ω_n)` times the reduced integrand is at most the integrand, in norm, at every field: they
are equal where `χ_n(Ω_n) ≠ 0`, and the first is `0` elsewhere. -/
theorem enorm_testFunction_smul_reducedIntegrand_le (x : t.Field) :
    ‖t.testFunction c x • t.reducedIntegrand c x‖ₑ ≤ ‖t.integrand x‖ₑ := by
  by_cases hχ : t.testFunction c x = 0
  · rw [hχ, zero_smul, eNorm_zero]
    exact zero_le
  · rw [reducedIntegrand_apply, Complex.real_smul,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hχ)]

/-- **The integrand of each new term is integrable, in every component form** (Core,
`def:density`(iv), `lem:step-term`, `thm:inductive`(i): the new terms are finite measures), if that
of the old term is, for a bounded `Φ` and under the hypotheses of `prop:boundary-change` on the
numbers with `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n` and a threshold `t' ≤ ϑ_n`.

Neither the invariance of `Φ` on the fibres, nor the regularity of the data, nor the locality of the
state is asked, unlike in the identity of the step for the term
(`HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm`).  At every fibre the lower
integral of the norm is at most that of the reduced weight times `Φ`
(`StepIdentitySetting.lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight`), the
reduced weight is `χ_n(Ω_n)` times a function bounded by a number which does not depend on the fibre
(`OldTestsConstants.Holds.labelTest_mul_stepRegionWeight`, `exists_forall_abs_stepRegionWeight_le`),
and Tonelli's theorem gives the bound by the lower integral of the norm of the old integrand. -/
theorem integrable_stepTermIntegrand (hint : Integrable t.integrand t.measure)
    (hΦb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) {Ω : t.label.newRegions hk}
    (hΛ : T.ContainsBoundaryHull Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ t.label.regionInnerCubes Ω) (Λ : Finset (C.r (n + 1) hk).Idx) :
    Integrable (t.stepTermIntegrand c f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ) := by
  refine ⟨(t.measurable_stepTermIntegrand c f T hT Ω R t' Λ hB hN hΛ).aestronglyMeasurable, ?_⟩
  obtain ⟨b, hb⟩ := c.historyTests.exists_forall_abs_stepRegionWeight_le t.label Ω.1 T.g
  have hpt : ∀ φ Vj,
      ‖c.historyTests.stepReducedWeight t.label Ω T.g (GField.glue t.haarBonds Vj (f.rest φ)) •
          f.fibreReducedIntegrand c φ (GField.glue t.haarBonds Vj (f.rest φ))‖ₑ ≤
        ENNReal.ofReal b * ((f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) : ℝ≥0∞) *
          ‖t.integrand (f.fibrePoint φ Vj)‖ₑ) := fun φ Vj ↦ by
    rw [← T.holds.labelTest_mul_stepRegionWeight T.hyp.numbers Ω T.g, mul_comm, mul_smul,
      eNorm_smul]
    refine mul_le_mul' ?_ ?_
    · rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hb _)
    · rw [fibreReducedIntegrand_glue, smul_comm, NNReal.smul_def, eNorm_smul,
        Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
      refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_)
        (enorm_testFunction_smul_reducedIntegrand_le (c := c) _))
      rw [CoreTerm.testFunction, toBlock_fibrePoint]
  refine lt_of_le_of_lt (lintegral_enorm_stepTermIntegrand_le_lintegral_fibre.trans
    (lintegral_mono fun φ ↦ ((T.componentFibre hT f φ)
      |>.lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight hB hN hΛ hR ht' Λ hϑ
        (f.measurable_fibreReducedIntegrand_right c φ).stronglyMeasurable
          (f.exists_norm_fibreReducedIntegrand_le hΦb φ)).trans (lintegral_mono (hpt φ)))) ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← f.lintegral_eq_lintegral_fibrePoint t.measurable_integrand.eNorm.aemeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.2

end CoreTerm

end WilsonLoop

end CoreLean
