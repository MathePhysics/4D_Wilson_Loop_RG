module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.StepTestsPass
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiSMul
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
public import CoreLean.WilsonLoop.Lattice.GlueIntegral

/-!
# The change of variables of a step — `thm:step-identity`, `thm:fluctuation-coordinates`(iii)

In the proof of `thm:step-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") the integral over the values of `V_n` on `𝖻(Ω_{n+1})`, at a fixed region `Ω_{n+1}` and a
fixed field `V^{out}_n`, becomes an integral over the averages `W ∈ 𝒲` on `𝖼(Ω_{n+1})` and over the
fluctuations `A` on `𝖻^*(Ω_{n+1})` with `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`.  This file proves the change of
variables for any integrable function of `V_n` which vanishes off the fields near the reference
field (`IsNearReference`), with values in a real normed space, and the two facts by which the proof
applies it: where the tests of the step pass and the data of the label are regular the field is near
the reference field (`lem:old-tests`(ii)), and the constants are `e^{E₀} z^{(n)} 𝒥/𝒥|_{A=0}`
(`eq:step-constant`).

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.IsNearReference`: the averages `M(V_n)` on
  `𝖼(Ω_{n+1})` lie in `𝒲`, and `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.exp_stepConstant_mul_centralFactor_mul_stepJacobianRatio`:
  `e^{E₀} z^{(n)} 𝒥/𝒥|_{A=0} = g_n^{dim 𝔤 #𝖻^*} z_n^{-(L⁴-1)#Γ} 𝒥`.
* `HistoryTests.setIntegral_eq_smul_setIntegral_stepScaledFluct`,
  `HistoryTests.setLIntegral_eq_mul_setLIntegral_stepScaledFluct`: the substitution `B̃ = g_n A`,
  for integrals and for lower integrals.
* `HistoryTests.StepIdentitySetting.isNearReference`: `lem:old-tests`(ii).
* `StepIdentitySetting.IsNearReference.norm_val_logChart_le`: the logarithm of the deviation of a
  field near the reference field is at most `(π/2) C₁₂ ε_n`.
* `StepIdentitySetting.IsNearReference.exists_fluctCoord_eq`: a field near the reference field lies
  in the image of the coordinates (`thm:fluctuation-coordinates`(ii)).
* `StepIdentitySetting.IsNearReference.mem_fluctDomain`: the fluctuation `A` of a field near the
  reference field has `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`.
* `StepIdentitySetting.integral_stepBonds_eq`: **the change of variables of a step**.

## Implementation notes

* **The radius of the coordinates.**  The number `a_8` of the setting is not assumed positive, while
  `thm:fluctuation-coordinates`(ii) needs a positive radius.  The coordinates are used at the
  radius `fluctCoordRadius`, the largest allowed by the first inequality of
  `eq:coordinates-constant`. The integral over `A` is then restricted to the radius
  `(π/2) C₁₂ ε_n` of the theorem (`FluctuationScaleHyp.stepRadius_le_fluctCoordRadius_div_four`).
  Thus the radius of the coordinates does not enter the result.

## References

* Core, `thm:step-identity` and its proof, `eq:step-constant`, `eq:step-field`,
  `thm:fluctuation-coordinates`, `eq:jacobian`, `lem:old-tests`(ii), `lem:logarithm`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

section Coordinates

variable {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}

omit [CompactSpace G.carrier] in
/-- **The substitution `B̃ = g_n A`** (Core, the proof of `thm:step-identity`: "with `B̃ = g_n A`
... the Jacobian `𝒥(W, g_n A) g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})}`"), for `g_n > 0`: the integral over the
functions `B̃` on the star bonds of the coordinates is `g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})}` times the
integral over the fluctuations `A` on `𝖻^*(Ω_{n+1})` (`stepScaledFluct`). -/
theorem setIntegral_eq_smul_setIntegral_stepScaledFluct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ} (hg : 0 < g)
    (s : Set ((ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG))
    (F : ((ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG) → E) :
    ∫ B in s, F B =
      g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
          Module.finrank ℝ (LieSpace H.cubeTest.hG)) •
        ∫ A in H.stepScaledFluct ℓ hLR Ω g ⁻¹' s, F (H.stepScaledFluct ℓ hLR Ω g A) := by
  rw [← ℓ.card_starBonds_stepCoordinateSets hLR Ω]
  exact setIntegral_eq_smul_setIntegral_smul_comp_equiv volume
    (Equiv.subtypeEquivRight fun b ↦ by rw [ℓ.starBonds_stepCoordinateSets hLR Ω]) hg s F

omit [CompactSpace G.carrier] in
/-- **The substitution `B̃ = g_n A` for lower integrals**
(`setIntegral_eq_smul_setIntegral_stepScaledFluct`). -/
theorem setLIntegral_eq_mul_setLIntegral_stepScaledFluct {g : ℝ} (hg : 0 < g)
    (s : Set ((ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG))
    (F : ((ℓ.stepCoordinateSets hLR Ω).starBonds → LieSpace H.cubeTest.hG) → ℝ≥0∞) :
    ∫⁻ B in s, F B =
      ENNReal.ofReal (g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
          Module.finrank ℝ (LieSpace H.cubeTest.hG))) *
        ∫⁻ A in H.stepScaledFluct ℓ hLR Ω g ⁻¹' s, F (H.stepScaledFluct ℓ hLR Ω g A) := by
  rw [← ℓ.card_starBonds_stepCoordinateSets hLR Ω]
  exact setLIntegral_eq_mul_setLIntegral_smul_comp_equiv volume
    (Equiv.subtypeEquivRight fun b ↦ by rw [ℓ.starBonds_stepCoordinateSets hLR Ω]) hg s F

variable {W : Finset (Site C.size)} {V : Data G C.toScales} {ε a g : ℝ}
  {Vo : GField G (C.cellNum n)} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}

/-- **The constants of the change of variables** (Core, the proof of `thm:step-identity`, "The
change of variables": "With the factor `z_n^{-(L⁴-1)#Ω^{(n+1)}_{n+1}}` of the gauge fixing this
gives `e^{E₀} z^{(n)} 𝒥/𝒥|_{A=0}`"), at a point `(W, V^{out}_n)` in the coordinate setting:

`e^{E₀} z^{(n)} 𝒥/𝒥|_{A=0} = g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})} z_n^{-(L⁴-1)#Ω^{(n+1)}_{n+1}} 𝒥`,

by `𝒥|_{A=0} = σ₀^{#𝖻^*(Ω_{n+1})} z^{(n)}` (`IsCoordinateSetting.fluctJacobian_zero`) and
`eq:step-constant` (`exp_stepConstant`). -/
theorem exp_stepConstant_mul_centralFactor_mul_stepJacobianRatio
    (hp : H.IsStepCoordinatePoint ℓ hLR Ω W V ε a w Vo) (hg : 0 < g) (hε : 0 < (H.ε n).toReal)
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    Real.exp (stepConstant H.cubeTest.hG C.toScales n hk g (H.ε n).toReal
          ((C.r (n + 1) hk).unionSites Ω)) *
        centralFactor H.cubeTest.hG H.cubeTest.r C.L (H.stepReference ℓ hLR Ω W V w Vo).toConfig
          (ℓ.stepCoordinateSets hLR Ω).coarse *
        H.stepJacobianRatio ℓ hLR Ω W V g A w Vo =
      g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
          Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
        (gaugeNormalisation G g (H.ε n).toReal ^
          ((C.L ^ 4 - 1) * #((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites Ω))))⁻¹ *
        fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets hLR Ω)
          (H.stepReference ℓ hLR Ω W V w Vo).toConfig (H.stepScaledFluct ℓ hLR Ω g A) := by
  have hr := H.cubeTest.hr
  have hm := C.three_le_cellNum_succ hk
  have hS := hp.isCoordinateSetting
  have hc := ((IsRealCoordinateSetting.of_gField hS).isRealUnitAverage H.cubeTest.hG hr C.odd_L
    (by omega)).centralFactor_pos H.cubeTest.hG
  have := haarDensityZero_pos H.cubeTest.hG
  rw [exp_stepConstant _ _ _ _ hg (gaugeNormalisation_pos G g hε), stepJacobianRatio,
    hS.fluctJacobian_zero hr C.odd_L hm, ℓ.card_starBonds_stepCoordinateSets hLR Ω]
  field_simp

end Coordinates

/-! ### The fields near the reference field -/

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The fields near the reference field** (Core, the proof of `thm:step-identity`, "The change of
variables"; the two conclusions of `lem:old-tests`(ii) which the change of variables uses), at a
region `Ω_{n+1}` and a field `V^{out}_n`: the averages `W = M(V_n)` on `𝖼(Ω_{n+1})` lie in `𝒲`, and
`‖V_n(b) V^{(n)}_W(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`. -/
structure IsNearReference (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier)
    (Vn : GField G (C.cellNum n)) : Prop where
  /-- `M(V_n) ∈ 𝒲` on `𝖼(Ω_{n+1})`. -/
  mem_regularSet : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse
    (stepAverage C.toScales H.cubeTest.hr n hk Vn) ∈ T.regularSet Ω Vout
  /-- `‖V_n(b) V^{(n)}_W(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`, for `W = M(V_n)`. -/
  bondDeviation_le : ∀ b ∈ C.stepBonds hk Ω,
    bondDeviation Vn (H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V
      (GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse
        (stepAverage C.toScales H.cubeTest.hr n hk Vn)) (T.outField Ω Vout)) b ≤
      ENNReal.ofReal O.C₁₂ * H.ε n

/-- **`lem:old-tests`(ii) at a fixed `V^{out}_n`** (Core, the proof of `thm:step-identity`, "The
change of variables": "Where the integrand does not vanish, the hypotheses of Lemma `lem:old-tests`
hold ..., and its part (ii) gives `M(V_n) ∈ 𝒲` on `𝖼(Ω_{n+1})` and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n`"): a field `V_n` which is `V^{out}_n` off `𝖻(Ω_{n+1})`, at
which the tests of the step pass and the data of the label are regular, is near the reference
field.  The data after the step and `V^{(n)}` read `V_n` off `𝖻(Ω_{n+1})` only through `V^{out}_n`
(`isRegularData_stepNewData_iff`, `stepEvaluationFieldAt_congr`). -/
theorem isNearReference (σ : ℓ.StepChoice hk) {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {Vn : GField G (C.cellNum n)}
    (hVn : Vn ∈ GField.extensions (C.stepBonds hk σ.region) (T.outField σ.region Vout))
    (hT : H.StepTestsPass ℓ σ Vn)
    (hreg : IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
      (Function.update T.V n Vn) (H.newDataConstant T.ε)) :
    T.IsNearReference σ.region Vout Vn where
  mem_regularSet := by
    have h := T.holds.isRegularData n hk ℓ σ T.hLR Vn T.V _ (T.support σ) T.ε T.hyp.numbers hT.1
      (T.oldTestsRegular σ hreg)
    rw [support_sites, Label.toDomainSeq_step,
      ← H.stepNewData_restrict_stepAverage ℓ T.hLR σ.region] at h
    exact (H.isRegularData_stepNewData_iff hVn).1 h
  bondDeviation_le b hb := by
    have h := T.holds.bondDeviation_le n hk ℓ σ T.hLR Vn T.V _ (T.support σ) T.ε T.hyp.numbers hT
      (T.oldTestsRegular σ hreg) b hb
    rwa [support_sites, ← H.stepEvaluationFieldAt_restrict_stepAverage,
      H.stepEvaluationFieldAt_congr (T.W σ.region) K.R₂_pos hVn] at h

variable {T}

namespace IsNearReference

variable {Ω : ℓ.newRegions hk} {Vout : ℓ.stepOutBonds Ω → G.carrier}

section Deviation

variable {Vn : GField G (C.cellNum n)} (h : T.IsNearReference Ω Vout Vn)
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  (hw : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse
    (stepAverage C.toScales H.cubeTest.hr n hk Vn) = w)
  {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ C.stepBonds hk Ω) {U : G.carrier}
  (hU : Vn b.1 b.2 = U * H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V w
    (T.outField Ω Vout) b.1 b.2)
include h hw hb hU

/-- **The deviation from the reference field**, at a field `V_n` near the reference field with the
averages `W`: if `V_n(b) = U V^{(n)}_W(b)` at a bond `b` of `𝖻(Ω_{n+1})`, then
`‖U - 1‖ ≤ C₁₂ ε_n`. -/
theorem norm_sub_one_le :
    ‖((U : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
      O.C₁₂ * (H.ε n).toReal := by
  have h₁ := h.bondDeviation_le b hb
  rwa [hw, ← ENNReal.ofReal_toReal T.hyp.numbers.ε_ne_top, ← ENNReal.ofReal_mul O.C₁₂_nonneg,
    bondDeviation_le_ofReal_iff (mul_nonneg O.C₁₂_nonneg ENNReal.toReal_nonneg), hU,
    mul_inv_cancel_right] at h₁

/-- In the setting, the deviation from the reference field is at most the radius `r_G` of
`lem:logarithm`(ii) (Core, `thm:step-identity`: `C₁₂ ε_n ≤ r_G`). -/
theorem norm_sub_one_le_logRadius :
    ‖((U : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ H.cubeTest.r := by
  refine (h.norm_sub_one_le hw hb hU).trans ?_
  have h₁ := T.hyp.C₁₂_mul_ε_le_radius
  rwa [← ENNReal.ofReal_toReal T.hyp.numbers.ε_ne_top, ← ENNReal.ofReal_mul O.C₁₂_nonneg,
    ENNReal.ofReal_le_ofReal_iff H.cubeTest.hr.pos.le] at h₁

/-- **The logarithm of the deviation from the reference field** (Core, the proof of
`thm:step-identity`: "the logarithm of `V_n(b) V^{(n)}(b)⁻¹` lies in `i𝔤` and has a norm of at most
`(π/2) C₁₂ ε_n`"; `lem:logarithm`(ii), (iii)). -/
theorem norm_val_logChart_le : ‖val (logChart H.cubeTest.hG U)‖ ≤ H.stepRadius O n :=
  (LieSpace.norm_val_logChart_le _ H.cubeTest.hr (h.norm_sub_one_le_logRadius hw hb hU)).trans <|
    mul_le_mul_of_nonneg_left (h.norm_sub_one_le hw hb hU) (div_nonneg Real.pi_pos.le zero_le_two)

end Deviation

variable {a : ℝ}

/-- **A field near the reference field lies in the image of the coordinates** (Core, the proof of
`thm:step-identity`, "The change of variables": "hence the integrand vanishes outside the image of
the map `Ψ` of Theorem `thm:fluctuation-coordinates`, by its part (ii)"), at a radius `a > 0` with
`(2 + 4 L³ C_ul) a ≤ a_7` and `(π/2) C₁₂ ε_n ≤ a/4`: the values `V_j` on `𝖻(Ω_{n+1})`, read on the
unit lattice of `T^{(n+1)}`, are `Ψ(W, B̃)` with `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a`
(`CoreLean.WilsonLoop.exists_fluctCoord_eq`). -/
theorem exists_fluctCoord_eq {Vj : (ℓ.stepCoordinateSets T.hLR Ω).fine → G.carrier}
    (h : T.IsNearReference Ω Vout ((GField.glue (ℓ.stepCoordinateSets T.hLR Ω).fine Vj
      ((T.outField Ω Vout).cast (C.L_mul_cellNum_succ (by omega)).symm)).cast
        (C.L_mul_cellNum_succ (by omega))))
    (ha : 0 < a) (ha₇ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤
      unitFixedRadius H.cubeTest.r C.L) (hRa : H.stepRadius O n ≤ a / 4) :
    ∃ w ∈ T.regularSet Ω Vout, ∃ B : (ℓ.stepCoordinateSets T.hLR Ω).starBonds →
        LieSpace H.cubeTest.hG, ‖lieForm H.cubeTest.hG _ B‖ ≤ a ∧
      fluctCoord H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
        (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)) B = Vj := by
  set X := GField.glue (ℓ.stepCoordinateSets T.hLR Ω).fine Vj
    ((T.outField Ω Vout).cast (C.L_mul_cellNum_succ (by omega)).symm)
  have hM : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse
      (stepAverage C.toScales H.cubeTest.hr n hk (X.cast (C.L_mul_cellNum_succ (by omega)))) =
        coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets T.hLR Ω) X := by
    rw [stepAverage, GField.cast_cast, GField.cast_rfl]
    rfl
  have hw := h.mem_regularSet
  rw [hM] at hw
  refine ⟨_, hw, WilsonLoop.exists_fluctCoord_eq C.odd_L (C.three_le_cellNum_succ hk)
    (T.isStepReferenceFamily Ω Vout) ha ha₇ hw fun b ↦ ?_⟩
  obtain ⟨b, hb⟩ := b
  obtain ⟨b₀, rfl⟩ := (C.unitBond n hk).surjective b
  have hbS := (ℓ.unitBond_mem_fine_stepCoordinateSets_iff T.hLR Ω).1 hb
  rw [C.unitBond_apply] at hb
  set R := H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V
    (coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets T.hLR Ω) X) (T.outField Ω Vout)
  have hU : (X.cast (C.L_mul_cellNum_succ (by omega))) b₀.1 b₀.2 =
      (Vj ⟨_, hb⟩ * (R b₀.1 (b₀.2.cast (C.L_mul_cellNum_succ (by omega)).symm))⁻¹) *
        H.stepEvaluationFieldAt ℓ T.hLR Ω (T.W Ω).sites T.V
          (coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets T.hLR Ω) X) (T.outField Ω Vout)
            b₀.1 b₀.2 := by
    unfold R X
    rw [GField.cast_glue_of_mem _ hb, H.stepReference_apply_of_mem_fine hb,
      GField.cast_apply_cast, inv_mul_cancel_right]
  exact ⟨_, (h.norm_val_logChart_le hM hbS hU).trans hRa, by
    rw [expChart_logChart _ H.cubeTest.hr (h.norm_sub_one_le_logRadius hM hbS hU)]
    exact (inv_mul_cancel_right _ _).symm⟩

/-- **The fluctuation of a field near the reference field** (Core, the proof of
`thm:step-identity`: "On this domain the integrand vanishes unless
`g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`"): if the field `eq:step-field` of `W ∈ 𝒲` and of a fluctuation `A` in
the domain of the coordinates is near the reference field, then `g_n ‖A(b)‖ ≤ (π/2) C₁₂ ε_n` on
`𝖻^*(Ω_{n+1})`.  The average of the field on `𝖼(Ω_{n+1})` is `W` (`stepAverage_stepField`), and on
`𝖻^*(Ω_{n+1})` the field is `e^{i g_n A(b)} V^{(n)}_W(b)`
(`stepField_apply_of_mem_regionUnitBonds`). -/
theorem mem_fluctDomain
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (h : T.IsNearReference Ω Vout
      (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)))
    (hp : H.IsStepCoordinatePoint ℓ T.hLR Ω (T.W Ω).sites T.V T.ε a w (T.outField Ω Vout))
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ T.hLR Ω T.g A)‖ ≤ a) :
    A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) := by
  rintro ⟨b, hb⟩
  obtain ⟨b₀, rfl⟩ := (C.unitBond n hk).surjective b
  have hw : GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse
      (stepAverage C.toScales H.cubeTest.hr n hk
        (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout))) = w := by
    rw [H.stepAverage_stepField hp hA, stepNewField, GField.restrict_glue]
  have h₁ := h.norm_val_logChart_le hw (ℓ.mem_stepBonds_of_unitBond_mem_regionUnitBonds hb)
    (H.stepField_apply_of_mem_regionUnitBonds hb)
  have ha : a < Real.pi := (le_unitFixedRadius_div_two_of_mul_le H.cubeTest.hr.pos C.L_pos
    hp.a₈_le).trans_lt ((half_le_self (unitFixedRadius_pos H.cubeTest.hr.pos C.L_pos).le).trans_lt
      (unitFixedRadius_lt_pi H.cubeTest.hr.pos C.L_pos))
  have hstar := (ℓ.starBonds_stepCoordinateSets T.hLR Ω).symm ▸ hb
  have h₂ : ‖val (T.g • A ⟨_, hb⟩)‖ ≤ a :=
    (norm_val_le_norm_lieForm (H.stepScaledFluct ℓ T.hLR Ω T.g A) ⟨_, hstar⟩).trans hA
  rw [logChart_expChart (h₂.trans_lt ha), map_smul, norm_smul,
    Real.norm_of_nonneg T.hyp.g_pos.le] at h₁
  exact h₁

end IsNearReference

/-! ### The change of variables -/

variable (T) (Ω : ℓ.newRegions hk) (Vout : ℓ.stepOutBonds Ω → G.carrier) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The change of variables of a step** (Core, the proof of `thm:step-identity`, "The change of
variables"; `thm:fluctuation-coordinates`(ii), (iii)), at a fixed region `Ω_{n+1}` and a fixed field
`V^{out}_n`: for an integrable function `Ψ` of the fields `V_n`, with values in a real normed space,
which vanishes off the fields near the reference field,

`∫ Ψ(V_n) dV_n|_{𝖻(Ω_{n+1})} =
  ∫_𝒲 ∫_{g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n} g_n^{dim 𝔤 #𝖻^*(Ω_{n+1})} 𝒥(W, g_n A) Ψ(V_n) dA dW`,

on the left `V_n` being `V^{out}_n` off `𝖻(Ω_{n+1})`, on the right the field `eq:step-field`
(`stepField`).  It is `integral_smul_eq_integral_fluctCoord` on the unit lattice of `T^{(n+1)}`,
with `B̃ = g_n A`. -/
theorem integral_stepBonds_eq {Ψ : GField G (C.cellNum n) → E}
    (hΨ : Integrable (fun v ↦ Ψ (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout)))
      (Measure.pi fun _ ↦ haar G))
    (h0 : ∀ Vn ∈ GField.extensions (C.stepBonds hk Ω) (T.outField Ω Vout),
      Ψ Vn ≠ 0 → T.IsNearReference Ω Vout Vn) :
    ∫ v, Ψ (GField.glue (C.stepBonds hk Ω) v (T.outField Ω Vout)) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ w in T.regularSet Ω Vout, (∫ A in fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        (T.g ^ (#(C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω)) *
            Module.finrank ℝ (LieSpace H.cubeTest.hG)) *
          fluctJacobian H.cubeTest.hG H.cubeTest.r C.L (ℓ.stepCoordinateSets T.hLR Ω)
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
              (H.stepScaledFluct ℓ T.hLR Ω T.g A)) •
          Ψ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)))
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
  -- the coordinates on the unit lattice of `T^{(n+1)}`
  have key := integral_smul_eq_integral_fluctCoord C.odd_L (C.three_le_cellNum_succ hk) hfam ha₇
    ((GField.integrable_glue_cast_iff hS.symm hB (haar G) Ψ (T.outField Ω Vout)).1 hΨ)
    (fun Vj hVj ↦ by
      by_contra hne
      obtain ⟨w, hw, B, hBa, he⟩ :=
        (h0 _ (GField.cast_glue_mem_extensions hS.symm hB Vj _) hne).exists_fluctCoord_eq
          ha ha₇ hRa
      exact hVj w hw B hBa he)
    (f := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
  simp only [one_smul] at key
  rw [GField.integral_glue_cast hS.symm hB (haar G) Ψ, key]
  -- the integral over the fluctuations
  refine setIntegral_congr_fun hfam.measurableSet fun w hw ↦ ?_
  have hp : H.IsStepCoordinatePoint ℓ T.hLR Ω (T.W Ω).sites T.V T.ε a w (T.outField Ω Vout) :=
    ⟨hfam, hw, ha₇⟩
  have hcl : IsClosed {B : (ℓ.stepCoordinateSets T.hLR Ω).starBonds → LieSpace H.cubeTest.hG |
      ‖lieForm H.cubeTest.hG _ B‖ ≤ a} :=
    isClosed_le (LinearMap.continuous_of_finiteDimensional (lieForm H.cubeTest.hG _)).norm
      continuous_const
  refine (H.setIntegral_eq_smul_setIntegral_stepScaledFluct T.hyp.g_pos _ _).trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (s := fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hcl.preimage (H.continuous_stepScaledFluct ℓ T.hLR Ω T.g)).measurableSet
    (fun A hA ↦ (T.norm_lieForm_stepScaledFluct_le Ω hA).trans (by linarith)) fun A hA ↦ ?_,
    ← integral_smul]
  · simp only [smul_smul]
    rfl
  · by_contra hne
    exact hA.2 ((h0 _ (stepField_mem_extensions T.g A) (right_ne_zero_of_smul hne)).mem_fluctDomain
      hp hA.1)

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
