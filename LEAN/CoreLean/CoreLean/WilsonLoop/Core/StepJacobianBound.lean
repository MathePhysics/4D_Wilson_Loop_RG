module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.StepIdentity

/-!
# The factor `𝒥 / 𝒥|_{A=0}` of the step identity is positive and bounded uniformly

The right side of `eq:step-identity` (Core, `thm:step-identity`) carries, at each region
`Ω_{n+1}`, each field `V^{out}_n` and each field `W ∈ 𝒲`, the ratio `𝒥(W, g_n A) / 𝒥(W, 0)` of
the Jacobians of the coordinates of the fluctuation (`stepJacobianRatio`) and the factor
`z^{(n)}(V^{ref}_W)` of the central bonds (`centralFactor`, inside `stepOuterWeight`).  Both are
bounded uniformly on the regular set and the domain of the integral over `A`: the Jacobian
`𝒥(W, g_n A)` above and `𝒥(W, 0)` below by `lem:jacobian-factor`(ii), (iv) at `Ψ(W, g_n A)` and
`Ψ(W, 0)` with a bound of the density of Haar measure on the ball of the fluctuations
(`exists_abs_fluctJacobian_div_le`), and the central factor by `lem:jacobian-factor`(iv) at the
reference field.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.StepIdentitySetting.exists_forall_abs_stepJacobianRatio_le`:
  one constant bounds `|𝒥(W, g_n A) / 𝒥(W, 0)|` at all fibres `(W, V^{out}_n)` of a region and all
  fluctuations `A` of the domain.  It is the bound the domination of the integrals of the step by
  an integrable function of the fibre needs.
* `StepIdentitySetting.exists_forall_setting_abs_stepJacobianRatio_le`: the same constant serves
  every setting with the same numbers, such as the settings of the fibres of a term.
* `StepIdentitySetting.exists_forall_centralFactor_mul_abs_stepJacobianRatio_le`: the same for
  `z^{(n)}(V^{ref}_W) |𝒥(W, g_n A) / 𝒥(W, 0)|`.
* `StepIdentitySetting.stepJacobianRatio_pos`: `𝒥(W, g_n A) / 𝒥(W, 0) > 0` there, so that its
  logarithm (`eq:fluctuation-weight`) is defined.

## References

* Core, `thm:step-identity`, `lem:jacobian-factor`(ii),(iv), `eq:jacobian`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}

variable (H ℓ) in
/-- **The bound `z̄ = (L^{3d} e^{d/3})^{#𝖼'}` of the factor `z^{(n)}` of the central bonds**
(Core, `lem:jacobian-factor`(ii),(iv)), with `d = dim 𝔤` and `𝖼'` the central bonds of the
coordinates of the region `Ω_{n+1}` (`centralFactor_stepReference_le`). -/
def stepCentralBound (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) : ℝ :=
  ((C.L : ℝ) ^ (3 * Module.finrank ℝ (GaugeGroup.LieSpace H.cubeTest.hG)) *
    Real.exp (Module.finrank ℝ (GaugeGroup.LieSpace H.cubeTest.hG) / 3)) ^
      (ℓ.stepCoordinateSets hLR Ω).coarse.card

omit [CompactSpace G.carrier] [NeZero N] in
variable (H ℓ) in
/-- The bound `z̄` of the factor of the central bonds is nonnegative. -/
theorem stepCentralBound_nonneg (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    0 ≤ H.stepCentralBound ℓ hLR Ω := by
  unfold stepCentralBound
  positivity

namespace StepIdentitySetting

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **The factor `z^{(n)}` of the central bonds at the reference field is at most
`z̄ = (L^{3d} e^{d/3})^{#𝖼'}`** (`stepCentralBound`; Core, `lem:jacobian-factor`(ii),(iv)), at
every field `V^{out}_n` and every field `W ∈ 𝒲`: the reference field is a real setting of the
coordinates (`isStepReferenceFamily`, `IsRealCoordinateSetting.of_gField`), and
`IsRealCoordinateSetting.centralFactor_le`. -/
theorem centralFactor_stepReference_le (Ω : ℓ.newRegions hk)
    {Vout : ℓ.stepOutBonds Ω → G.carrier} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
    (hw : w ∈ T.regularSet Ω Vout) :
    centralFactor H.cubeTest.hG H.cubeTest.r C.L
        (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
        (ℓ.stepCoordinateSets T.hLR Ω).coarse ≤ H.stepCentralBound ℓ T.hLR Ω :=
  (IsRealCoordinateSetting.of_gField
    ((T.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw)).centralFactor_le H.cubeTest.hG
    H.cubeTest.hr C.odd_L (by have := C.three_le_cellNum_succ hk; omega)

/-- The factor `z^{(n)}` of the central bonds at the reference field is nonnegative
(`centralFactor_nonneg`). -/
theorem centralFactor_stepReference_nonneg (Ω : ℓ.newRegions hk)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier) :
    0 ≤ centralFactor H.cubeTest.hG H.cubeTest.r C.L
      (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
      (ℓ.stepCoordinateSets T.hLR Ω).coarse :=
  centralFactor_nonneg _ _

include T in
/-- **The factor `𝒥(W, g_n A) / 𝒥(W, 0)` of `eq:step-identity` is bounded uniformly in the
setting** (Core, `thm:step-identity`, `lem:jacobian-factor`(ii),(iv)): at a region `Ω_{n+1}` there
is one constant `c ≥ 0` bounding `|𝒥(W, g_n A) / 𝒥(W, 0)|` in every setting with the numbers of
the anchor setting `T` (whatever its data, fixed field, coupling and supports), at every field
`V^{out}_n`, every field `W` of its regular set and every fluctuation `A` of the domain of the
integral over `A`
(`exists_abs_fluctJacobian_div_le` at the reference fields `V^{ref}_W`, which are coordinate
settings by `isStepReferenceFamily`, and the radius `(π/2) C₁₂ ε_n`, which satisfies the hypothesis
of `thm:fluctuation-coordinates` by `mul_stepRadius_le`).  The settings of the fibres of a term
(`componentFibre`) differ in their data and fixed field. -/
theorem exists_forall_setting_abs_stepJacobianRatio_le (Ω : ℓ.newRegions hk) :
    ∃ c, 0 ≤ c ∧ ∀ (T' : H.StepIdentitySetting O K hr hG eMc ℓ hk)
      (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T'.hLR Ω).coarse → G.carrier), w ∈ T'.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T'.g (H.stepRadius O n),
        |H.stepJacobianRatio ℓ T'.hLR Ω (T'.W Ω).sites T'.V T'.g A w (T'.outField Ω Vout)| ≤ c := by
  obtain ⟨c, hc⟩ := exists_abs_fluctJacobian_div_le (S := ℓ.stepCoordinateSets T.hLR Ω)
    H.cubeTest.hG H.cubeTest.hr C.odd_L (C.three_le_cellNum_succ hk) T.hyp.mul_stepRadius_le
  exact ⟨max c 0, le_max_right c 0, fun T' Vout w hw A hA ↦ (hc _ _
    ((T'.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw) _
    (H.norm_lieForm_stepScaledFluct_le ℓ T'.hLR Ω T'.hyp.g_pos.le (H.stepRadius_nonneg O n)
      hA)).trans (le_max_left c 0)⟩

/-- **The factor `𝒥(W, g_n A) / 𝒥(W, 0)` of `eq:step-identity` is bounded uniformly** (Core,
`thm:step-identity`, `lem:jacobian-factor`(ii),(iv)): at a region `Ω_{n+1}` there is one constant
`c` bounding `|𝒥(W, g_n A) / 𝒥(W, 0)|` at every field `V^{out}_n`, every field `W` of the regular
set and every fluctuation `A` of the domain of the integral over `A`
(`exists_abs_fluctJacobian_div_le` at the reference fields `V^{ref}_W`, which are coordinate
settings by `isStepReferenceFamily`, and the radius `(π/2) C₁₂ ε_n`, which satisfies the hypothesis
of `thm:fluctuation-coordinates` by `mul_stepRadius_le`). -/
theorem exists_forall_abs_stepJacobianRatio_le (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ c :=
  let ⟨c, _, hc⟩ := T.exists_forall_setting_abs_stepJacobianRatio_le Ω
  ⟨c, hc T⟩

/-- **The factor `𝒥(W, g_n A) / 𝒥(W, 0)` of `eq:step-identity` is positive** (Core,
`eq:jacobian`, `eq:fluctuation-weight`, whose logarithm it takes), at every field `V^{out}_n`,
every field `W` of the regular set and every fluctuation `A` of the domain of the integral over
`A`: both Jacobians are positive at the reference field `V^{ref}_W`, a coordinate setting by
`isStepReferenceFamily` (`IsCoordinateSetting.fluctJacobian_pos`,
`IsCoordinateSetting.le_fluctJacobian_zero`). -/
theorem stepJacobianRatio_pos (Ω : ℓ.newRegions hk) {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout)
    {A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    0 < H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout) := by
  have hS := (T.isStepReferenceFamily Ω Vout).isCoordinateSetting w hw
  have h3 := C.three_le_cellNum_succ hk
  refine div_pos (hS.fluctJacobian_pos H.cubeTest.hr C.odd_L h3 T.hyp.mul_stepRadius_le
    (H.norm_lieForm_stepScaledFluct_le ℓ T.hLR Ω T.hyp.g_pos.le (H.stepRadius_nonneg O n) hA))
    (lt_of_lt_of_le ?_ (hS.le_fluctJacobian_zero H.cubeTest.hG H.cubeTest.hr C.odd_L h3))
  have := haarDensityZero_pos H.cubeTest.hG
  have := C.odd_L.pos
  positivity

/-- **The factor `z^{(n)}(V^{ref}_W) · |𝒥(W, g_n A) / 𝒥(W, 0)|` of `eq:step-identity` is bounded
uniformly** (Core, `thm:step-identity`, `lem:jacobian-factor`(ii),(iv)): the central factor at the
reference field is at most `(L^{3d} e^{d/3})^{#𝖼'}` (`centralFactor_stepReference_le`),
and the ratio is bounded uniformly (`exists_forall_abs_stepJacobianRatio_le`). -/
theorem exists_forall_centralFactor_mul_abs_stepJacobianRatio_le (Ω : ℓ.newRegions hk) :
    ∃ c, ∀ (Vout : ℓ.stepOutBonds Ω → G.carrier)
      (w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier), w ∈ T.regularSet Ω Vout →
      ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        centralFactor H.cubeTest.hG H.cubeTest.r C.L
            (H.stepReference ℓ T.hLR Ω (T.W Ω).sites T.V w (T.outField Ω Vout)).toConfig
            (ℓ.stepCoordinateSets T.hLR Ω).coarse *
          |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ c := by
  obtain ⟨c, hc⟩ := T.exists_forall_abs_stepJacobianRatio_le Ω
  exact ⟨_, fun Vout w hw A hA ↦ mul_le_mul (T.centralFactor_stepReference_le Ω hw)
    (hc Vout w hw A hA) (abs_nonneg _) (H.stepCentralBound_nonneg ℓ T.hLR Ω)⟩

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
