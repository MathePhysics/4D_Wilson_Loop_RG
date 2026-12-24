module

public import CoreLean.WilsonLoop.Core.StepInnerIntegral

@[expose] public section

/-!
# The objects of a step on the fibres of the step identity

The step identity (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:step-identity`)
integrates over the fibres `(W, V^{out}_n)`: a field `W` on `𝖼(Ω_{n+1})` and a field `V^{out}_n`
off `𝖻(Ω_{n+1})`.  The objects of a step (`HistoryTests.BoundaryChangeStep`: the field
`eq:step-field`, the Jacobian ratio, the reference field `V^{ref}`, the factors `z^{(n)}_in`,
`z^{(n)}_out` and the background `U_{n+1}`) are read at the step's own data
`(W, V^{out}_n) = (M(V_n)|_{𝖼(Ω_{n+1})}, V_n)`, as the Core reads them "at `V_n`".  The proof of
`lem:step-term` applies `prop:boundary-change` on each fibre at the reference field `V_n` of the
fibre, the field `eq:step-field` at `A = 0` (`StepIdentitySetting.fibreField`): the step of the
fibre (`StepIdentitySetting.fibreStep`).  This file shows that the objects of that step are the
objects of the setting at the fibre `(W, V^{out}_n)`, so that every object can be moved between
the step and the fibre by one rewriting.

The objects of the setting read `V^{out}_n` off `𝖻(Ω_{n+1})` only (the congruences, stated with
`GField.extensions`), and the average of the reference field of the fibre is `W` on `𝖼(Ω_{n+1})`
(`thm:fluctuation-coordinates`(i) at `A = 0`).

## Main statements

* `Label.cast_mem_extensions_fine_stepCoordinateSets`: fields which agree off `𝖻(Ω_{n+1})` agree
  off the fine bonds of the coordinates on the unit lattice of `T^{(n+1)}`.
* `HistoryTests.stepReference_congr`, `stepField_congr`, `stepJacobianRatio_congr`,
  `stepOuterWeight_congr`: the objects of a fibre read `V^{out}_n` off `𝖻(Ω_{n+1})` only, as
  `U_{n+1}(W, V^{out}_n)` and `V^{(n)}_W` do (`stepMinimiserAt_congr`,
  `stepEvaluationFieldAt_congr`, `Core/StepBoundaryChange.lean`).
* `HistoryTests.BoundaryChangeStep.background_eq_stepMinimiserAt`: the background `U_{n+1}` of a
  step is `U_{n+1}(M(V_n)|_{𝖼(Ω_{n+1})}, V_n)` (`stepMinimiser_eq_stepMinimiserAt`).
* `HistoryTests.BoundaryChangeStep.stepReference_eq_of_mem_extensions`,
  `stepField_eq_of_mem_extensions`, `jacobianRatio_eq_of_mem_extensions`,
  `stepOuterWeight_eq_of_mem_extensions`, `background_eq_of_mem_extensions`: the objects of a step
  are those of every point `(W, V^{out}_n)` of its fibre, `W = M(V_n)` on `𝖼(Ω_{n+1})` and
  `V^{out}_n = V_n` off `𝖻(Ω_{n+1})`.
* `HistoryTests.StepIdentitySetting.coarseField_fibreStep`: the field `W` of the step of a fibre
  is the field `W` of the fibre, for `W ∈ 𝒲`; and the transfers `stepField_fibreStep`,
  `fieldData_fibreStep`, `gaugeFixing_fibreStep`, `jacobianRatio_fibreStep`,
  `jacobianRatio_fibreStep_pos`, `stepReference_fibreStep`, `centralFactorIn_fibreStep`,
  `centralFactorOut_fibreStep`, `background_fibreStep`, `stepNewField_fibreStep`,
  `stepOuterWeight_fibreStep`.
* `HistoryTests.StepIdentitySetting.stepGaussian_eq_fibreStep`: the identity of the Gaussian
  weight (`BoundaryChangeStep.stepGaussian_eq`) at the step of a fibre, stated in the terms of the
  setting, its hypothesis on the Jacobian ratio discharged.
* `HistoryTests.StepIdentitySetting.fluctFactor_eq_fibreStep`,
  `StepIdentitySetting.outerFactor_eq_fibreStep`: the factors of the integrand of a term of
  `eq:step-identity` at the fibre, written with the objects of the step of the fibre, in the form
  in which the proof of `lem:step-term` ("The Gaussian weight") reads them.

## Implementation notes

* **One step per fibre.**  The objects of a step are not parameterised by `(W, V^{out}_n)`: off the
  diagonal `(M(V_n)|_{𝖼(Ω_{n+1})}, V_n)` such objects would combine the background at `V_n` with
  another fibre.  The fibre is reached through the step of the fibre and the transfers of this
  file.
* **Rewriting.**  The order, the label and the choice of a step are parameters of its type
  (`BoundaryChangeStep`), so that the objects of the step of a fibre have the types of the setting
  and the definitions of a step unfold by `rw` in goals stated in the setting.  Its coupling `S.g`
  is a field, which is `T.g` by `toBoundaryChangeStep_g`.  The transfers of this file are stated in
  the terms of the setting, with the objects of the step applied to them; `fibreStep` is
  reducible, so that they rewrite the step
  `T.toBoundaryChangeStep σ (T.fibreField σ.region w (T.outField σ.region Vout))` at every choice
  `σ`.
* **The supports.**  The background of a step and `U_{n+1}(W, V^{out}_n)` are minimisers on the
  support of the setting's region (`StepIdentitySetting.W`); the configuration `U_n(A)` of the
  old label (`BoundaryChangeStep.oldBackground`) lives on `W⁺` of the label.  The identification
  of `U_{n+1}` with the background of the new term at the new data is left to the composition.

## References

* Core, `thm:step-identity`, `thm:fluctuation-coordinates`(i), `lem:old-tests`(ii),
  `prop:boundary-change`, `lem:step-term` and its proof, `def:step-weights`(iii),
  `def:inner-integral`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The bonds off `𝖻(Ω_{n+1})` on the unit lattice -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {G : GaugeGroup N} {Vo Vo' : GField G (C.cellNum n)}

/-- **Two fields which agree off `𝖻(Ω_{n+1})` agree, on the unit lattice of `T^{(n+1)}`, off the
fine bonds of the coordinates of the step** (`unitBond_mem_fine_stepCoordinateSets_iff`). -/
theorem cast_mem_extensions_fine_stepCoordinateSets
    (h : Vo' ∈ GField.extensions (C.stepBonds hk Ω) Vo) :
    Vo'.cast (C.L_mul_cellNum_succ (by omega)).symm ∈
      GField.extensions (ℓ.stepCoordinateSets hLR Ω).fine
        (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm) := by
  intro b hb
  have hb' : (b.1, b.2.cast (C.L_mul_cellNum_succ (by omega))) ∉
      C.stepBonds hk Ω := fun hm ↦ hb (by
    simpa [Site.cast_symm_cast] using (ℓ.unitBond_mem_fine_stepCoordinateSets_iff hLR Ω).2 hm)
  rw [GField.cast_apply_eq, GField.cast_apply_eq]
  exact h _ hb'

end Label

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)

/-! ### The objects of a fibre read `V^{out}_n` off `𝖻(Ω_{n+1})` only -/

section Congr

variable {H} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)} {V : Data G C.toScales}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo Vo' : GField G (C.cellNum n)}

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
  (S : (ℓ.stepSeq hLR Ω).Support eM₁ heM₁ R₂) (hR₂ : 0 < R₂)
  (h : Vo' ∈ GField.extensions (C.stepBonds hk Ω) Vo)
include hR₂ h

/-- **`V^{ref}_W` reads `V^{out}_n` off `𝖻(Ω_{n+1})` only** (Core, `thm:fluctuation-coordinates`,
the case of a step): on `𝖻(Ω_{n+1})` it is `V^{(n)}_W` (`stepEvaluationFieldAt_congr`), off it
`V^{out}_n`, on a support of the new sequence. -/
theorem stepReference_congr :
    H.stepReference ℓ hLR Ω S.sites V w Vo' = H.stepReference ℓ hLR Ω S.sites V w Vo := by
  rw [stepReference, stepReference, H.stepEvaluationFieldAt_congr S hR₂ h]
  exact GField.glue_congr_right _ fun μ x hx ↦
    ℓ.cast_mem_extensions_fine_stepCoordinateSets h (μ, x) hx

/-- **The field `eq:step-field` reads `V^{out}_n` off `𝖻(Ω_{n+1})` only** (Core,
`thm:step-identity`): its coordinates read the reference field (`stepReference_congr`), and off
`𝖻(Ω_{n+1})` it is `V^{out}_n`. -/
theorem stepField_congr (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepField ℓ hLR Ω S.sites V g A w Vo' = H.stepField ℓ hLR Ω S.sites V g A w Vo := by
  rw [stepField, stepField, stepReference_congr S hR₂ h]
  congr 1
  exact GField.glue_congr_right _ fun μ x hx ↦
    ℓ.cast_mem_extensions_fine_stepCoordinateSets h (μ, x) hx

/-- **The Jacobian ratio `𝒥 / 𝒥|_{A=0}` reads `V^{out}_n` off `𝖻(Ω_{n+1})` only** (Core,
`thm:step-identity`, `eq:jacobian`): it reads the reference field (`stepReference_congr`). -/
theorem stepJacobianRatio_congr (g : ℝ) (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    H.stepJacobianRatio ℓ hLR Ω S.sites V g A w Vo' =
      H.stepJacobianRatio ℓ hLR Ω S.sites V g A w Vo := by
  rw [stepJacobianRatio, stepJacobianRatio, stepReference_congr S hR₂ h]

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` read `V^{out}_n` off `𝖻(Ω_{n+1})` only**: the
field `(W, M(V^{out}_n))` (`stepNewField_congr`) and the reference field (`stepReference_congr`)
do. -/
theorem stepOuterWeight_congr (g : ℝ) :
    H.stepOuterWeight ℓ hLR Ω S.sites V g w Vo' = H.stepOuterWeight ℓ hLR Ω S.sites V g w Vo := by
  rw [stepOuterWeight, stepOuterWeight, stepReference_congr S hR₂ h,
    H.stepNewField_congr h]

end Congr

namespace BoundaryChangeStep

variable {H} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **The background of a step is the minimal configuration of its own fibre**
`(M(V_n)|_{𝖼(Ω_{n+1})}, V_n)` (`stepMinimiser_eq_stepMinimiserAt`). -/
theorem background_eq_stepMinimiserAt :
    S.background =
      H.stepMinimiserAt ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn :=
  H.stepMinimiser_eq_stepMinimiserAt ..

/-! ### The objects of a step at another point of its fibre -/

section ofMemExtensions

variable {S} (hR₂ : 0 < R₂) {w : (ℓ.stepCoordinateSets S.hLR σ.region).coarse → G.carrier}
  {Vo : GField G (C.cellNum n)} (hw : S.coarseField = w)
  (hV : S.Vn ∈ GField.extensions (C.stepBonds hk σ.region) Vo)
include hR₂ hw hV

/-- **The reference field of a step is `V^{ref}_W` at every point `(W, V^{out}_n)` of its fibre**:
for `W = M(V_n)` on `𝖼(Ω_{n+1})` and `V^{out}_n` equal to `V_n` off `𝖻(Ω_{n+1})`, the reference
field `V^{ref}` of the step is `V^{ref}_W` at `(W, V^{out}_n)` (`stepReference_congr`). -/
theorem stepReference_eq_of_mem_extensions :
    S.stepReference = H.stepReference ℓ S.hLR σ.region S.W.sites S.V w Vo := by
  rw [stepReference, hw]
  exact stepReference_congr (S.W.congr (ℓ.toDomainSeq_step σ)) hR₂ hV

/-- **The field `eq:step-field` of a step is `V_n(A; W, V^{out}_n)` at every point of its fibre**
(`stepField_congr`). -/
theorem stepField_eq_of_mem_extensions (A : S.unitBonds → LieSpace S.P.hG) :
    S.stepField A = H.stepField ℓ S.hLR σ.region S.W.sites S.V S.g A w Vo := by
  rw [stepField, hw]
  exact stepField_congr (S.W.congr (ℓ.toDomainSeq_step σ)) hR₂ hV S.g A

/-- **The Jacobian ratio `𝒥 / 𝒥|_{A=0}` of a step is that of every point of its fibre**
(`stepJacobianRatio_congr`). -/
theorem jacobianRatio_eq_of_mem_extensions (A : S.unitBonds → LieSpace S.P.hG) :
    S.jacobianRatio A = H.stepJacobianRatio ℓ S.hLR σ.region S.W.sites S.V S.g A w Vo := by
  rw [jacobianRatio, hw]
  exact stepJacobianRatio_congr (S.W.congr (ℓ.toDomainSeq_step σ)) hR₂ hV S.g A

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` at the data of a step are those of every point
of its fibre** (`stepOuterWeight_congr`). -/
theorem stepOuterWeight_eq_of_mem_extensions (g : ℝ) :
    H.stepOuterWeight ℓ S.hLR σ.region S.W.sites S.V g S.coarseField S.Vn =
      H.stepOuterWeight ℓ S.hLR σ.region S.W.sites S.V g w Vo := by
  rw [hw]
  exact stepOuterWeight_congr (S.W.congr (ℓ.toDomainSeq_step σ)) hR₂ hV g

/-- **The background `U_{n+1}` of a step is `U_{n+1}(W, V^{out}_n)` at every point of its fibre**
(`background_eq_stepMinimiserAt`, `stepMinimiserAt_congr`). -/
theorem background_eq_of_mem_extensions :
    S.background = H.stepMinimiserAt ℓ S.hLR σ.region S.W.sites S.V w Vo := by
  rw [background_eq_stepMinimiserAt, hw]
  exact H.stepMinimiserAt_congr (S.W.congr (ℓ.toDomainSeq_step σ)) hR₂ hV

end ofMemExtensions

end BoundaryChangeStep

/-! ### The step of a fibre in the setting of the step identity -/

namespace StepIdentitySetting

variable {H} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

variable (σ : ℓ.StepChoice hk) {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}

/-- **The reference field of a fibre is an extension of `V^{out}_n` into `𝖻(Ω_{n+1})`**
(`stepField_mem_extensions`). -/
theorem fibreField_mem_extensions :
    T.fibreField σ.region w (T.outField σ.region Vout) ∈
      GField.extensions (C.stepBonds hk σ.region) (T.outField σ.region Vout) :=
  stepField_mem_extensions _ _

variable {σ} (hw : w ∈ T.regularSet σ.region Vout)
include hw

/-- **The field `W` of the step of a fibre is the field `W` of the fibre** (Core,
`thm:fluctuation-coordinates`(i) at `A = 0`), for `W ∈ 𝒲`: the average of the reference field of
the fibre is `(W, M(V^{out}_n))` (`stepAverage_stepField`). -/
theorem coarseField_fibreStep : (T.fibreStep σ w Vout).coarseField = w := by
  have h := H.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw)
    (T.norm_lieForm_stepScaledFluct_zero_le σ.region)
  rw [BoundaryChangeStep.coarseField, toBoundaryChangeStep_Vn, h, stepNewField,
    GField.restrict_glue]

/-- **The reference field `V^{ref}` of the step of a fibre is `V^{ref}_W` of the fibre**
(`coarseField_fibreStep`, `BoundaryChangeStep.stepReference_eq_of_mem_extensions`). -/
theorem stepReference_fibreStep :
    (T.fibreStep σ w Vout).stepReference =
      H.stepReference ℓ T.hLR σ.region (T.W σ.region).sites T.V w (T.outField σ.region Vout) :=
  (T.fibreStep σ w Vout).stepReference_eq_of_mem_extensions K.R₂_pos (T.coarseField_fibreStep hw)
    (T.fibreField_mem_extensions σ)

/-- **The field `eq:step-field` of the step of a fibre is the field `V_n(A; W, V^{out}_n)` of the
fibre** (`coarseField_fibreStep`, `BoundaryChangeStep.stepField_eq_of_mem_extensions`). -/
theorem stepField_fibreStep (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    (T.fibreStep σ w Vout).stepField A =
      H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout) :=
  (T.fibreStep σ w Vout).stepField_eq_of_mem_extensions K.R₂_pos (T.coarseField_fibreStep hw)
    (T.fibreField_mem_extensions σ) A

/-- The data of the step of a fibre at the field `eq:step-field` are the data of the setting with
the field `V_n(A; W, V^{out}_n)` of the fibre on the layer `n` (Core, `eq:step-identity`). -/
theorem fieldData_fibreStep (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    (T.fibreStep σ w Vout).fieldData A =
      Function.update T.V n
        (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
          (T.outField σ.region Vout)) :=
  congrArg (Function.update T.V n) (T.stepField_fibreStep hw A)

/-- The gauge-fixing function `𝐆(Γ_{n+1}, V_n(A))` of the step of a fibre is that of the field
`V_n(A; W, V^{out}_n)` of the fibre (Core, `eq:gauge-fixing-function`, `eq:step-identity`). -/
theorem gaugeFixing_fibreStep (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    (T.fibreStep σ w Vout).gaugeFixing A =
      H.𝔱.gaugeFixingFunction n hk
        ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region))
        (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
          (T.outField σ.region Vout)) :=
  congrArg (H.𝔱.gaugeFixingFunction n hk _) (T.stepField_fibreStep hw A)

/-- **The Jacobian ratio `𝒥 / 𝒥|_{A=0}` of the step of a fibre is that of the fibre**
(`coarseField_fibreStep`, `BoundaryChangeStep.jacobianRatio_eq_of_mem_extensions`). -/
theorem jacobianRatio_fibreStep (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    (T.fibreStep σ w Vout).jacobianRatio A =
      H.stepJacobianRatio ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w
        (T.outField σ.region Vout) :=
  (T.fibreStep σ w Vout).jacobianRatio_eq_of_mem_extensions K.R₂_pos (T.coarseField_fibreStep hw)
    (T.fibreField_mem_extensions σ) A

/-- **The Jacobian ratio of the step of a fibre is positive** on the domain of the integral over
`A` (`jacobianRatio_fibreStep`, `stepJacobianRatio_pos`): the hypothesis `hJ` of
`BoundaryChangeStep.stepGaussian_eq` at the step of a fibre. -/
theorem jacobianRatio_fibreStep_pos {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    0 < (T.fibreStep σ w Vout).jacobianRatio A := by
  rw [T.jacobianRatio_fibreStep hw]
  exact T.stepJacobianRatio_pos σ.region hw hA

/-- **`z^{(n)}_in` of the step of a fibre is read at `V^{ref}_W` of the fibre**
(`stepReference_fibreStep`). -/
theorem centralFactorIn_fibreStep (Λ : Finset (C.r (n + 1) hk).Idx) :
    (T.fibreStep σ w Vout).centralFactorIn Λ =
      C.centralFactorIn n hk H.cubeTest.hG H.cubeTest.r
        (H.stepReference ℓ T.hLR σ.region (T.W σ.region).sites T.V w
          (T.outField σ.region Vout)).toConfig
        ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ) := by
  rw [BoundaryChangeStep.centralFactorIn, T.stepReference_fibreStep hw]

/-- **`z^{(n)}_out` of the step of a fibre is read at `V^{ref}_W` of the fibre**
(`stepReference_fibreStep`). -/
theorem centralFactorOut_fibreStep (Λ : Finset (C.r (n + 1) hk).Idx) :
    (T.fibreStep σ w Vout).centralFactorOut Λ =
      C.centralFactorOut n hk H.cubeTest.hG H.cubeTest.r
        (H.stepReference ℓ T.hLR σ.region (T.W σ.region).sites T.V w
          (T.outField σ.region Vout)).toConfig
        ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ) := by
  rw [BoundaryChangeStep.centralFactorOut, T.stepReference_fibreStep hw]

/-- **The background `U_{n+1}` of the step of a fibre is the minimal configuration
`U_{n+1}(W, V^{out}_n)` of the fibre** (`coarseField_fibreStep`,
`BoundaryChangeStep.background_eq_of_mem_extensions`). -/
theorem background_fibreStep :
    (T.fibreStep σ w Vout).background =
      H.stepMinimiserAt ℓ T.hLR σ.region (T.W σ.region).sites T.V w (T.outField σ.region Vout) :=
  (T.fibreStep σ w Vout).background_eq_of_mem_extensions K.R₂_pos (T.coarseField_fibreStep hw)
    (T.fibreField_mem_extensions σ)

/-- **The field `(W, M(V^{out}_n))` of the step of a fibre is that of the fibre**
(`coarseField_fibreStep`, `stepNewField_congr`). -/
theorem stepNewField_fibreStep :
    H.stepNewField ℓ (T.fibreStep σ w Vout).hLR σ.region (T.fibreStep σ w Vout).coarseField
        (T.fibreStep σ w Vout).Vn =
      H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout) := by
  rw [T.coarseField_fibreStep hw]
  exact H.stepNewField_congr (T.fibreField_mem_extensions σ)

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` at a fibre are those at the data of the step of
the fibre** (`coarseField_fibreStep`, `BoundaryChangeStep.stepOuterWeight_eq_of_mem_extensions`),
where `BoundaryChangeStep.stepOuterWeight_eq_mul_centralFactorIn_mul_centralFactorOut` splits
`z^{(n)}`. -/
theorem stepOuterWeight_fibreStep (g : ℝ) :
    H.stepOuterWeight ℓ T.hLR σ.region (T.W σ.region).sites T.V g w (T.outField σ.region Vout) =
      H.stepOuterWeight ℓ (T.fibreStep σ w Vout).hLR σ.region (T.fibreStep σ w Vout).W.sites
        (T.fibreStep σ w Vout).V g (T.fibreStep σ w Vout).coarseField (T.fibreStep σ w Vout).Vn :=
  ((T.fibreStep σ w Vout).stepOuterWeight_eq_of_mem_extensions K.R₂_pos
    (T.coarseField_fibreStep hw) (T.fibreField_mem_extensions σ) g).symm

/-- **The identity of the Gaussian weight at a fibre** (Core, the proof of `lem:step-term`, "The
Gaussian weight", with `eq:step-gaussian`): `BoundaryChangeStep.stepGaussian_eq` at the step of the
fibre, stated with the order, the coupling and the fluctuations of the setting, its hypothesis
`𝒥 / 𝒥|_{A=0} > 0` discharged on the domain of the integral over `A`
(`jacobianRatio_fibreStep_pos`): for the coupling `g_n` of the setting equal to that of the
density up to sign,

`e^{𝒲(U_n(A)) - E} e^{-g_n⁻² 𝐆(Γ_{n+1}, V_n)} 𝒥/𝒥|_{A=0}
  = e^{𝒲(U_{n+1}) - E} exp(-½ ⟨A, Γ A⟩ + Θ(A))`. -/
theorem stepGaussian_eq_fibreStep {t : CoreTerm C G n} {c : DensityConstants C G}
    {D : DensityCouplings N C} (x : t.Field)
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n))
    (hg : T.g ^ 2 = D.coupling n ^ 2) :
    Complex.exp (t.exponentAt c D x ((T.fibreStep σ w Vout).oldBackground A)) *
        (Real.exp (-(1 / T.g ^ 2) * (T.fibreStep σ w Vout).gaugeFixing A) *
          (T.fibreStep σ w Vout).jacobianRatio A : ℝ) =
      Complex.exp (t.exponentAt c D x (T.fibreStep σ w Vout).background) *
        Complex.exp (-((T.fibreStep σ w Vout).gaussForm A : ℂ) / 2 +
          (T.fibreStep σ w Vout).innerExponent t c D x A) :=
  (T.fibreStep σ w Vout).stepGaussian_eq x A hg (T.jacobianRatio_fibreStep_pos hw hA)

/-- **The factors of the integrand over `A` at a fibre, with the objects of the step of the
fibre** (Core, the proof of `lem:step-term`, "The Gaussian weight"): with `S` the step of the
fibre (`fibreStep`), the factors `F` (`fluctFactor`) at `(W, V^{out}_n)` are
`ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) (e^{-g_n⁻² 𝐆(Γ_{n+1}, V_n(A))} 𝒥 / 𝒥|_{A=0}) Φ(V_n(A))` at the
field `eq:step-field` of `S` (`stepField_fibreStep`, `jacobianRatio_fibreStep`): the last two
factors of the weight are the real factor of `stepGaussian_eq_fibreStep`. -/
theorem fluctFactor_eq_fibreStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : GField G (C.cellNum n) → E) (A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG) :
    T.fluctFactor σ.region Φ A w (T.outField σ.region Vout) =
      (H.stepZeta ℓ hk T.g σ.region ((T.fibreStep σ w Vout).stepField A)
            (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
          H.regionTest n hk.le
            (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge σ.region))
            ((T.fibreStep σ w Vout).stepField A) *
          (Real.exp (-(1 / T.g ^ 2) * (T.fibreStep σ w Vout).gaugeFixing A) *
            (T.fibreStep σ w Vout).jacobianRatio A)) •
        Φ ((T.fibreStep σ w Vout).stepField A) := by
  rw [T.jacobianRatio_fibreStep hw, ← mul_assoc]
  simp only [BoundaryChangeStep.gaugeFixing, T.stepField_fibreStep hw]
  rfl

/-- **The outer factors at a fibre, with `z^{(n)} = z^{(n)}_in z^{(n)}_out` of the step of the
fibre** (Core, `def:step-weights`(iii), the proof of `lem:step-term`): the outer factors
`f χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` (`outerFactor`) at `(W, V^{out}_n)` are `f` and
`χ_{n+1}(Ω_{n+1})` at the field `(W, M(V^{out}_n))`, `e^{E₀}` and the factors
`z^{(n)}_in z^{(n)}_out` of the step of the fibre (`stepOuterWeight_fibreStep`,
`BoundaryChangeStep.stepOuterWeight_eq_mul_centralFactorIn_mul_centralFactorOut`,
`stepNewField_fibreStep`), for every union `Λ` of cubes of `𝗋_{n+1}`. -/
theorem outerFactor_eq_fibreStep (f : GField G (C.cellNum (n + 1)) → ℝ)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    T.outerFactor σ.region f w Vout =
      f (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
        (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
            (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) *
          Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
            ((C.r (n + 1) hk).unionSites σ.region)) *
          ((T.fibreStep σ w Vout).centralFactorIn Λ *
            (T.fibreStep σ w Vout).centralFactorOut Λ)) := by
  rw [outerFactor, stepOuterFactor, T.stepOuterWeight_fibreStep hw,
    BoundaryChangeStep.stepOuterWeight_eq_mul_centralFactorIn_mul_centralFactorOut,
    T.stepNewField_fibreStep hw]

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
