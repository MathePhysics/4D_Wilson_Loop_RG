module

public import CoreLean.WilsonLoop.Core.StepInnerOuterIntegral
public import CoreLean.WilsonLoop.Core.UnitFormOn

@[expose] public section

/-!
# The Gaussian weight of a step as a split Gaussian — `lem:gaussian-splitting` at a step

The Gaussian weight `exp(-½⟨A, Γ A⟩)`, `Γ = C^*Δ^{(n)}C`, of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:step-gaussian`) is taken at the background
`U_{n+1}` of the step, the minimal configuration of `lem:old-tests`(ii).  For a union `Λ = Λ_{n+1}`
it splits along `𝖻^*(Ω_{n+1}) = 𝖡^out ⊔ 𝖡^in` (`lem:gaussian-splitting`, `def:step-operation`,
`def:inner-integral`): at `A = A^in + A^out`,

`⟨A, Γ A⟩ = ⟨A^in + a, Γ (A^in + a)⟩ + ⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩`,
`a = C^{(n)}(Λ) Γ A^out`,

the first term being the weight of the inner integral `𝖨` and the second the weight of the outer
field in the operation `eq:step-operation`.  This file names these objects at the data of a step
(`HistoryTests.BoundaryChangeStep`), specialising the splitting of the form of the unit lattice
(`Core/StepGaussian.lean`) and the weighted Gaussian integral over a subspace
(`QuadraticForm.integral_smul_exp_neg_half_apply_add`), names the factors `z^{(n)}_in`,
`z^{(n)}_out` of the central bonds, and shows that `χ^{(n)}(Λ)` may be read at the field
`A = A^in + A^out`, as `def:inner-integral` and `lem:inner-mean` read it, rather than at the
variable `A' = A^in + A'^out` of `eq:step-operation`.

## Main definitions

In the namespace `HistoryTests.BoundaryChangeStep`, for a step `S` and a union `Λ` of cubes of
`𝗋_{n+1}`:

* `S.background`: the background `U_{n+1}` (`stepMinimiser`).
* `S.unitData`, `S.unitForms`: the data of the form of the unit lattice at the pair `(U_{n+1}, J(U_{n+1}))` on the support, and the form with the
  operators on the Dirichlet domain `Ω_D` of the step.
* `S.gaussForm`: the form `Γ = C^*Δ^{(n)}C` on the functions on `𝖻^*(Ω_{n+1})`;
  `S.innerGaussForm Λ`: the same form on the functions on `𝖡^in = 𝖻^*(Λ)`.
* `S.innerMean Λ`: the linear map `A^out ↦ a = C^{(n)}(Λ) Γ A^out` of the outer fields.
* `S.outerForm Λ`: the form `A^out ↦ ⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩` of the outer fields.
* `S.coarseField`: the field `W = M(V_n)` on `𝖼(Ω_{n+1})`; `S.stepReference`: the reference
  field `V^{ref}` of the coordinates at the data of the step;
  `S.centralFactorIn Λ`, `S.centralFactorOut Λ`: the factors `z^{(n)}_in`, `z^{(n)}_out` of
  `z^{(n)}` there.

## Main statements

* `gaussForm_innerOuterFluct`: **`eq:gaussian-splitting` at a step**;
  `exp_neg_half_gaussForm_innerOuterFluct`: the splitting of the Gaussian weight.
* `integral_smul_exp_neg_half_gaussForm_innerOuterFluct`: the weighted integral over the inner
  field, `∫ e^{-½⟨A, ΓA⟩} φ(A^in) dA^in = e^{-½ S(A^out)} ∫ e^{-½⟨A^in + a, Γ(A^in + a)⟩} φ(A^in)
  dA^in`, the form in which the inner integral `𝖨` of `def:inner-integral` appears.
* `innerMean_eq_unitCovariance`, `outerForm_eq`: `a = C^{(n)}(Λ) Γ A^out` and
  `S(A^out) = ⟨A^out, Γ A^out⟩ - ⟨Γ A^out, C^{(n)}(Λ) Γ A^out⟩`.
* `Label.centralFactor_coarse_stepCoordinateSets`: `z^{(n)} = z^{(n)}_in z^{(n)}_out` at every
  configuration; `centralFactorIn_mul_centralFactorOut`: the same at the reference field of the
  step, the factor of `stepOuterWeight` at the data of the step
  (`stepOuterWeight_eq_mul_centralFactorIn_mul_centralFactorOut`).
* `BoundaryChangeConstants.Holds.fluctPassProduct_innerOuterFluct_outerField`,
  `BoundaryChangeConstants.Holds.regionInnerIntegral_eq`: **`χ^{(n)}(Λ)` at `A = A^in + A^out`**:
  at every outer variable of `𝒜'_out`, `χ^{(n)}(Λ)` is the same at `A'` and at `A`, so that the
  integral over the inner variable (`regionInnerIntegral`) of `eq:step-operation`, which reads
  `χ^{(n)}(Λ)` at `A'`, is the integral which reads it at `A`.

## Implementation notes

* **The outer field.**  The mean and the outer form are functions of the outer *field*
  `A^out = Ψ_{n+1}(A'^out)` (a linear map and a quadratic form on the functions on `𝖡^out`), as
  the Core keeps the terms of a step as functions of the outer field (the remark after
  `def:step-operation`); at the outer variable `A'^out` of the step they are read at
  `S.outerField Λ A'^out`, the image under `Ψ_{n+1}`, not at `A'^out`.
* **Positivity.**  The positivity of `Γ` on the functions on `𝖡^in` is the hypothesis `hΓ` of the
  statements which need it.  The proof of `lem:step-term` takes it from `thm:unit-lattice`(i) at
  the background `U_{n+1}`; that is discharged in a later step.  The mean and the outer form are
  defined without it: they are the shift and the Schur complement whenever `Γ` is nondegenerate on
  the inner fields, and if `Γ` is degenerate there the mean takes its junk value `0`.
* **The central factors** are read at the reference field `V^{ref}` of the coordinates at the data
  `(W, V^{out}_n) = (M(V_n), V_n)` of the step (`HistoryTests.stepReference`), where
  `stepOuterWeight` reads `z^{(n)}`; on `𝖻(Ω_{n+1})` this is the field
  `V^{(n)} = M^n(U_{n+1})` of the data of `lem:old-tests`(ii) (`stepReference_eq`), at which
  `def:step-weights`(iii) takes the maps `q_c`.

## References

* Core, `eq:step-gaussian`, `lem:gaussian-splitting`, `def:step-operation`, `def:inner-integral`,
  `lem:inner-mean`, `def:step-weights`(iii), the proof of `lem:step-term` ("The Gaussian weight"),
  `prop:boundary-change`(iii).
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

/-! ### The factors of the central bonds of a step -/

namespace Label

variable {C : CubeSystem}

/-- **`z^{(n)}` of a step is `z^{(n)}_in z^{(n)}_out` at every configuration** (Core,
`def:step-weights`(iii), the proof of `lem:step-term`: "with `z^{(n)} = z^{(n)}_in z^{(n)}_out`"):
the product over `𝖼(Ω_{n+1})` (`DomainSeq.coarse_stepCoordinateSets`) of the factors of the
central bonds splits into the bonds with both ends in `Λ` and the others. -/
theorem centralFactor_coarse_stepCoordinateSets {n : ℕ} (ℓ : Label C n) {hk : n < C.k}
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) (Λ : Finset (C.r (n + 1) hk).Idx)
    {G : GaugeGroup N} (hG : G.LieInput) (r : ℝ) (V : Config N (C.L * C.cellNum (n + 1))) :
    centralFactor hG r C.L V (ℓ.stepCoordinateSets hLR Ω).coarse =
      C.centralFactorIn n hk hG r V ((C.r (n + 1) hk).unionSites Ω)
          ((C.r (n + 1) hk).unionSites Λ) *
        C.centralFactorOut n hk hG r V ((C.r (n + 1) hk).unionSites Ω)
          ((C.r (n + 1) hk).unionSites Λ) := by
  rw [Scales.centralFactorIn_mul_centralFactorOut, DomainSeq.coarse_stepCoordinateSets,
    Label.stepSeq_Ω_succ]

end Label

namespace HistoryTests.BoundaryChangeStep

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-! ### The form `Γ` at the background of the step -/

/-- **The background `U_{n+1}` of a step** (Core, `def:step-setting`(iii), `lem:old-tests`(ii)):
the axial minimiser on the support `W` for the data of the new sequence (`stepMinimiser`). -/
abbrev background : GField G C.size :=
  H.stepMinimiser ℓ σ S.hLR S.W.sites S.V S.Vn

section GaussForm

variable [NeZero N]

/-- **The background on the support, continued by the trivial field** (Core, `def:step-setting`): the operators of the step on the Dirichlet domain read
the background on the support `W` only. -/
def supportBackground : GField G C.size :=
  (SupportField.restrict S.W.sites S.background).extend 1

/-- **The data of the form of the unit lattice of a step** (Core, `def:unit-form`,
`eq:step-gaussian`): the data of the new sequence (`DomainSeq.stepData`) at the pair
`(U_{n+1}, J(U_{n+1}))` of the background on the support and its current. -/
def unitData : UnitFormData N C.L (C.cellNum (n + 1)) :=
  (ℓ.step σ S.hLR).toDomainSeq.stepData H.cubeTest.r n hk S.supportBackground.toConfig
    (current (C.spacing 0 : ℂ) S.P.hG S.supportBackground.toConfig)

/-- **The form of the unit lattice of a step with its projection `C`** (Core, `def:unit-form`, `def:step-setting`), with the operators on the
Dirichlet domain `Ω_D` of the step. -/
def unitForms : StepForms S.P.hG (C.L * C.cellNum (n + 1)) :=
  S.unitData.formsOn S.P.hG S.ΩD

/-- **The form `Γ = C^*Δ^{(n)}C` of a step** (Core, `eq:step-gaussian`, `def:step-operation`): the
form of the unit lattice at the background, on the functions on `𝖻^*(Ω_{n+1})`. -/
abbrev gaussForm : QuadraticForm ℝ (S.unitBonds → LieSpace S.P.hG) :=
  unitRealForm S.P.hG S.unitForms S.unitBonds

variable (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The form `Γ` on the inner fields** (Core, `def:inner-integral`, `lem:gaussian-splitting`):
the form of the unit lattice at the background on the functions on `𝖡^in = 𝖻^*(Λ)`, the
restriction of `gaussForm` (`gaussForm_comp_extendFluct`).  Its inverse is the covariance
`C^{(n)}(Λ)` (`unitCovariance`). -/
abbrev innerGaussForm : QuadraticForm ℝ (σ.innerBonds Λ → LieSpace S.P.hG) :=
  unitRealForm S.P.hG S.unitForms (σ.innerBonds Λ)

/-- **The mean `a = C^{(n)}(Λ) Γ A^out` of the inner field** (Core, `lem:gaussian-splitting`,
`def:inner-integral`, `lem:inner-mean`), a linear map of the outer fields on `𝖡^out`: the shift of
the Schur complement of `Γ` along the inner fields (`unitInnerMean`), at the outer field extended
by zero (`innerMean_eq_unitCovariance`).  At the outer variable `A'^out` of a step the outer field
is `S.outerField Λ A'^out`. -/
def innerMean :
    (σ.outerBonds Λ → LieSpace S.P.hG) →ₗ[ℝ] σ.innerBonds Λ → LieSpace S.P.hG :=
  unitInnerMean S.P.hG S.unitForms (σ.innerBonds_subset_stepUnitBonds Λ) ∘ₗ
    extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ)

/-- **The form `⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩` of the outer field** (Core,
`lem:gaussian-splitting`, `eq:step-operation`), a quadratic form of the outer fields on `𝖡^out`:
the Schur complement of `Γ` along the inner fields (`unitOuterForm`), at the outer field extended
by zero (`outerForm_eq`).  At the outer variable `A'^out` of a step the outer field is
`S.outerField Λ A'^out`. -/
def outerForm : QuadraticForm ℝ (σ.outerBonds Λ → LieSpace S.P.hG) :=
  (unitOuterForm S.P.hG S.unitForms (σ.innerBonds_subset_stepUnitBonds Λ)).comp
    (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ))

/-- The mean at an outer field is the shift of the form at the field extended by zero. -/
theorem innerMean_apply (A : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.innerMean Λ A =
      unitInnerMean S.P.hG S.unitForms (σ.innerBonds_subset_stepUnitBonds Λ)
        (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) :=
  rfl

/-- The outer form at an outer field is the Schur complement at the field extended by zero. -/
theorem outerForm_apply (A : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.outerForm Λ A =
      unitOuterForm S.P.hG S.unitForms (σ.innerBonds_subset_stepUnitBonds Λ)
        (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) := by
  rw [outerForm, QuadraticMap.comp_apply]

/-- **`Γ` on the inner fields is the restriction of `Γ`**: `⟨C B̃, Δ^{(n)} C B̃⟩` reads an inner
field extended by zero (`unitRealForm_comp_extendFluct`). -/
theorem gaussForm_comp_extendFluct :
    S.gaussForm.comp (extendFluct S.P.hG (σ.innerBonds_subset_stepUnitBonds Λ)) =
      S.innerGaussForm Λ :=
  unitRealForm_comp_extendFluct _ _

variable {Λ} (hΓ : (S.innerGaussForm Λ).PosDef)
include hΓ

/-- **The mean of the inner field is `a = C^{(n)}(Λ) Γ A^out`** (Core, `lem:gaussian-splitting`,
`lem:inner-mean`), for `Γ` positive definite on the inner fields (`thm:unit-lattice`(i)): the
covariance `C^{(n)}(Λ)` of the inner bonds applied to `Γ A^out` read at the inner bonds. -/
theorem innerMean_eq_unitCovariance (A : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.innerMean Λ A =
      unitCovariance S.P.hG S.unitForms (σ.innerBonds Λ)
        (unitGamma S.P.hG S.unitForms S.unitBonds
            (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) ∘
          bondInclusion (σ.innerBonds_subset_stepUnitBonds Λ)) := by
  rw [innerMean_apply]
  exact unitInnerMean_eq_unitCovariance _ hΓ _

/-- **The form of the outer field is `⟨A^out, Γ A^out⟩ - ⟨Γ A^out, C^{(n)}(Λ) Γ A^out⟩`** (Core,
`lem:gaussian-splitting`, `eq:step-operation`: `⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩`), for `Γ`
positive definite on the inner fields, the second pairing on the inner bonds. -/
theorem outerForm_eq (A : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.outerForm Λ A =
      fluctPairing S.unitBonds _
          (unitGamma S.P.hG S.unitForms S.unitBonds
            (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A))
          (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) -
        fluctPairing (σ.innerBonds Λ) _
          (unitGamma S.P.hG S.unitForms S.unitBonds
              (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) ∘
            bondInclusion (σ.innerBonds_subset_stepUnitBonds Λ))
          (unitCovariance S.P.hG S.unitForms (σ.innerBonds Λ)
            (unitGamma S.P.hG S.unitForms S.unitBonds
                (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) A) ∘
              bondInclusion (σ.innerBonds_subset_stepUnitBonds Λ))) := by
  rw [outerForm_apply, unitOuterForm_apply _ hΓ]

variable (Ain : σ.innerBonds Λ → LieSpace S.P.hG) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)

/-- **`eq:gaussian-splitting` at a step** (Core, `lem:gaussian-splitting`, `def:step-operation`,
the proof of `lem:step-term`, "The Gaussian weight"): at `A = A^in + A^out`,
`⟨A, Γ A⟩ = ⟨A^in + a, Γ (A^in + a)⟩ + ⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩`, for `Γ` positive
definite on the inner fields. -/
theorem gaussForm_innerOuterFluct :
    S.gaussForm (σ.innerOuterFluct S.P.hG Λ Ain Aout) =
      S.innerGaussForm Λ (Ain + S.innerMean Λ Aout) + S.outerForm Λ Aout := by
  rw [Label.StepChoice.innerOuterFluct, innerMean_apply, outerForm_apply,
    unitRealForm_extendFluct_add _ hΓ]

/-- **The splitting of the Gaussian weight at a step** (Core, `lem:gaussian-splitting`):
`e^{-½⟨A, Γ A⟩} = e^{-½⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩} e^{-½⟨A^in + a, Γ (A^in + a)⟩}`, the
first factor a function of the outer field alone. -/
theorem exp_neg_half_gaussForm_innerOuterFluct :
    Real.exp (-S.gaussForm (σ.innerOuterFluct S.P.hG Λ Ain Aout) / 2) =
      Real.exp (-S.outerForm Λ Aout / 2) *
        Real.exp (-S.innerGaussForm Λ (Ain + S.innerMean Λ Aout) / 2) := by
  rw [Label.StepChoice.innerOuterFluct, innerMean_apply, outerForm_apply,
    exp_neg_half_unitRealForm_extendFluct_add _ hΓ]

/-- **The weighted integral over the inner field** (Core, `lem:gaussian-splitting`,
`def:inner-integral`, the proof of `lem:step-term`, "The Gaussian weight"): for every measure `μ`
on the inner fields, every function `φ` of the inner field with values in a real normed space and
`Γ` positive definite on the inner fields,
`∫ e^{-½⟨A, Γ A⟩} φ(A^in) dμ(A^in) = e^{-½⟨A^out, (Γ - Γ C^{(n)}(Λ) Γ) A^out⟩}
  ∫ e^{-½⟨A^in + a, Γ (A^in + a)⟩} φ(A^in) dμ(A^in)`, `A = A^in + A^out`.  For `μ` the Lebesgue
measure and `φ(A^in) = χ^{(n)}(Λ)(A) e^{Θ(A)}` at `A = A^in + A^out`, the integral on the right
is `𝖨 / z^{(n)}_in`, the inner integral of `eq:inner-integral` without its factor
`z^{(n)}_in`. -/
theorem integral_smul_exp_neg_half_gaussForm_innerOuterFluct {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure (σ.innerBonds Λ → LieSpace S.P.hG))
    (φ : (σ.innerBonds Λ → LieSpace S.P.hG) → F) :
    ∫ Ain, Real.exp (-S.gaussForm (σ.innerOuterFluct S.P.hG Λ Ain Aout) / 2) • φ Ain ∂μ =
      Real.exp (-S.outerForm Λ Aout / 2) •
        ∫ Ain, Real.exp (-S.innerGaussForm Λ (Ain + S.innerMean Λ Aout) / 2) • φ Ain ∂μ := by
  simp only [Label.StepChoice.innerOuterFluct, innerMean_apply, outerForm_apply]
  rw [integral_smul_exp_neg_half_unitRealForm_extendFluct_add _ hΓ]

end GaussForm

/-! ### The factors `z^{(n)}_in` and `z^{(n)}_out` of the central bonds -/

/-- **The field `W = M(V_n)` of a step on `𝖼(Ω_{n+1})`** (Core, the proof of
`thm:step-identity`: the field `W` of the step at the field `V_n`): the average `M(V_n)` read on
the bonds of `𝖼(Ω_{n+1})`.  It is `coarseAverage` of the coordinates of the step at `V_n` read on
the unit lattice of `T^{(n+1)}` (`coarseField_eq_coarseAverage`). -/
def coarseField : (ℓ.stepCoordinateSets S.hLR σ.region).coarse → G.carrier :=
  GField.restrict (ℓ.stepCoordinateSets S.hLR σ.region).coarse
    (stepAverage C.toScales H.cubeTest.hr n hk S.Vn)

/-- `W = M(V_n)` is the average `coarseAverage` of the coordinates of the step at `V_n`. -/
theorem coarseField_eq_coarseAverage :
    S.coarseField =
      coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets S.hLR σ.region)
        (S.Vn.cast (C.L_mul_cellNum_succ (by have := hk; omega)).symm) :=
  rfl

/-- **The reference field `V^{ref}` of the coordinates of a step** (Core,
`thm:fluctuation-coordinates`, the case of a step, `def:step-weights`(iii)): the field
`V^{ref}_W` of `HistoryTests.stepReference` at the data of the step, `W = M(V_n)` on `𝖼(Ω_{n+1})`
(`coarseField`) and `V^{out}_n = V_n`.  It is the field `V^{(n)} = M^n(U_{n+1})` of the data of
`lem:old-tests`(ii) on `𝖻(Ω_{n+1})`, completed by `V_n` (`stepReference_eq`); `stepOuterWeight`
reads the factor `z^{(n)}` of the central bonds at this field
(`stepOuterWeight_eq_mul_centralFactorIn_mul_centralFactorOut`).  It is one field of the unit
lattice of `T^{(n+1)}`, not the reference fields `V^{(n)}_{□''}` of the cubes of the tests of the
deviation (`referenceField`). -/
def stepReference : GField G (C.L * C.cellNum (n + 1)) :=
  HistoryTests.stepReference H ℓ S.hLR σ.region S.W.sites S.V S.coarseField S.Vn

/-- **The reference field of a step is `V^{(n)}` on `𝖻(Ω_{n+1})`, completed by `V_n`**: the field
`V^{(n)}_W` at `W = M(V_n)` is the field `V^{(n)}` of `lem:old-tests`(ii)
(`stepEvaluationFieldAt_restrict_stepAverage`), the average of the order `n` of `U_{n+1}`
(`stepEvaluationField_eq`). -/
theorem stepReference_eq :
    S.stepReference =
      GField.glue (ℓ.stepCoordinateSets S.hLR σ.region).fine
        (GField.restrict _ ((H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn).cast
          (C.L_mul_cellNum_succ (by have := hk; omega)).symm))
        (S.Vn.cast (C.L_mul_cellNum_succ (by have := hk; omega)).symm) := by
  rw [stepReference, coarseField, HistoryTests.stepReference,
    stepEvaluationFieldAt_restrict_stepAverage]

variable (Λ)

/-- **`z^{(n)}_in`** (Core, `def:inner-integral`): the product of the factors `|det(L q_c)|⁻¹` of
`z^{(n)}` of the bonds `c ∈ 𝖼(Ω_{n+1})` with both ends in `Λ` (`Scales.centralFactorIn`), at the
reference field of the step. -/
def centralFactorIn : ℝ :=
  C.centralFactorIn n hk H.cubeTest.hG H.cubeTest.r S.stepReference.toConfig
    ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)

/-- **`z^{(n)}_out`** (Core, `def:step-operation`): the product of the factors of `z^{(n)}` of the
bonds `c ∈ 𝖼(Ω_{n+1})` with an end outside `Λ` (`Scales.centralFactorOut`), at the reference field
of the step. -/
def centralFactorOut : ℝ :=
  C.centralFactorOut n hk H.cubeTest.hG H.cubeTest.r S.stepReference.toConfig
    ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)

/-- **`z^{(n)} = z^{(n)}_in z^{(n)}_out`** at the reference field of a step (Core, the proof of
`lem:step-term`, "The Gaussian weight"): the factor `z^{(n)}` of `stepOuterWeight`. -/
theorem centralFactorIn_mul_centralFactorOut :
    S.centralFactorIn Λ * S.centralFactorOut Λ =
      centralFactor H.cubeTest.hG H.cubeTest.r C.L S.stepReference.toConfig
        (ℓ.stepCoordinateSets S.hLR σ.region).coarse :=
  (ℓ.centralFactor_coarse_stepCoordinateSets S.hLR σ.region Λ _ _ _).symm

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀^{(n)}(Ω_{n+1})} z^{(n)}` at the data of a step, with
`z^{(n)} = z^{(n)}_in z^{(n)}_out`** (Core, `def:step-weights`(iii), the proof of `lem:step-term`):
`stepOuterWeight` at `W = M(V_n)` and `V^{out}_n = V_n`. -/
theorem stepOuterWeight_eq_mul_centralFactorIn_mul_centralFactorOut (g : ℝ) :
    H.stepOuterWeight ℓ S.hLR σ.region S.W.sites S.V g S.coarseField S.Vn =
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
          (H.stepNewField ℓ S.hLR σ.region S.coarseField S.Vn) *
        Real.exp (stepConstant H.cubeTest.hG C.toScales n hk g (H.ε n).toReal
          ((C.r (n + 1) hk).unionSites σ.region)) *
        (S.centralFactorIn Λ * S.centralFactorOut Λ) := by
  rw [stepOuterWeight, centralFactorIn_mul_centralFactorOut, stepReference]

end HistoryTests.BoundaryChangeStep

/-! ### `χ^{(n)}(Λ)` at the field `A = A^in + A^out` -/

namespace BoundaryChangeConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {B : BoundaryChangeConstants} {O : OldTestsConstants} {eM₁ R₂ : ℕ}
  (h : B.Holds O H eM₁ R₂) {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {S : H.BoundaryChangeStep eM₁ R₂ σ} (hS : S.Hyp B O)
  {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
  {t : ℝ≥0∞} (ht : t ≤ H.ϑ n) (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
  {Aout : σ.outerBonds Λ → LieSpace S.P.hG} (hA : Aout ∈ S.outerPreDomain Λ)
include h hS hΛ ht hϑ hA

/-- **`χ^{(n)}(Λ)` at `A = A^in + A^out` is `χ^{(n)}(Λ)` at `A' = A^in + A'^out`** (Core,
`def:inner-integral`, `lem:inner-mean`, against `eq:step-operation`), at every inner variable
`A^in` and every outer variable `A'^out ∈ 𝒜'_out`, for a union `Λ` in the start of the cascade,
a threshold `t ≤ ϑ_n` and `ϑ_n ≤ (π/2) C₁₂ ε_n`.  Both vanish unless
`g_n ‖A^in(b)‖ < t ≤ (π/2) C₁₂ ε_n < 1/160` at every inner bond
(`CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero`, for either outer function), and then
`A' ∈ 𝒜'` (`innerOuterEquiv_preimage_preDomain`), `Ψ_{n+1}(A') = A`
(`change_innerOuterFluct`), and `χ^{(n)}` is the same at `A` and at `A'`
(`prop:boundary-change`(iii), `fluctPassProduct_stepChange`, the cubes of `Λ` lying in
`Ω^{∼-1}_{n+1}`). -/
theorem fluctPassProduct_innerOuterFluct_outerField (Ain : σ.innerBonds Λ → LieSpace S.P.hG) :
    fluctPassProduct hk t
        (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) =
      fluctPassProduct hk t
        (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) := by
  by_cases hin : Ain ∈ boundaryDomain S.g
  · have hA' : σ.innerOuterFluct S.P.hG Λ Ain Aout ∈ S.preDomain := by
      have hp : (Aout, Ain) ∈ σ.innerOuterEquiv S.P.hG Λ ⁻¹' S.preDomain := by
        rw [S.innerOuterEquiv_preimage_preDomain hΛ]
        exact ⟨hA, hin⟩
      rwa [Set.mem_preimage, Label.StepChoice.innerOuterEquiv_apply] at hp
    rw [← S.change_innerOuterFluct hΛ]
    exact h.fluctPassProduct_stepChange hS hA' ht
      ((CubeSystem.refine_subset_innerCubes_sdiff hΛ).trans sdiff_subset)
  · have h0 : ∀ A : σ.outerBonds Λ → LieSpace S.P.hG,
        fluctPassProduct hk t
          (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain A)))
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) = 0 := fun A ↦ by
      by_contra hχ
      rw [S.fluct_innerOuterFluct] at hχ
      exact hin (hS.fluctDomain_subset_boundaryDomain
        (CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero (ht.trans hϑ) hχ))
    rw [h0, h0]

/-- **The integral over the inner variable reads `χ^{(n)}(Λ)` at `A = A^in + A^out`** (Core,
`def:inner-integral`, `lem:inner-mean`, `eq:inner-integral`): at an outer variable
`A'^out ∈ 𝒜'_out`, for a union `Λ` in the start of the cascade, a threshold `t ≤ ϑ_n` and
`ϑ_n ≤ (π/2) C₁₂ ε_n`, the integral `regionInnerIntegral` of `eq:step-operation`, which reads
`χ^{(n)}(Λ)` at `A' = A^in + A'^out`, is `∫ χ^{(n)}(Λ)(A^in + A^out) f(A^in + A^out) dA^in`, with
the outer field `A^out = Ψ_{n+1}(A'^out)` (`fluctPassProduct_innerOuterFluct_outerField`).  The
Core passes from one reading to the other tacitly; the passage holds at every outer variable of
`𝒜'_out`, the integral over `A^in` running over all inner fields. -/
theorem regionInnerIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (S.unitBonds → LieSpace S.P.hG) → E) :
    S.regionInnerIntegral Λ t f Aout =
      ∫ Ain, fluctPassProduct hk t
          (fluctMagnitude S.g
            (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout))))
          (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
        f (σ.innerOuterFluct S.P.hG Λ Ain (S.outerField Λ Aout)) := by
  simp only [HistoryTests.BoundaryChangeStep.regionInnerIntegral,
    h.fluctPassProduct_innerOuterFluct_outerField hS hΛ ht hϑ hA]

end BoundaryChangeConstants.Holds

end WilsonLoop

end CoreLean
