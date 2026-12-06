import CoreLean.WilsonLoop.Core.FluctuationCoordinates
import CoreLean.WilsonLoop.Core.FluctuationGaussian
import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The covariance of the unit lattice: `Γ_S`, `C^{(n)}(Λ)` and `μ_{C^{(n)}(Λ)}`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`(iii)) integrates
the functions `B̃` on a set `S ⊆ 𝖻^*(𝒪)` of bonds of `T^{(n)}` with values in `𝔤` against the
Gaussian measure whose covariance is the inverse of the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩`, `Δ^{(n)}`
the form of the unit lattice (`Core/UnitForm.lean`) and `C` the projection of
`def:unit-average`(iii).  The operator of this form with respect to the pairing
`Σ_b tr B̃(b) B̃'(b)` is `Γ_S` (`def:unit-walks`(iii)), and for `S = 𝖻^*(Λ)` its inverse is the
covariance `C^{(n)}(Λ)` of the unit lattice in `Λ`.  This file defines these objects at every pair
of every sequence, as the operator, the covariance and the Gaussian measure of a real quadratic
form (`Core/FluctuationGaussian.lean`).

## Main definitions

* `CoreLean.WilsonLoop.lieQuadForm hG β P T`: the real quadratic form `B̃ ↦ Re β(P B̃, P B̃)` on the
  functions on a finite set `T` of bonds with values in `𝔤`, extended by zero to forms
  (`lieForm`), for a complex bilinear form `β` and a complex linear map `P` of the forms.
* `CoreLean.WilsonLoop.UnitFormData.proj`: the projection `C` of `def:unit-average`(iii) of the
  data of the form.
* `CoreLean.WilsonLoop.unitRealForm`: the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions on `T`
  with values in `𝔤` (`def:unit-form`(iii)).
* `CoreLean.WilsonLoop.unitGamma`: its operator `Γ_T` (`def:unit-walks`(iii)).
* `CoreLean.WilsonLoop.unitCovariance`: its inverse `C^{(n)}` (`def:unit-form`(iii)).
* `CoreLean.WilsonLoop.unitGaussian`: the Gaussian measure `μ_{C^{(n)}}` (`def:unit-form`(iii)).

## Main statements

* `CoreLean.WilsonLoop.lieQuadForm_apply`, `unitRealForm_apply`: the values of the forms.
* `CoreLean.WilsonLoop.fluctPairing_unitGamma`: `Σ_b tr B̃(b) (Γ_T B̃')(b) = ⟨C B̃, Δ^{(n)} C B̃'⟩`
  (the defining identity of `def:unit-walks`(iii)), for real pairs (the real part).
* `CoreLean.WilsonLoop.unitCovariance_eq_ringInverse_unitGamma`: `C^{(n)} = Γ^{-1}`.
* `CoreLean.WilsonLoop.isProbabilityMeasure_unitGaussian`,
  `CoreLean.WilsonLoop.map_unitGaussian_eq_multivariateGaussian`: where the form is positive
  definite, `μ_{C^{(n)}}` is a probability measure, the Gaussian measure with the covariance
  `C^{(n)}`.

## Implementation notes

* **The real part.**  The Core's form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions with values in
  `𝔤` is real at the real pairs (gauge fields with real currents) of a step.  Its covariance and
  its Gaussian measure are those of the real quadratic form `B̃ ↦ Re ⟨C B̃, Δ^{(n)} C B̃⟩`, which is
  the Core's form wherever that is real; the positivity of `thm:unit-lattice`(i) states that it is
  real and bounded below (`Core/UnitLattice.lean`).  At complex pairs (`thm:unit-lattice`(iii))
  the Core's `Γ_S` is the complex operator of the complex bilinear form `unitForm` on the
  complexified functions, which `LinearMap.BilinForm.symmCompOfNondegenerate` gives over `ℂ`
  without a new definition; it is not defined here.
* **Total definitions.**  `unitCovariance` is `formCovariance`, zero where the form is not
  positive definite, and `unitGaussian` is `gaussianOfForm`, the zero measure where `e^{-Q/2}` is
  not integrable; the Core defines `C^{(n)}(Λ)` and `μ_{C^{(n)}(Λ)}` "whenever this form is
  positive definite", and the statements here assume it.
* **Sets of bonds.**  `T` is any finite set of bonds of the unit lattice; the Core's sets are
  `S ⊆ 𝖻^*(𝒪)` and `𝖻^*(Λ)` (`Core/UnitLattice.lean`).

## References

* Core, `def:unit-average`(iii), `def:unit-form`(iii), `def:unit-walks`(iii), the remark after
  `def:unit-walks`.
-/

open MeasureTheory ProbabilityTheory LinearMap

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup Lattices SequenceIndex MultiscaleAverages SequenceAverages

/-! ### The real quadratic form of a complex bilinear form on `𝔤`-valued functions -/

section LieQuadForm

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The real quadratic form of a complex bilinear form on the functions with values in `𝔤`**:
`B̃ ↦ Re β(P B̃, P B̃)` on the functions `B̃` on a finite set `T` of bonds with values in `𝔤`,
extended by zero to forms (`lieForm`), for a complex bilinear form `β` and a complex linear map
`P` of the forms.  For `β = Δ^{(n)}` and `P = C` it is the form of `def:unit-form`(iii)
(`unitRealForm`). -/
def lieQuadForm (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n)
    (T : Finset (Fin 4 × Site n)) : QuadraticForm ℝ (T → LieSpace hG) :=
  LinearMap.BilinMap.toQuadraticMap
    (((β.restrictScalars₁₂ ℝ ℝ).compl₁₂ (P.restrictScalars ℝ ∘ₗ lieForm hG T)
      (P.restrictScalars ℝ ∘ₗ lieForm hG T)).compr₂ Complex.reLm)

variable {hG}

theorem lieQuadForm_apply (β : LinearMap.BilinForm ℂ (Form1 N n)) (P : Form1 N n →ₗ[ℂ] Form1 N n)
    (T : Finset (Fin 4 × Site n)) (B : T → LieSpace hG) :
    lieQuadForm hG β P T B = (β (P (lieForm hG T B)) (P (lieForm hG T B))).re :=
  rfl

/-- **The polar form of `lieQuadForm`** for a symmetric `β`: `Re β(P B̃, P B̃')`. -/
theorem associated_lieQuadForm {β : LinearMap.BilinForm ℂ (Form1 N n)} (hβ : β.IsSymm)
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (T : Finset (Fin 4 × Site n)) (B B' : T → LieSpace hG) :
    QuadraticMap.associated (lieQuadForm hG β P T) B B' =
      (β (P (lieForm hG T B)) (P (lieForm hG T B'))).re := by
  rw [lieQuadForm, QuadraticMap.associated_left_inverse ℝ fun x y ↦ ?_]
  · rfl
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.restrictScalars₁₂_apply_apply]
    rw [hβ.eq]

end LieQuadForm

/-! ### The form, its operator `Γ`, the covariance and the Gaussian measure -/

section UnitCovariance

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
  (d : UnitFormData N L m) (T : Finset (Fin 4 × Site (L * m)))

/-- **The projection `C` of the data** (Core, `def:unit-average`(iii)): `unitProj` at
`V^{(n)} = M^n(𝐔)` with the set `𝖼'` of the coordinate sets. -/
def UnitFormData.proj : Form1 N (L * m) →ₗ[ℂ] Form1 N (L * m) :=
  unitProj d.r L d.config d.sets.coarse

/-- **The form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` of the unit lattice** (Core, `def:unit-form`(iii)) on the
functions on a set `T` of bonds with values in `𝔤`, extended by zero, at the pair `(𝐔, 𝐉)` of
the data: the real part of the form of the unit lattice `unitForm` at `C B̃`, `C = d.proj` the
projection of `def:unit-average`(iii) at `V^{(n)} = M^n(𝐔)`. -/
def unitRealForm : QuadraticForm ℝ (T → LieSpace hG) :=
  lieQuadForm hG (unitForm hG d) d.proj T

/-- **The operator `Γ_T`** (Core, `def:unit-walks`(iii)) of the form of the unit lattice on the
functions on `T`, with respect to the pairing `Σ_b tr B̃(b) B̃'(b)`
(`fluctPairing_unitGamma`). -/
def unitGamma : Module.End ℝ (T → LieSpace hG) :=
  formOperator (unitRealForm hG d T)

/-- **The covariance of the unit lattice** (Core, `def:unit-form`(iii)): the inverse of the form
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` on the functions on `T` with values in `𝔤`, `C^{(n)}(Λ)` for
`T = 𝖻^*(Λ)`; the zero operator where the form is not positive definite. -/
def unitCovariance : Module.End ℝ (T → LieSpace hG) :=
  formCovariance (unitRealForm hG d T)

/-- **The Gaussian measure `μ_{C^{(n)}(Λ)}`** (Core, `def:unit-form`(iii)) of the covariance of the
unit lattice, on the functions on `T` with values in `𝔤` (`T = 𝖻^*(Λ)`). -/
def unitGaussian : Measure (T → LieSpace hG) :=
  gaussianOfForm (unitRealForm hG d T)

variable {hG d T}

/-- The value of the form: the real part of `⟨C B̃, Δ^{(n)} C B̃⟩`. -/
theorem unitRealForm_apply (B : T → LieSpace hG) :
    unitRealForm hG d T B =
      (unitForm hG d (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B))).re :=
  rfl

/-- **The defining identity of `Γ_T`** (Core, `def:unit-walks`(iii)):
`Σ_b tr B̃(b) (Γ_T B̃')(b) = ⟨C B̃, Δ^{(n)} C B̃'⟩` (its real part). -/
theorem fluctPairing_unitGamma (B B' : T → LieSpace hG) :
    fluctPairing T (LieSpace hG) (unitGamma hG d T B) B' =
      (unitForm hG d (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B'))).re := by
  rw [unitGamma, fluctPairing_formOperator, unitRealForm, associated_lieQuadForm isSymm_unitForm]

/-- **`C^{(n)} = Γ^{-1}`** (the remark after `def:unit-walks`: "for `S = 𝖻^*(Λ)` the inverse of
`Γ_S` is the covariance `C^{(n)}(Λ)`"). -/
theorem unitCovariance_eq_ringInverse_unitGamma :
    unitCovariance hG d T = Ring.inverse (unitGamma hG d T) :=
  rfl

/-- Where the form is positive definite, `Γ_T C^{(n)} = 1`. -/
theorem unitGamma_mul_unitCovariance (hQ : (unitRealForm hG d T).PosDef) :
    unitGamma hG d T * unitCovariance hG d T = 1 :=
  formOperator_formCovariance hQ

/-- Where the form is positive definite, `C^{(n)} Γ_T = 1`. -/
theorem unitCovariance_mul_unitGamma (hQ : (unitRealForm hG d T).PosDef) :
    unitCovariance hG d T * unitGamma hG d T = 1 :=
  formCovariance_formOperator hQ

/-- Where the form is positive definite, `μ_{C^{(n)}}` is a probability measure. -/
theorem isProbabilityMeasure_unitGaussian
    (hQ : (unitRealForm hG d T).PosDef) :
    IsProbabilityMeasure (unitGaussian hG d T) :=
  isProbabilityMeasure_gaussianOfForm hQ

/-- **`μ_{C^{(n)}}` is the Gaussian measure with the covariance `C^{(n)}`** (Core,
`def:unit-form`(iii)): in the coordinates of an orthonormal basis of `𝔤` it is
`multivariateGaussian 0 Ĉ`, `Ĉ` the matrix of `C^{(n)}` in these coordinates. -/
theorem map_unitGaussian_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hQ : (unitRealForm hG d T).PosDef)
    (b : OrthonormalBasis ι ℝ (LieSpace hG)) :
    (unitGaussian hG d T).map
        (fun B ↦ WithLp.toLp 2 (piOrthonormalCoords T b B)) =
      multivariateGaussian 0 (LinearMap.toMatrix'
        ((piOrthonormalCoords T b).toLinearMap ∘ₗ unitCovariance hG d T ∘ₗ
          (piOrthonormalCoords T b).symm.toLinearMap)) :=
  map_gaussianOfForm_eq_multivariateGaussian_formCovariance hQ b

end UnitCovariance

end WilsonLoop

end CoreLean
