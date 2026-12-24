module

public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Splitting
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

@[expose] public section

/-!
# The Gaussian weight of a step: the inner field, its mean and the outer form

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`) integrates the
fluctuation field `A` on the bonds of `𝖻^*(Λ_{n+1})` (the *inner* field) and keeps the field on the
other bonds of `𝖻^*(Ω_{n+1})` (the *outer* field) as a variable of the new term.  The Gaussian
weight `exp(-½⟨A, Γ A⟩)`, `Γ = C^*Δ^{(n)}C`, is split by completing the square
(`lem:gaussian-splitting`): with `C^in` the inverse of the restriction of `Γ` to the functions
supported in `𝖡^in = 𝖻^*(Λ_{n+1})` and `a = C^in Γ A^out`,

`⟨A, Γ A⟩ = ⟨A^in + a, Γ (A^in + a)⟩ + ⟨A^out, (Γ - Γ C^in Γ) A^out⟩`  (`eq:gaussian-splitting`),

and `∫ exp(-½⟨A, ΓA⟩) dA^in = det(2π C^in)^{1/2} exp(-½⟨A^out, (Γ - Γ C^in Γ) A^out⟩)`.  The first
term is the Gaussian weight of the inner integral (`def:inner-integral`, `eq:inner-integral`), the
second the weight of the outer field in the operation of the step (`eq:step-operation`).

This file states the splitting for a quadratic form `Q` on the functions `T → F` on a finite set
and the functions on a subset, extended by zero, through the Schur complement of `Q`
(`QuadraticForm.schurShift`, `QuadraticForm.schurComplement`), identifies the shift with the
Core's `a = C^in Γ A^out` and the Schur complement with `⟨A, (Γ - Γ C^in Γ) A⟩`, and takes it to
the form of the unit lattice, where `C^in` is the covariance `C^{(n)}(Λ)` of `def:unit-form`(iii).

## Main definitions

* `CoreLean.WilsonLoop.bondInclusion hT`, `CoreLean.WilsonLoop.extendFluct hT`: the inclusion of
  the bonds of `T' ⊆ T`, and the functions on `T'`, extended by zero to `T`, with
  `extendFluct_apply_of_mem` and `extendFluct_apply_of_notMem`.
* `CoreLean.WilsonLoop.unitInnerMean hG d hT`: the mean `a = C^{(n)}(T') Γ_T A` of the inner field;
  `CoreLean.WilsonLoop.unitOuterForm hG d hT`: the form `⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩` of the
  outer field, for the form of the unit lattice on `T` and the inner bonds `T' ⊆ T`.

## Main statements

* `CoreLean.WilsonLoop.schurShift_extendByZero_eq_formCovariance`: the shift is `C^in (Γ A)|_{T'}`;
  `CoreLean.WilsonLoop.schurComplement_extendByZero_apply`: the Schur complement is
  `⟨A, ΓA⟩ - ⟨(ΓA)|_{T'}, C^in (ΓA)|_{T'}⟩`.
* `CoreLean.WilsonLoop.lieQuadForm_comp_extendFluct`,
  `CoreLean.WilsonLoop.unitRealForm_comp_extendFluct`: the form of the unit lattice on `T'` is the
  restriction of the form on `T`, so that its covariance is the `C^in` of the splitting.
* `CoreLean.WilsonLoop.measurePreserving_piOrthonormalCoords`,
  `CoreLean.WilsonLoop.integral_exp_neg_half_eq_div_sqrt_det`: orthonormal coordinates preserve the
  Lebesgue measure, and `∫ e^{-Q/2} = (2π)^{#T dim F / 2} / √(det A)`.
* `CoreLean.WilsonLoop.unitRealForm_extendFluct_add`: **`eq:gaussian-splitting`** at the unit
  lattice, `exp_neg_half_unitRealForm_extendFluct_add`: the splitting of the Gaussian weight,
  `unitInnerMean_eq_unitCovariance`: `a = C^{(n)}(T') Γ A`,
  `integral_smul_exp_neg_half_unitRealForm_extendFluct_add`: the weighted integral over the inner
  field, and `integral_exp_neg_half_unitRealForm_extendFluct_add(_eq)`: the integral over the inner
  field, with the constant `det(2π C^{(n)}(T'))^{1/2}`.

## Implementation notes

* The inner and outer fields are not separated: the outer form is a quadratic form on all the
  functions on `T` which does not see the functions on `T'` (`unitOuterForm_extendFluct_add`), so
  that it is a form of the outer field; the mean is a linear function of the whole field, equal to
  `C^in Γ A^out` at an outer field `A^out` (one supported off `T'`).
* The positivity of the form on the inner bonds (Core `thm:unit-lattice`(i),
  `unitLattice_positivity`) is a hypothesis; without it the mean and the covariance take their
  junk value `0`.
* The constant of the integral is the Gaussian integral `∫ exp(-½ Q_in)` of the inner form
  (`integral_exp_neg_half_unitRealForm_extendFluct_add`), whose value
  `(2π)^{#T' dim 𝔤 / 2} det(Γ_{T'})^{-1/2} = det(2π C^in)^{1/2}` for the product of the Lebesgue
  measures is `integral_exp_neg_half_eq_div_sqrt_det`
  (`integral_exp_neg_half_unitRealForm_extendFluct_add_eq`).

## References

* Core, `lem:gaussian-splitting`, `def:step-operation`, `def:inner-integral`, `def:unit-form`(iii).
* Upstream's `CoreLean.gaussian_splitting`, `CoreLean.gaussian_splitting_integral` and
  `CoreLean.innerInverse` (`CoreLean/GaussianSplitting.lean`) state `lem:gaussian-splitting` for a
  symmetric matrix on `ι ⊕ κ` in orthonormal coordinates; the bridge from the coordinate-free
  statements here (`ForMathlib/LinearAlgebra/QuadraticForm/SchurComplement.lean`) is owed.
-/

open MeasureTheory QuadraticMap Function

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-! ### The splitting on the functions on a finite set -/

section Fluct

variable {T T' F : Type*} [Fintype T] [Fintype T'] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {f : T' → T}

/-- **The pairing with a function extended by zero**:
`⟨B, ext x⟩_T = ⟨B ∘ f, x⟩_{T'}` for an injective `f`. -/
theorem fluctPairing_extendByZero (hf : Injective f) (B : T → F) (x : T' → F) :
    fluctPairing T F B (ExtendByZero.linearMap ℝ F f x) = fluctPairing T' F (B ∘ f) x := by
  rw [fluctPairing_apply, fluctPairing_apply]
  refine (Fintype.sum_of_injective f hf _ _ (fun b hb ↦ ?_) fun b ↦ ?_).symm
  · rw [ExtendByZero.linearMap_apply, extend_apply' _ _ _ hb, Pi.zero_apply, inner_zero_right]
  · rw [ExtendByZero.linearMap_apply, hf.extend_apply, comp_apply]

variable [FiniteDimensional ℝ F] {Q : QuadraticForm ℝ (T → F)}

/-- **The shift of the splitting is `C^in (Γ A)|_{T'}`** (Core `lem:gaussian-splitting`,
`a = C^in Γ A^out`): for the restriction `Q_in = Q ∘ ext` to the functions on `T'`, extended by
zero along an injective `f`, positive definite, the shift of the Schur complement is the covariance
of `Q_in` applied to the restriction to `T'` of the operator of `Q` at `A`. -/
theorem schurShift_extendByZero_eq_formCovariance (hf : Injective f)
    (hQ : (Q.comp (ExtendByZero.linearMap ℝ F f)).PosDef) (A : T → F) :
    QuadraticForm.schurShift Q (ExtendByZero.linearMap ℝ F f) A =
      formCovariance (Q.comp (ExtendByZero.linearMap ℝ F f)) (formOperator Q A ∘ f) := by
  refine (QuadraticForm.schurShift_eq_iff hQ.nondegenerate_associated _ _).2 fun x ↦ ?_
  rw [polar_formCovariance hQ, ← fluctPairing_extendByZero hf, fluctPairing_formOperator]

/-- **The Schur complement is `⟨A, (Γ - Γ C^in Γ) A⟩`** (Core `lem:gaussian-splitting`):
`S(A) = ⟨A, ΓA⟩ - ⟨(ΓA)|_{T'}, C^in (ΓA)|_{T'}⟩`, with the operator `Γ` of `Q` and the
covariance `C^in` of its restriction to the functions on `T'`. -/
theorem schurComplement_extendByZero_apply (hf : Injective f)
    (hQ : (Q.comp (ExtendByZero.linearMap ℝ F f)).PosDef) (A : T → F) :
    QuadraticForm.schurComplement Q (ExtendByZero.linearMap ℝ F f) A =
      fluctPairing T F (formOperator Q A) A -
        fluctPairing T' F (formOperator Q A ∘ f)
          (formCovariance (Q.comp (ExtendByZero.linearMap ℝ F f)) (formOperator Q A ∘ f)) := by
  set ι := ExtendByZero.linearMap ℝ F f
  set a := QuadraticForm.schurShift Q ι A
  rw [QuadraticForm.schurComplement_apply, ← fluctPairing_formOperator_self Q A]
  congr 1
  calc Q (ι a) = associated (Q.comp ι) a a := (associated_eq_self_apply ℝ (Q.comp ι) a).symm
    _ = associated Q A (ι a) :=
      QuadraticForm.associated_comp_schurShift hQ.nondegenerate_associated A a
    _ = fluctPairing T' F (formOperator Q A ∘ f) a := by
      rw [← fluctPairing_formOperator, fluctPairing_extendByZero hf]
    _ = _ := congrArg _ (schurShift_extendByZero_eq_formCovariance hf hQ A)

/-! ### The Gaussian integral of a form on the functions `T → F` -/

section Lebesgue

open Matrix

variable [MeasurableSpace F] [BorelSpace F]

/-- **Orthonormal coordinates preserve the Lebesgue measure**: the coordinates
`B ↦ (b.repr (B t) i)_{(t, i)}` of an orthonormal basis `b` of `F` carry the product of the
Lebesgue measures of `F` to the Lebesgue measure of `(_ : T) × ι → ℝ`. -/
theorem measurePreserving_piOrthonormalCoords {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ F) : MeasurePreserving (piOrthonormalCoords T b) := by
  have h₁ : MeasurePreserving (fun (B : T → F) t ↦ WithLp.ofLp (b.repr (B t))) :=
    measurePreserving_pi _ _ fun _ ↦ (PiLp.volume_preserving_ofLp ι).comp b.measurePreserving_repr
  convert (measurePreserving_piCurry fun (_ : T) (_ : ι) ↦ (volume : Measure ℝ)).symm.comp h₁
    using 1
  funext B
  funext p
  rw [piOrthonormalCoords_apply]
  rfl

/-- **The Gaussian integral of a positive definite form** on the functions `T → F`, for the product
of the Lebesgue measures: `∫ e^{-Q(B)/2} dB = (2π)^{#T dim F / 2} / √(det A)`, `A` the operator of
`Q` with respect to the pairing (`formOperator`); `det(2π C)^{1/2}` for the covariance
`C = A⁻¹`. -/
theorem integral_exp_neg_half_eq_div_sqrt_det
    {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) :
    ∫ B : T → F, Real.exp (-Q B / 2) =
      (2 * Real.pi) ^ ((Fintype.card T * Module.finrank ℝ F : ℕ) / 2 : ℝ) /
        √(LinearMap.det (formOperator Q)) := by
  classical
  set b := stdOrthonormalBasis ℝ F
  set φ := piOrthonormalCoords T b
  have he : MeasurableEmbedding φ :=
    φ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hM := QuadraticForm.posDef_toMatrix' (hQ.comp_of_injective φ.symm.injective)
  have hdet : (QuadraticForm.toMatrix' (Q.comp φ.symm.toLinearMap)).det =
      LinearMap.det (formOperator Q) := by
    rw [toMatrix'_comp_piOrthonormalCoords_symm, LinearMap.det_toMatrix', LinearMap.det_conj]
  have hcard : Fintype.card ((_ : T) × Fin (Module.finrank ℝ F)) =
      Fintype.card T * Module.finrank ℝ F := by
    simp [Fintype.card_sigma]
  calc ∫ B : T → F, Real.exp (-Q B / 2)
      = ∫ y, Real.exp (-Q (φ.symm y) / 2) := by
        rw [← (measurePreserving_piOrthonormalCoords b).integral_comp he]
        simp only [φ, LinearEquiv.symm_apply_apply]
    _ = ∫ y, Real.exp (-(y ⬝ᵥ QuadraticForm.toMatrix' (Q.comp φ.symm.toLinearMap) *ᵥ y) / 2) := by
        simp_rw [← QuadraticForm.apply_eq_dotProduct_toMatrix']
        rfl
    _ = _ := by
        rw [hM.integral_exp_neg_dotProduct_mulVec_div_two, hdet, hcard]

end Lebesgue

end Fluct

/-! ### The splitting of the form of the unit lattice -/

section ExtendFluct

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}
  {T T' : Finset (Fin 4 × Site n)}

/-- **The inclusion of the bonds of `T' ⊆ T`**, as a map of the subtypes. -/
abbrev bondInclusion (hT : T' ⊆ T) : T' → T :=
  Subtype.map id fun _ hb ↦ hT hb

theorem injective_bondInclusion (hT : T' ⊆ T) : Injective (bondInclusion hT) :=
  Subtype.map_injective _ injective_id

variable (hG) in
/-- **The functions on the bonds of `T' ⊆ T` with values in `𝔤`, extended by zero to `T`**
(Mathlib's `Function.ExtendByZero.linearMap` along `bondInclusion`); for `T' = 𝖻^*(Λ_{n+1})` and
`T = 𝖻^*(Ω_{n+1})` the inner fields of a step among all its fluctuation fields. -/
abbrev extendFluct (hT : T' ⊆ T) : (T' → LieSpace hG) →ₗ[ℝ] (T → LieSpace hG) :=
  ExtendByZero.linearMap ℝ (LieSpace hG) (bondInclusion hT)

/-- The extension by zero of a function on `T' ⊆ T`, at a bond of `T'`, is the function there. -/
@[simp]
theorem extendFluct_apply_of_mem (hT : T' ⊆ T) (B : T' → LieSpace hG) {b : T} (hb : b.1 ∈ T') :
    extendFluct hG hT B b = B ⟨b.1, hb⟩ := by
  rw [ExtendByZero.linearMap_apply]
  exact (injective_bondInclusion hT).extend_apply B 0 ⟨b.1, hb⟩

/-- The extension by zero of a function on `T' ⊆ T` vanishes off `T'`. -/
@[simp]
theorem extendFluct_apply_of_notMem (hT : T' ⊆ T) (B : T' → LieSpace hG) {b : T}
    (hb : b.1 ∉ T') : extendFluct hG hT B b = 0 := by
  rw [ExtendByZero.linearMap_apply]
  exact extend_apply' _ _ _ fun ⟨b', hb'⟩ ↦ hb (congrArg Subtype.val hb' ▸ b'.2)

/-- **Extending by zero commutes with the forms**: the form of a function on `T'` is that of its
extension by zero to `T ⊇ T'`. -/
theorem lieForm_extendFluct (hT : T' ⊆ T) (B : T' → LieSpace hG) :
    lieForm hG T (extendFluct hG hT B) = lieForm hG T' B := by
  funext μ x
  by_cases h' : (μ, x) ∈ T'
  · rw [lieForm_apply_of_mem _ (hT h'), lieForm_apply_of_mem _ h',
      extendFluct_apply_of_mem hT B (b := ⟨(μ, x), hT h'⟩) h']
  · by_cases h : (μ, x) ∈ T
    · rw [lieForm_apply_of_mem _ h, lieForm_apply_of_notMem _ h',
        extendFluct_apply_of_notMem hT B (b := ⟨(μ, x), h⟩) h', map_zero]
    · rw [lieForm_apply_of_notMem _ h, lieForm_apply_of_notMem _ h']

/-- **The quadratic form of a bilinear form on `T'` is the restriction of the form on `T ⊇ T'`**:
`Re β(P B̃, P B̃)` reads the function `B̃` extended by zero. -/
theorem lieQuadForm_comp_extendFluct (β : LinearMap.BilinForm ℂ (Form1 N n))
    (P : Form1 N n →ₗ[ℂ] Form1 N n) (hT : T' ⊆ T) :
    (lieQuadForm hG β P T).comp (extendFluct hG hT) = lieQuadForm hG β P T' := by
  ext B
  rw [QuadraticMap.comp_apply, lieQuadForm_apply, lieQuadForm_apply, lieForm_extendFluct]

end ExtendFluct

/-! ### The splitting of the form of the unit lattice -/

section UnitForm

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
variable [NeZero N] {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)
  {T T' : Finset (Fin 4 × Site (L * m))}

/-- **The form of the unit lattice on `T'` is the restriction of the form on `T ⊇ T'`**
(Core, `def:unit-form`(iii)): `⟨C B̃, Δ^{(n)} C B̃⟩` reads the function `B̃` extended by zero. -/
theorem unitRealForm_comp_extendFluct (hT : T' ⊆ T) :
    (unitRealForm hG d T).comp (extendFluct hG hT) = unitRealForm hG d T' :=
  lieQuadForm_comp_extendFluct _ _ hT

variable (hG) in
/-- **The mean of the inner field** (Core `lem:gaussian-splitting`, `def:inner-integral`): the
linear map `A ↦ a = C^{(n)}(T') Γ_T A` of the fluctuation fields on `T` to the functions on the
inner bonds `T' ⊆ T` (`unitInnerMean_eq_unitCovariance`), the shift of the Schur complement of
the form of the unit lattice on `T` along the extension by zero.  For `T = 𝖻^*(Ω_{n+1})`,
`T' = 𝖻^*(Λ_{n+1})` and an outer field `A^out`, the inner field `A^in` of a step is centred at
`-a`. -/
def unitInnerMean (hT : T' ⊆ T) : (T → LieSpace hG) →ₗ[ℝ] (T' → LieSpace hG) :=
  QuadraticForm.schurShift (unitRealForm hG d T) (extendFluct hG hT)

variable (hG) in
/-- **The form of the outer field** (Core `lem:gaussian-splitting`, `eq:step-operation`):
`A ↦ ⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩` (`unitOuterForm_apply`), the Schur complement of the form of
the unit lattice on `T` along the extension by zero from the inner bonds `T' ⊆ T`.  It does not
see the inner field (`unitOuterForm_extendFluct_add`); for `T = 𝖻^*(Ω_{n+1})`,
`T' = 𝖻^*(Λ_{n+1})` it is the form of the Gaussian weight of the operation of a step. -/
def unitOuterForm (hT : T' ⊆ T) : QuadraticForm ℝ (T → LieSpace hG) :=
  QuadraticForm.schurComplement (unitRealForm hG d T) (extendFluct hG hT)

variable {d}

/-- **The mean of the inner field is `a = C^{(n)}(T') Γ A`** (Core `lem:gaussian-splitting`),
for a form positive definite on the inner bonds (`thm:unit-lattice`(i)). -/
theorem unitInnerMean_eq_unitCovariance (hT : T' ⊆ T) (hQ : (unitRealForm hG d T').PosDef)
    (A : T → LieSpace hG) :
    unitInnerMean hG d hT A =
      unitCovariance hG d T' (unitGamma hG d T A ∘ bondInclusion hT) := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ
  rw [unitInnerMean, schurShift_extendByZero_eq_formCovariance
    (injective_bondInclusion hT) hQ, unitCovariance, unitRealForm_comp_extendFluct d hT,
    unitGamma]

/-- **The form of the outer field is `⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩`** (Core
`lem:gaussian-splitting`), for a form positive definite on the inner bonds. -/
theorem unitOuterForm_apply (hT : T' ⊆ T) (hQ : (unitRealForm hG d T').PosDef)
    (A : T → LieSpace hG) :
    unitOuterForm hG d hT A =
      fluctPairing T _ (unitGamma hG d T A) A -
        fluctPairing T' _ (unitGamma hG d T A ∘ bondInclusion hT)
          (unitCovariance hG d T' (unitGamma hG d T A ∘ bondInclusion hT)) := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ
  rw [unitOuterForm, schurComplement_extendByZero_apply (injective_bondInclusion hT) hQ,
    unitCovariance, unitRealForm_comp_extendFluct d hT, unitGamma]

/-- **The splitting of the Gaussian weight of a step** (Core `lem:gaussian-splitting`,
`eq:gaussian-splitting`): for an inner field `A^in` on `T'` and a field `A` on `T`,
`⟨A^in + A, Γ (A^in + A)⟩ = ⟨A^in + a, Γ_{T'} (A^in + a)⟩ + ⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩`, with
the mean `a = C^{(n)}(T') Γ A` (`unitInnerMean`), for a form positive definite on `T'`. -/
theorem unitRealForm_extendFluct_add (hT : T' ⊆ T) (hQ : (unitRealForm hG d T').PosDef)
    (Ain : T' → LieSpace hG) (A : T → LieSpace hG) :
    unitRealForm hG d T (extendFluct hG hT Ain + A) =
      unitRealForm hG d T' (Ain + unitInnerMean hG d hT A) + unitOuterForm hG d hT A := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ ⊢
  exact QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement
    hQ.nondegenerate_associated Ain A

/-- **The form of the outer field does not see the inner field**: `S(A^in + A) = S(A)`. -/
theorem unitOuterForm_extendFluct_add (hT : T' ⊆ T) (hQ : (unitRealForm hG d T').PosDef)
    (Ain : T' → LieSpace hG) (A : T → LieSpace hG) :
    unitOuterForm hG d hT (extendFluct hG hT Ain + A) = unitOuterForm hG d hT A := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ
  exact QuadraticForm.schurComplement_add_left hQ.nondegenerate_associated Ain A

/-- **The splitting of the Gaussian weight of a step** (Core `lem:gaussian-splitting`):
`exp(-½⟨A^in + A, Γ(A^in + A)⟩) = exp(-½⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩)
exp(-½⟨A^in + a, Γ_{T'}(A^in + a)⟩)`, the first factor a function of `A` alone, for a form
positive definite on `T'`. -/
theorem exp_neg_half_unitRealForm_extendFluct_add (hT : T' ⊆ T)
    (hQ : (unitRealForm hG d T').PosDef) (Ain : T' → LieSpace hG) (A : T → LieSpace hG) :
    Real.exp (-unitRealForm hG d T (extendFluct hG hT Ain + A) / 2) =
      Real.exp (-unitOuterForm hG d hT A / 2) *
        Real.exp (-unitRealForm hG d T' (Ain + unitInnerMean hG d hT A) / 2) := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ ⊢
  exact QuadraticForm.exp_neg_half_apply_add hQ.nondegenerate_associated Ain A

/-- **The weighted integral over the inner field** (Core `lem:gaussian-splitting`,
`def:inner-integral`): for every measure `μ` on the functions on `T'`, every function `φ` of the
inner field with values in a real normed space and a form positive definite on `T'`,
`∫ exp(-½⟨A^in + A, Γ(A^in + A)⟩) φ(A^in) dμ = exp(-½⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩)
∫ exp(-½⟨A^in + a, Γ_{T'}(A^in + a)⟩) φ(A^in) dμ`, with the mean `a = C^{(n)}(T') Γ A`. -/
theorem integral_smul_exp_neg_half_unitRealForm_extendFluct_add (hT : T' ⊆ T)
    (hQ : (unitRealForm hG d T').PosDef) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (T' → LieSpace hG)) (φ : (T' → LieSpace hG) → F) (A : T → LieSpace hG) :
    ∫ Ain, Real.exp (-unitRealForm hG d T (extendFluct hG hT Ain + A) / 2) • φ Ain ∂μ =
      Real.exp (-unitOuterForm hG d hT A / 2) •
        ∫ Ain, Real.exp (-unitRealForm hG d T' (Ain + unitInnerMean hG d hT A) / 2) • φ Ain ∂μ := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ ⊢
  exact QuadraticForm.integral_smul_exp_neg_half_apply_add hQ.nondegenerate_associated μ φ A

/-- **The integral over the inner field** (Core `lem:gaussian-splitting`):
`∫ exp(-½⟨A^in + A, Γ(A^in + A)⟩) dA^in = (∫ exp(-½⟨A^in, Γ_{T'} A^in⟩) dA^in)
exp(-½⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩)`, for the Lebesgue measure of the functions on `T'` and a form
positive definite on `T'`; the first factor is `det(2π C^{(n)}(T'))^{1/2}` in orthonormal
coordinates. -/
theorem integral_exp_neg_half_unitRealForm_extendFluct_add (hT : T' ⊆ T)
    (hQ : (unitRealForm hG d T').PosDef) (A : T → LieSpace hG) :
    ∫ Ain : T' → LieSpace hG, Real.exp (-unitRealForm hG d T (extendFluct hG hT Ain + A) / 2) =
      (∫ Ain : T' → LieSpace hG, Real.exp (-unitRealForm hG d T' Ain / 2)) *
        Real.exp (-unitOuterForm hG d hT A / 2) := by
  rw [← unitRealForm_comp_extendFluct d hT] at hQ ⊢
  exact QuadraticForm.integral_exp_neg_half_apply_add hQ.nondegenerate_associated _ A

/-- **The integral over the inner field, with the constant of the Core** (`lem:gaussian-splitting`):
`∫ exp(-½⟨A^in + A, Γ(A^in + A)⟩) dA^in = (2π)^{#T' dim 𝔤 / 2} det(Γ_{T'})^{-1/2}
exp(-½⟨A, (Γ - Γ C^{(n)}(T') Γ) A⟩)`, the constant being `det(2π C^{(n)}(T'))^{1/2}`. -/
theorem integral_exp_neg_half_unitRealForm_extendFluct_add_eq (hT : T' ⊆ T)
    (hQ : (unitRealForm hG d T').PosDef) (A : T → LieSpace hG) :
    ∫ Ain : T' → LieSpace hG, Real.exp (-unitRealForm hG d T (extendFluct hG hT Ain + A) / 2) =
      (2 * Real.pi) ^ ((Fintype.card T' * Module.finrank ℝ (LieSpace hG) : ℕ) / 2 : ℝ) /
        √(LinearMap.det (unitGamma hG d T')) * Real.exp (-unitOuterForm hG d hT A / 2) := by
  rw [integral_exp_neg_half_unitRealForm_extendFluct_add hT hQ,
    integral_exp_neg_half_eq_div_sqrt_det hQ, unitGamma]

end UnitForm

end CoreLean.WilsonLoop
