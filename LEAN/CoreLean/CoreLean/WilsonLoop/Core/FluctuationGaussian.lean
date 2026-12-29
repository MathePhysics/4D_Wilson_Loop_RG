module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import CoreLean.WilsonLoop.Core.GaussianFormBridge
public import CoreLean.WilsonLoop.ForMathlib.Algebra.GroupWithZero.Units.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.HilbertSchmidt
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Fluctuation fields, the covariance of a form, and its Gaussian measure

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`(iii)) integrates
the functions `B̃` on a finite set `T` of bonds with values in `𝔤` against "the Gaussian probability
measure `μ_C` with the covariance `C`", `C` the inverse of a positive definite quadratic form `Q`
on these functions, inverse with respect to the pairing `⟨B, B'⟩ = Σ_b tr B(b) B'(b)`.  This file
sets up these objects for the functions on any finite type `T` with values in any
finite-dimensional real inner product space `F` (the Core's case is `F = 𝔤`,
`CoreLean.GaugeGroup.LieSpace`, whose inner product is `tr X Y`).

## Main definitions

* `CoreLean.WilsonLoop.fluctPairing T F`: the pairing `⟨B, B'⟩ = Σ_b ⟨B(b), B'(b)⟩` of the
  functions `T → F`, a positive definite symmetric bilinear form, the inner product of
  `PiLp 2 (fun _ ↦ F)` (`fluctPairing_apply_eq_inner`).
* `CoreLean.WilsonLoop.formOperator Q`: the operator `A` of a quadratic form `Q` with respect to
  this pairing, `⟨A B, B'⟩ = Q(B, B')` (the polar form); Mathlib's
  `LinearMap.BilinForm.symmCompOfNondegenerate`.
* `CoreLean.WilsonLoop.formCovariance Q`: its inverse `C = A⁻¹`, the covariance of `Q`
  (`def:unit-form`(iii)); the zero operator when `A` is not invertible.
* `CoreLean.WilsonLoop.blockKernel K b b'`: the kernel `𝒦(b, b') : F →ₗ F` of an operator `K` on
  the functions `T → F`, `(K B)(b) = Σ_{b'} 𝒦(b, b') B(b')` (`blockKernel_sum`).
* `CoreLean.WilsonLoop.IsOrthonormalCoords φ`: linear coordinates `φ : (T → F) ≃ (κ → ℝ)` in
  which the pairing is the dot product.
* `CoreLean.WilsonLoop.piOrthonormalCoords T b`: the linear coordinates
  `T → F ≃ ((_ : T) × ι → ℝ)` given by an orthonormal basis `b` of `F` (Mathlib's `Pi.basis`),
  in which the pairing is the dot product.

## Main statements

* `CoreLean.WilsonLoop.isUnit_formOperator`: the operator of a positive definite form is
  invertible; `formCovariance_eq_symmCompOfNondegenerate`: `C` is the operator of the pairing
  relative to the polar form; `polar_formCovariance`: `Q(C B, B') = ⟨B, B'⟩`.
* `CoreLean.WilsonLoop.formOperator_map`, `formCovariance_map`: the operator and the covariance
  are equivariant under the isometries of the pairing which carry one form to the other.
* `CoreLean.WilsonLoop.norm_blockKernel_le_of_inner_le`: a bound `c` on the entries of a kernel in
  an orthonormal basis of `F` gives `‖𝒦(b, b')‖ ≤ (dim F) c`.
* `CoreLean.WilsonLoop.IsOrthonormalCoords.toMatrix'_comp_symm`,
  `IsOrthonormalCoords.toMatrix'_formCovariance`: in orthonormal coordinates the matrix of `Q` is
  that of its operator, and the matrix of `C` its inverse; `isOrthonormalCoords_repr`: the
  coordinates of an orthonormal basis of `PiLp 2 (fun _ : T ↦ F)` are orthonormal;
  `IsOrthonormalCoords.map_gaussianOfForm` and its case
  `map_gaussianOfForm_eq_multivariateGaussian_formCovariance`: **`μ_Q` is the Gaussian measure
  with the covariance `C`**: in orthonormal coordinates it is `multivariateGaussian 0 Ĉ`, `Ĉ` the
  matrix of `C` in these coordinates.

## Implementation notes

* **The functions `T → F`** carry the supremum norm and the product of the Lebesgue measures of
  `F`, as the integration variables of `thm:fluctuation-coordinates` do
  (`CoreLean.WilsonLoop.integral_smul_eq_integral_fluctCoord`); the Euclidean structure of the Core
  is the separate bilinear form `fluctPairing`.  The Gaussian measure `μ_Q` is
  `ProbabilityTheory.gaussianOfForm Q`; it does not depend on the normalisation of the Lebesgue
  measure.
* **Quadratic forms.**  The Core's forms are quadratic forms `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩`; their
  operators are taken of the polar form `QuadraticMap.associated`, which is symmetric, so that
  `C` is symmetric too.  For the complex bilinear forms of the Landau operators the same Mathlib
  construction applies (`LinearMap.BilinForm.isUnit_symmCompOfNondegenerate` holds over any
  field).
* **Restriction to a subset of the bonds.**  The Core's covariance in `Λ` is that of the form
  restricted to the functions on `𝖻^*(Λ) ⊆ 𝖻^*(𝒪)`: `Q.comp (Function.ExtendByZero.linearMap ℝ F f)`
  for the inclusion `f`, positive definite with `Q`
  (`QuadraticMap.PosDef.comp_of_injective` and `Function.extend_injective`).
* **Junk value.**  `formCovariance Q` is `Ring.inverse` of the operator, zero when the operator is
  not invertible; `gaussianOfForm Q` is the zero measure when `e^{-Q/2}` is not integrable.  The
  Core defines `C` and `μ_C` only for positive definite `Q`, and the statements here assume it.

## References

* Core, `def:group`(ii), `def:unit-form`(iii), `thm:unit-lattice`(ii) (the kernels).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable (T : Type*) [Fintype T] (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### The pairing -/

/-- **The pairing of fluctuation fields** `⟨B, B'⟩ = Σ_b ⟨B(b), B'(b)⟩` (Core, `def:group`(ii) and
the pairing of the proof of `thm:unit-lattice`(ii)–(iv), `Σ_b tr B(b) B'(b)` for `F = 𝔤`). -/
def fluctPairing : LinearMap.BilinForm ℝ (T → F) :=
  ∑ b : T, (innerₗ F).compl₁₂ (LinearMap.proj b) (LinearMap.proj b)

variable {T F}

@[simp]
theorem fluctPairing_apply (B B' : T → F) : fluctPairing T F B B' = ∑ b, ⟪B b, B' b⟫ := by
  simp [fluctPairing]

/-- The pairing is the inner product of `PiLp 2 (fun _ ↦ F)`. -/
theorem fluctPairing_apply_eq_inner (B B' : T → F) :
    fluctPairing T F B B' = ⟪WithLp.toLp 2 B, WithLp.toLp 2 B'⟫ := by
  simp [PiLp.inner_apply]

theorem fluctPairing_comm (B B' : T → F) : fluctPairing T F B B' = fluctPairing T F B' B := by
  simp only [fluctPairing_apply, real_inner_comm]

/-- The pairing of a field with itself is the sum of the squares of the norms of its values. -/
theorem fluctPairing_self_eq_sum_norm_sq (B : T → F) : fluctPairing T F B B = ∑ b, ‖B b‖ ^ 2 := by
  simp only [fluctPairing_apply, real_inner_self_eq_norm_sq]

theorem fluctPairing_self_pos {B : T → F} (hB : B ≠ 0) : 0 < fluctPairing T F B B := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hB
  rw [fluctPairing_apply]
  exact Finset.sum_pos' (fun b _ ↦ real_inner_self_nonneg)
    ⟨b, Finset.mem_univ _, real_inner_self_pos.2 hb⟩

theorem fluctPairing_nondegenerate : (fluctPairing T F).Nondegenerate := by
  refine ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩ <;> by_contra h <;>
    exact (fluctPairing_self_pos h).ne' (hB B)

/-! ### The operator and the covariance of a form -/

variable [FiniteDimensional ℝ F]

/-- **The operator of a quadratic form** `Q` on the functions `T → F` with respect to the pairing
`fluctPairing`: `⟨A B, B'⟩ = Q(B, B')`, `Q(·, ·)` the polar form (`fluctPairing_formOperator`). -/
def formOperator (Q : QuadraticForm ℝ (T → F)) : Module.End ℝ (T → F) :=
  LinearMap.BilinForm.symmCompOfNondegenerate (QuadraticMap.associated Q) (fluctPairing T F)
    fluctPairing_nondegenerate

theorem fluctPairing_formOperator (Q : QuadraticForm ℝ (T → F)) (B B' : T → F) :
    fluctPairing T F (formOperator Q B) B' = QuadraticMap.associated Q B B' :=
  LinearMap.BilinForm.symmCompOfNondegenerate_left_apply _ _ _ _

theorem fluctPairing_formOperator_self (Q : QuadraticForm ℝ (T → F)) (B : T → F) :
    fluctPairing T F (formOperator Q B) B = Q B := by
  rw [fluctPairing_formOperator, QuadraticMap.associated_eq_self_apply]

/-- **The covariance of a quadratic form** (Core, `def:unit-form`(iii)): the inverse `C` of its
operator with respect to `fluctPairing`, which exists when `Q` is positive definite
(`isUnit_formOperator`).  It is the zero operator otherwise. -/
def formCovariance (Q : QuadraticForm ℝ (T → F)) : Module.End ℝ (T → F) :=
  Ring.inverse (formOperator Q)

/-- The operator of a positive definite form is invertible. -/
theorem isUnit_formOperator {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) :
    IsUnit (formOperator Q) :=
  LinearMap.BilinForm.isUnit_symmCompOfNondegenerate hQ.nondegenerate_associated _

/-- **The covariance is the operator of the pairing relative to the form**:
`Q(C B, B') = ⟨B, B'⟩` characterises it. -/
theorem formCovariance_eq_symmCompOfNondegenerate {Q : QuadraticForm ℝ (T → F)}
    (hQ : Q.PosDef) :
    formCovariance Q = LinearMap.BilinForm.symmCompOfNondegenerate (fluctPairing T F)
      (QuadraticMap.associated Q) hQ.nondegenerate_associated :=
  LinearMap.BilinForm.ringInverse_symmCompOfNondegenerate _ _

theorem formCovariance_formOperator {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) :
    formCovariance Q * formOperator Q = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_formOperator hQ)

theorem formOperator_formCovariance {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) :
    formOperator Q * formCovariance Q = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_formOperator hQ)

theorem formCovariance_formOperator_apply {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef)
    (B : T → F) : formCovariance Q (formOperator Q B) = B :=
  LinearMap.congr_fun (formCovariance_formOperator hQ) B

theorem formOperator_formCovariance_apply {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef)
    (B : T → F) : formOperator Q (formCovariance Q B) = B :=
  LinearMap.congr_fun (formOperator_formCovariance hQ) B

/-- **`C` is the inverse of the form**: `Q(C B, B') = ⟨B, B'⟩`. -/
theorem polar_formCovariance {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) (B B' : T → F) :
    QuadraticMap.associated Q (formCovariance Q B) B' = fluctPairing T F B B' := by
  rw [formCovariance_eq_symmCompOfNondegenerate hQ,
    LinearMap.BilinForm.symmCompOfNondegenerate_left_apply]

/-! ### Equivariance of the operator and of the covariance -/

section Map

variable {Q Q' : QuadraticForm ℝ (T → F)} (e : (T → F) ≃ₗ[ℝ] (T → F))

/-- **The operator of a form is equivariant under the isometries of the pairing**: if a linear
equivalence `e` of the functions `T → F` preserves `fluctPairing` and carries `Q` to `Q'`
(`Q' (e B) = Q B`), then the operators intertwine, `A_{Q'} (e B) = e (A_Q B)`. -/
theorem formOperator_map (he : ∀ B B', fluctPairing T F (e B) (e B') = fluctPairing T F B B')
    (hQ : ∀ B, Q' (e B) = Q B) (B : T → F) : formOperator Q' (e B) = e (formOperator Q B) :=
  LinearMap.BilinForm.symmCompOfNondegenerate_map _ e he (fun B B' ↦ by
    rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, ← map_add, hQ, hQ, hQ]) B

/-- **The covariance of a form is equivariant under the isometries of the pairing**: under the
hypotheses of `formOperator_map`, `C_{Q'} (e B) = e (C_Q B)`; no positivity is needed (the junk
values `0` correspond). -/
theorem formCovariance_map (he : ∀ B B', fluctPairing T F (e B) (e B') = fluctPairing T F B B')
    (hQ : ∀ B, Q' (e B) = Q B) (B : T → F) : formCovariance Q' (e B) = e (formCovariance Q B) := by
  set u := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  have hA : formOperator Q' = ↑u * formOperator Q * ↑u⁻¹ := by
    ext B
    rw [← LinearMap.GeneralLinearGroup.ofLinearEquiv_inv]
    simp only [mul_apply_eq_comp, u, LinearMap.GeneralLinearGroup.coe_ofLinearEquiv]
    rw [← formOperator_map e he hQ]
    exact congrFun (congrArg _ (e.apply_symm_apply B).symm) _
  rw [formCovariance, hA, Ring.inverse_units_conj]
  simp [u, formCovariance, ← LinearMap.GeneralLinearGroup.ofLinearEquiv_inv]

end Map

/-! ### Kernels -/

section Kernel

variable [DecidableEq T]

omit [FiniteDimensional ℝ F]

/-- **The kernel of an operator** on the functions `T → F`: `𝒦(b, b') X = (K δ_{b'} X)(b)`, so
that `(K B)(b) = Σ_{b'} 𝒦(b, b') B(b')` (`blockKernel_sum`); the kernels of
`thm:unit-lattice`(ii). -/
def blockKernel (K : Module.End ℝ (T → F)) (b b' : T) : F →ₗ[ℝ] F :=
  LinearMap.proj b ∘ₗ K ∘ₗ LinearMap.single ℝ (fun _ ↦ F) b'

omit [Fintype T] in
@[simp]
theorem blockKernel_apply (K : Module.End ℝ (T → F)) (b b' : T) (X : F) :
    blockKernel K b b' X = K (Pi.single b' X) b :=
  rfl

theorem blockKernel_sum (K : Module.End ℝ (T → F)) (B : T → F) (b : T) :
    K B b = ∑ b', blockKernel K b b' (B b') := by
  conv_lhs => rw [← Finset.univ_sum_single B]
  simp [map_sum]

omit [Fintype T] in
/-- **A bound on the entries of a kernel bounds its norm** (`thm:unit-lattice`(ii)): if the
entries `⟨e_i, 𝒦(b, b') e_j⟩` of the kernel in an orthonormal basis `e` of `F` are at most `c` in
absolute value, then `‖𝒦(b, b')‖ ≤ (dim F) c`
(`OrthonormalBasis.opNorm_le_of_norm_inner_le`). -/
theorem norm_blockKernel_le_of_inner_le [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ F) (K : Module.End ℝ (T → F)) (b b' : T) {c : ℝ}
    (h : ∀ i j, |⟪e i, blockKernel K b b' (e j)⟫| ≤ c) :
    ‖(blockKernel K b b').toContinuousLinearMap‖ ≤ Module.finrank ℝ F * c := by
  have := e.opNorm_le_of_norm_inner_le e (blockKernel K b b').toContinuousLinearMap
    fun i j ↦ (Real.norm_eq_abs _).trans_le (h i j)
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg _), ← Module.finrank_eq_card_basis e.toBasis] at this

end Kernel

/-! ### Orthonormal coordinates and the Gaussian measure -/

section Coordinates

/-! ### Orthonormal coordinates -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [FiniteDimensional ℝ F] in
/-- **Orthonormal coordinates** of the functions `T → F`: a linear equivalence
`φ : (T → F) ≃ (κ → ℝ)` in which the pairing `fluctPairing` is the dot product.  The coordinates
of an orthonormal basis of `F` (`piOrthonormalCoords`) are such, and so are their
reindexings (`IsOrthonormalCoords.trans_funCongrLeft`); in general they are the coordinates of an
orthonormal basis of `PiLp 2 (fun _ : T ↦ F)` (`isOrthonormalCoords_repr`). -/
def IsOrthonormalCoords (φ : (T → F) ≃ₗ[ℝ] (κ → ℝ)) : Prop :=
  ∀ B B', fluctPairing T F B B' = φ B ⬝ᵥ φ B'

omit [FiniteDimensional ℝ F] in
/-- A reindexing of orthonormal coordinates is orthonormal. -/
theorem IsOrthonormalCoords.trans_funCongrLeft {κ' : Type*} [Fintype κ']
    {φ : (T → F) ≃ₗ[ℝ] (κ → ℝ)} (hφ : IsOrthonormalCoords φ) (e : κ' ≃ κ) :
    IsOrthonormalCoords (φ.trans (LinearEquiv.funCongrLeft ℝ ℝ e)) := by
  intro B B'
  rw [hφ B B', dotProduct, dotProduct, ← e.sum_comp]
  rfl

variable [DecidableEq κ] {φ : (T → F) ≃ₗ[ℝ] (κ → ℝ)}

/-- **The matrix of a form in orthonormal coordinates is the matrix of its operator.** -/
theorem IsOrthonormalCoords.toMatrix'_comp_symm (hφ : IsOrthonormalCoords φ)
    (Q : QuadraticForm ℝ (T → F)) :
    QuadraticForm.toMatrix' (Q.comp φ.symm.toLinearMap) =
      LinearMap.toMatrix' (φ.toLinearMap ∘ₗ formOperator Q ∘ₗ φ.symm.toLinearMap) := by
  ext p q
  rw [QuadraticForm.toMatrix', QuadraticMap.associated_comp, LinearMap.toMatrix₂'_apply,
    LinearMap.toMatrix'_apply, LinearMap.compl₁₂_apply, QuadraticMap.associated_isSymm ℝ Q,
    ← fluctPairing_formOperator, hφ]
  simp [dotProduct_single]

/-- **The matrix of the covariance in orthonormal coordinates is the inverse of the matrix of the
form**, for every form: both sides are `Ring.inverse` of the matrix of the operator (zero where
it is not invertible). -/
theorem IsOrthonormalCoords.toMatrix'_formCovariance (hφ : IsOrthonormalCoords φ)
    (Q : QuadraticForm ℝ (T → F)) :
    LinearMap.toMatrix' (φ.toLinearMap ∘ₗ formCovariance Q ∘ₗ φ.symm.toLinearMap) =
      (QuadraticForm.toMatrix' (Q.comp φ.symm.toLinearMap))⁻¹ := by
  rw [hφ.toMatrix'_comp_symm, Matrix.nonsing_inv_eq_ringInverse, formCovariance]
  exact map_ringInverse (φ.conjRingEquiv.trans LinearMap.toMatrixAlgEquiv'.toRingEquiv) _

/-- **`μ_C` is the Gaussian measure of the covariance `C`** (Core, `def:unit-form`(iii)): for a
positive definite form `Q` and orthonormal coordinates `φ`, the image of `μ_Q = gaussianOfForm Q`
in the coordinates is `multivariateGaussian 0 Ĉ`, `Ĉ` the matrix of `C = formCovariance Q` in
these coordinates. -/
theorem IsOrthonormalCoords.map_gaussianOfForm [MeasurableSpace F] [BorelSpace F]
    (hφ : IsOrthonormalCoords φ) {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) :
    (gaussianOfForm Q).map (fun B ↦ WithLp.toLp 2 (φ B)) =
      multivariateGaussian 0
        (LinearMap.toMatrix' (φ.toLinearMap ∘ₗ formCovariance Q ∘ₗ φ.symm.toLinearMap)) := by
  rw [hφ.toMatrix'_formCovariance Q]
  exact map_gaussianOfForm_eq_multivariateGaussian hQ φ.toContinuousLinearEquiv

omit [FiniteDimensional ℝ F] [DecidableEq κ] in
/-- **The coordinates of an orthonormal basis of `PiLp 2 (fun _ : T ↦ F)` are orthonormal**: the
`repr` of the basis, read on `T → F` and with values in `κ → ℝ` (`WithLp` stripped on both
sides). -/
theorem isOrthonormalCoords_repr (b : OrthonormalBasis κ ℝ (PiLp 2 fun _ : T ↦ F)) :
    IsOrthonormalCoords (((WithLp.linearEquiv 2 ℝ (T → F)).symm.trans
      b.repr.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ (κ → ℝ))) := by
  intro B B'
  rw [fluctPairing_apply_eq_inner, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  rfl

/-! ### The coordinates of an orthonormal basis -/

variable (T) in
/-- **The coordinates of the functions `T → F`** in an orthonormal basis `b` of `F`:
`B ↦ (⟨t, i⟩ ↦ ⟨b_i, B(t)⟩)`, the coordinates of the product basis (`Pi.basis`).  They are the
coordinates of Mathlib's orthonormal basis `Pi.orthonormalBasis fun _ ↦ b` of
`PiLp 2 (fun _ : T ↦ F)`, with `WithLp` stripped (`piOrthonormalCoords_apply_eq_repr`). -/
def piOrthonormalCoords (b : OrthonormalBasis ι ℝ F) : (T → F) ≃ₗ[ℝ] ((_ : T) × ι → ℝ) :=
  (Pi.basis fun _ : T ↦ b.toBasis).equivFun

omit [FiniteDimensional ℝ F] in
@[simp]
theorem piOrthonormalCoords_apply (b : OrthonormalBasis ι ℝ F) (B : T → F) (p : (_ : T) × ι) :
    piOrthonormalCoords T b B p = b.repr (B p.1) p.2 := by
  simp [piOrthonormalCoords]

omit [FiniteDimensional ℝ F] in
/-- `piOrthonormalCoords` is the `repr` of `Pi.orthonormalBasis fun _ ↦ b`, with `WithLp`
stripped. -/
theorem piOrthonormalCoords_apply_eq_repr (b : OrthonormalBasis ι ℝ F) (B : T → F) :
    piOrthonormalCoords T b B =
      WithLp.ofLp ((Pi.orthonormalBasis fun _ : T ↦ b).repr (WithLp.toLp 2 B)) := by
  funext p
  rw [piOrthonormalCoords_apply]
  rfl

omit [FiniteDimensional ℝ F] in
/-- In orthonormal coordinates the pairing is the dot product. -/
theorem fluctPairing_eq_dotProduct (b : OrthonormalBasis ι ℝ F) (B B' : T → F) :
    fluctPairing T F B B' = piOrthonormalCoords T b B ⬝ᵥ piOrthonormalCoords T b B' := by
  simp only [fluctPairing_apply, dotProduct, piOrthonormalCoords_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  simp [mul_comm]

omit [FiniteDimensional ℝ F] in
/-- The coordinates of an orthonormal basis are orthonormal coordinates. -/
theorem isOrthonormalCoords_piOrthonormalCoords (b : OrthonormalBasis ι ℝ F) :
    IsOrthonormalCoords (piOrthonormalCoords T b) :=
  fluctPairing_eq_dotProduct b

variable [DecidableEq ι] [DecidableEq T]

/-- The matrix of a form in orthonormal coordinates is the matrix of its operator. -/
theorem toMatrix'_comp_piOrthonormalCoords_symm (b : OrthonormalBasis ι ℝ F)
    (Q : QuadraticForm ℝ (T → F)) :
    QuadraticForm.toMatrix' (Q.comp (piOrthonormalCoords T b).symm.toLinearMap) =
      LinearMap.toMatrix' ((piOrthonormalCoords T b).toLinearMap ∘ₗ formOperator Q ∘ₗ
        (piOrthonormalCoords T b).symm.toLinearMap) :=
  (isOrthonormalCoords_piOrthonormalCoords b).toMatrix'_comp_symm Q

/-- **`μ_C` is the Gaussian measure of the covariance `C`** (Core, `def:unit-form`(iii)): for a
positive definite form `Q` and an orthonormal basis of `F`, the image of `μ_Q = gaussianOfForm Q`
in the coordinates of the basis is `multivariateGaussian 0 Ĉ`, `Ĉ` the matrix of
`C = formCovariance Q` in these coordinates. -/
theorem map_gaussianOfForm_eq_multivariateGaussian_formCovariance [MeasurableSpace F]
    [BorelSpace F] {Q : QuadraticForm ℝ (T → F)} (hQ : Q.PosDef) (b : OrthonormalBasis ι ℝ F) :
    (gaussianOfForm Q).map (fun B ↦ WithLp.toLp 2 (piOrthonormalCoords T b B)) =
      multivariateGaussian 0 (LinearMap.toMatrix' ((piOrthonormalCoords T b).toLinearMap ∘ₗ
        formCovariance Q ∘ₗ (piOrthonormalCoords T b).symm.toLinearMap)) :=
  (isOrthonormalCoords_piOrthonormalCoords b).map_gaussianOfForm hQ

end Coordinates

end CoreLean.WilsonLoop
