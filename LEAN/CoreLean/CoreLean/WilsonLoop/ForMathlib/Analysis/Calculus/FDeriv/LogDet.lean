module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Line
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Det
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.SymmBilinear
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly

@[expose] public section

/-!
# The Hessian of `log det` and its bound

Let `A : X → (E →L[ℝ] E)` be a family of operators of a finite-dimensional real normed space `E`,
of class `C²` at `x₀`, with `a = A(x₀)` invertible, and `A₁ = DA(x₀)`, `A₂ = D²A(x₀)`.  The
function `G(x) = log det A(x)` is of class `C²` at `x₀` (`ContDiffAt.log_det`), and its second
derivative is the one-loop form

`D²G(x₀)(x, y) = tr(a⁻¹ A₂(x, y)) - tr(a⁻¹ A₁(x) a⁻¹ A₁(y))`,

a vertex term and a bubble term (`fderiv_fderiv_log_det_apply`; the bilinear form is
`logDetHessian a A₁ A₂`).  As `|tr T| ≤ dim E · ‖T‖` (`ContinuousLinearMap.abs_trace_le`),

`‖D²G(x₀)‖ ≤ dim E · (‖a⁻¹‖ ‖A₂‖ + ‖a⁻¹‖² ‖A₁‖²)`

(`norm_fderiv_fderiv_log_det_le`): the second derivative of `log det` is bounded by the dimension,
the norm of the inverse and those of the first two derivatives of the family only.

## Main definitions

* `logDetHessian a A₁ A₂`: the bilinear form `(x, y) ↦ tr(a⁻¹ A₂(x, y)) - tr(a⁻¹ A₁(x) a⁻¹ A₁(y))`,
  `a⁻¹` being `Ring.inverse a`.

## Main statements

* `ContinuousLinearMap.abs_trace_le`: `|tr T| ≤ dim E · ‖T‖`.
* `norm_logDetHessian_le`: `‖logDetHessian a A₁ A₂‖ ≤ dim E · (‖a⁻¹‖ ‖A₂‖ + ‖a⁻¹‖² ‖A₁‖²)`.
* `ContDiffAt.log_det`: `log det A` is of class `Cⁿ` where `A` is and is invertible.
* `fderiv_fderiv_log_det`: **the Hessian of `log det`**,
  `D²(log det A)(x₀) = logDetHessian a A₁ A₂`.
* `norm_fderiv_fderiv_log_det_le`: **its bound**,
  `‖D²(log det A)(x₀)‖ ≤ dim E · (‖a⁻¹‖ ‖D²A(x₀)‖ + ‖a⁻¹‖² ‖DA(x₀)‖²)`.
* `norm_fderiv_fderiv_log_det_comp_le`: the bound for `log det Φ(B)`, `Φ` continuous linear into
  the operators (the blocks of a family of operators), from
  `ContinuousLinearMap.norm_fderiv_fderiv_comp_left_le`.

## Implementation notes

The Hessian is identified from its values on the diagonal (`ContinuousLinearMap.ext_of_isSymm`):
both sides are symmetric, the second derivative by Schwarz and the bubble term by the cyclicity of
the trace, and on the diagonal the Hessian is the second derivative of `log det` along the curve
`t ↦ A(x₀ + t x)` (`ContDiffAt.fderiv_fderiv_apply_self_eq_deriv_deriv`), which is the
one-variable formula `hasDerivAt_deriv_log_det`.  At `x₀ = 0` the Hessian is the polarisation of
`log det A` (`CoreLean.WilsonLoop.polarisation`).

A Mathlib candidate.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("the second-order coefficient in `t` of
  each quantity of this section"), `S-prop:one-loop-window`, Step 2 ("the block of the cosets
  `ℤp₀` is regular … its polarisation … is at most a constant times this number"),
  `S-prop:top-level` (e).
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:jacobian-factor`(ii): "the
  trace of a linear map … is at most `d` times its norm".
-/

open Filter Module ContinuousLinearMap
open scoped Topology

noncomputable section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`|tr T| ≤ dim E · ‖T‖`** for an operator of a finite-dimensional real normed space
(`LinearMap.abs_trace_le_of_norm_le`). -/
theorem abs_trace_le (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E (T : E →ₗ[ℝ] E)| ≤ finrank ℝ E * ‖T‖ :=
  LinearMap.abs_trace_le_of_norm_le _ T.le_opNorm

end ContinuousLinearMap

section Hessian

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The Hessian of `log det`** at an operator `a`, with first and second derivatives `A₁` and
`A₂` of the family: the bilinear form
`(x, y) ↦ tr(a⁻¹ A₂(x, y)) - tr(a⁻¹ A₁(x) a⁻¹ A₁(y))`, a vertex term and a bubble term, `a⁻¹`
being `Ring.inverse a`.  It is the second derivative of `log det A` at `0` for `a = A(0)`
invertible, `A₁ = DA(0)` and `A₂ = D²A(0)` (`fderiv_fderiv_log_det`). -/
def logDetHessian (a : E →L[ℝ] E) (A₁ : X →L[ℝ] E →L[ℝ] E)
    (A₂ : X →L[ℝ] X →L[ℝ] E →L[ℝ] E) : X →L[ℝ] X →L[ℝ] ℝ :=
  compL ℝ X (E →L[ℝ] E) ℝ (traceL ℝ E ∘L mul ℝ (E →L[ℝ] E) (Ring.inverse a)) ∘L A₂ -
    bilinearComp (compL ℝ (E →L[ℝ] E) (E →L[ℝ] E) ℝ (traceL ℝ E) ∘L mul ℝ (E →L[ℝ] E))
      (mul ℝ (E →L[ℝ] E) (Ring.inverse a) ∘L A₁) (mul ℝ (E →L[ℝ] E) (Ring.inverse a) ∘L A₁)

@[simp]
theorem logDetHessian_apply (a : E →L[ℝ] E) (A₁ : X →L[ℝ] E →L[ℝ] E)
    (A₂ : X →L[ℝ] X →L[ℝ] E →L[ℝ] E) (x y : X) :
    logDetHessian a A₁ A₂ x y =
      LinearMap.trace ℝ E ((Ring.inverse a * A₂ x y : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        LinearMap.trace ℝ E
          ((Ring.inverse a * A₁ x * Ring.inverse a * A₁ y : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  simp [logDetHessian, mul_assoc]

/-- The bubble term is symmetric, by the cyclicity of the trace; so is the Hessian of `log det`
if the second derivative `A₂` is. -/
theorem logDetHessian_comm (a : E →L[ℝ] E) (A₁ : X →L[ℝ] E →L[ℝ] E)
    {A₂ : X →L[ℝ] X →L[ℝ] E →L[ℝ] E} (hA₂ : ∀ x y, A₂ x y = A₂ y x) (x y : X) :
    logDetHessian a A₁ A₂ x y = logDetHessian a A₁ A₂ y x := by
  rw [logDetHessian_apply, logDetHessian_apply, hA₂ x y, mul_assoc (Ring.inverse a * A₁ x),
    mul_assoc (Ring.inverse a * A₁ y), toLinearMap_mul (Ring.inverse a * A₁ x),
    toLinearMap_mul (Ring.inverse a * A₁ y), LinearMap.trace_mul_comm]

/-- **The bound of the Hessian of `log det`**:
`‖logDetHessian a A₁ A₂‖ ≤ dim E · (‖a⁻¹‖ ‖A₂‖ + ‖a⁻¹‖² ‖A₁‖²)`
(`ContinuousLinearMap.abs_trace_le`). -/
theorem norm_logDetHessian_le (a : E →L[ℝ] E) (A₁ : X →L[ℝ] E →L[ℝ] E)
    (A₂ : X →L[ℝ] X →L[ℝ] E →L[ℝ] E) :
    ‖logDetHessian a A₁ A₂‖ ≤
      finrank ℝ E * (‖Ring.inverse a‖ * ‖A₂‖ + ‖Ring.inverse a‖ ^ 2 * ‖A₁‖ ^ 2) := by
  set b := Ring.inverse a
  refine opNorm_le_bound₂ _ (by positivity) fun x y ↦ ?_
  have hP : ‖b * A₂ x y‖ ≤ ‖b‖ * ‖A₂‖ * ‖x‖ * ‖y‖ := by
    calc ‖b * A₂ x y‖ ≤ ‖b‖ * ‖A₂ x y‖ := norm_mul_le _ _
      _ ≤ ‖b‖ * (‖A₂‖ * ‖x‖ * ‖y‖) := by gcongr; exact le_opNorm₂ _ _ _
      _ = _ := by ring
  have hQ : ‖b * A₁ x * b * A₁ y‖ ≤ ‖b‖ ^ 2 * ‖A₁‖ ^ 2 * ‖x‖ * ‖y‖ := by
    calc ‖b * A₁ x * b * A₁ y‖ ≤ ‖b‖ * ‖A₁ x‖ * ‖b‖ * ‖A₁ y‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ‖b‖ * (‖A₁‖ * ‖x‖) * ‖b‖ * (‖A₁‖ * ‖y‖) := by
          gcongr <;> exact le_opNorm _ _
      _ = _ := by ring
  rw [logDetHessian_apply, Real.norm_eq_abs]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ finrank ℝ E * ‖b * A₂ x y‖ + finrank ℝ E * ‖b * A₁ x * b * A₁ y‖ :=
        add_le_add (abs_trace_le _) (abs_trace_le _)
    _ ≤ finrank ℝ E * (‖b‖ * ‖A₂‖ * ‖x‖ * ‖y‖) +
          finrank ℝ E * (‖b‖ ^ 2 * ‖A₁‖ ^ 2 * ‖x‖ * ‖y‖) := by gcongr
    _ = _ := by ring

variable {A : X → E →L[ℝ] E} {x₀ : X}

/-- **`log det A` is of class `Cⁿ`** at `x₀` if `A` is and `A(x₀)` is invertible: the determinant
is analytic (`ContinuousLinearMap.contDiff_det`) and `log` smooth away from `0`. -/
theorem ContDiffAt.log_det {n : WithTop ℕ∞} (hA : ContDiffAt ℝ n A x₀) (hu : IsUnit (A x₀)) :
    ContDiffAt ℝ n (fun x ↦ Real.log (LinearMap.det (A x : E →ₗ[ℝ] E))) x₀ :=
  (Real.contDiffAt_log.2 hu.linearMap_det_ne_zero).comp (f := fun x ↦ (A x).det) x₀
    (ContinuousLinearMap.contDiff_det.contDiffAt.comp x₀ hA)

/-- **The Hessian of `log det`** (Supplement `S-sec:symbols`, the second-order coefficient of
`log det`): for a family `A` of class `C²` at `x₀` with `a = A(x₀)` invertible,
`D²(log det A)(x₀)(x, y) = tr(a⁻¹ D²A(x₀)(x, y)) - tr(a⁻¹ DA(x₀)(x) a⁻¹ DA(x₀)(y))`. -/
theorem fderiv_fderiv_log_det (hA : ContDiffAt ℝ 2 A x₀) (hu : IsUnit (A x₀)) :
    fderiv ℝ (fderiv ℝ fun x ↦ Real.log (LinearMap.det (A x : E →ₗ[ℝ] E))) x₀ =
      logDetHessian (A x₀) (fderiv ℝ A x₀) (fderiv ℝ (fderiv ℝ A) x₀) := by
  have hG := hA.log_det hu
  refine ext_of_isSymm (hG.isSymmSndFDerivAt (by simp))
    (logDetHessian_comm _ _ (hA.isSymmSndFDerivAt (by simp))) fun x ↦ ?_
  -- on the diagonal, the second derivative of `log det` along the curve `t ↦ A(x₀ + t x)`
  have h := hasDerivAt_deriv_log_det (A := fun t : ℝ ↦ A (x₀ + t • x))
    (hA.eventually_hasDerivAt_comp_add_smul x) (hA.hasDerivAt_fderiv_comp_add_smul x x)
    (by simpa using hu)
  simp only [zero_smul, add_zero] at h
  rw [hG.fderiv_fderiv_apply_self_eq_deriv_deriv x, logDetHessian_apply, h.deriv]

/-- **The Hessian of `log det`**, applied: `D²(log det A)(x₀)(x, y) =
tr(a⁻¹ D²A(x₀)(x, y)) - tr(a⁻¹ DA(x₀)(x) a⁻¹ DA(x₀)(y))` (`fderiv_fderiv_log_det`). -/
theorem fderiv_fderiv_log_det_apply (hA : ContDiffAt ℝ 2 A x₀) (hu : IsUnit (A x₀)) (x y : X) :
    fderiv ℝ (fderiv ℝ fun x ↦ Real.log (LinearMap.det (A x : E →ₗ[ℝ] E))) x₀ x y =
      LinearMap.trace ℝ E
          ((Ring.inverse (A x₀) * fderiv ℝ (fderiv ℝ A) x₀ x y : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        LinearMap.trace ℝ E ((Ring.inverse (A x₀) * fderiv ℝ A x₀ x * Ring.inverse (A x₀) *
          fderiv ℝ A x₀ y : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  rw [fderiv_fderiv_log_det hA hu, logDetHessian_apply]

/-- **The bound of the Hessian of `log det`** (Supplement `S-prop:one-loop-window`, Step 2: a
regular block has a polarisation bounded by the norms of its inverse and of the first two
derivatives): for a family `A` of class `C²` at `x₀` with `A(x₀)` invertible,
`‖D²(log det A)(x₀)‖ ≤ dim E · (‖A(x₀)⁻¹‖ ‖D²A(x₀)‖ + ‖A(x₀)⁻¹‖² ‖DA(x₀)‖²)`. -/
theorem norm_fderiv_fderiv_log_det_le (hA : ContDiffAt ℝ 2 A x₀) (hu : IsUnit (A x₀)) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦ Real.log (LinearMap.det (A x : E →ₗ[ℝ] E))) x₀‖ ≤
      finrank ℝ E * (‖Ring.inverse (A x₀)‖ * ‖fderiv ℝ (fderiv ℝ A) x₀‖ +
        ‖Ring.inverse (A x₀)‖ ^ 2 * ‖fderiv ℝ A x₀‖ ^ 2) := by
  rw [fderiv_fderiv_log_det hA hu]
  exact norm_logDetHessian_le _ _ _

/-! ### `log det` of a continuous linear image of a family -/

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] (Φ : F →L[ℝ] W →L[ℝ] W) {B : X → F}

/-- **The bound of the Hessian of `log det` of a continuous linear image of a family** (the blocks
`Φ = Representation.blochBlockMapL` of a family of operators, in the Bloch decomposition): for a
family `B` of class `C²` at `x₀` with `a = Φ(B(x₀))` invertible,
`‖D²(log det Φ(B))(x₀)‖ ≤ dim W · (‖a⁻¹‖ ‖Φ‖ ‖D²B(x₀)‖ + ‖a⁻¹‖² ‖Φ‖² ‖DB(x₀)‖²)`
(`norm_fderiv_fderiv_log_det_le`, `ContinuousLinearMap.norm_fderiv_fderiv_comp_left_le`). -/
theorem norm_fderiv_fderiv_log_det_comp_le (hB : ContDiffAt ℝ 2 B x₀) (hu : IsUnit (Φ (B x₀))) :
    ‖fderiv ℝ (fderiv ℝ fun x ↦ Real.log (LinearMap.det (Φ (B x) : W →ₗ[ℝ] W))) x₀‖ ≤
      finrank ℝ W * (‖Ring.inverse (Φ (B x₀))‖ * (‖Φ‖ * ‖fderiv ℝ (fderiv ℝ B) x₀‖) +
        ‖Ring.inverse (Φ (B x₀))‖ ^ 2 * (‖Φ‖ * ‖fderiv ℝ B x₀‖) ^ 2) := by
  have h₁ : ‖fderiv ℝ (fun x ↦ Φ (B x)) x₀‖ ≤ ‖Φ‖ * ‖fderiv ℝ B x₀‖ := by
    have h := (Φ.hasFDerivAt.comp x₀ (hB.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    rw [show (fun x ↦ Φ (B x)) = ⇑Φ ∘ B from rfl, h]
    exact opNorm_comp_le _ _
  refine (norm_fderiv_fderiv_log_det_le (Φ.contDiff.contDiffAt.comp x₀ hB) hu).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Φ.norm_fderiv_fderiv_comp_left_le hB) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (by positivity)

end Hessian
