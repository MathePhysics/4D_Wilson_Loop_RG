module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# The exponential of an operator: eigenvectors and symmetry for a bilinear form

The exponential `exp T` of an operator `T` of a Banach space is the sum of the series
`∑ Tⁿ/n!`, and its properties are read off the terms of the series:

* on an eigenvector `v` of `T` for the eigenvalue `c`, `exp T v = exp c • v`;
* if the powers of `T` and `S` are adjoint to each other at `μ, ν` for a bilinear form `B` of a
  finite-dimensional space, so are `exp T` and `exp S`; in particular, if `T` maps a set `s` to
  itself and is symmetric for `B` there, so is `exp T`.

## Main statements

* `Module.End.pow_apply_of_apply_eq_smul`, `ContinuousLinearMap.pow_apply_of_apply_eq_smul`:
  `f v = c • v → fⁿ v = cⁿ • v`, without `v ≠ 0`.
* `ContinuousLinearMap.exp_apply_of_apply_eq_smul`: `T v = c • v → exp T v = exp c • v`.
* `RCLike.ofReal_exp`, `RCLike.ofReal_exp_ℝ_ℝ`: `(Real.exp r : 𝕜) = exp (r : 𝕜)`.
* `LinearMap.BilinForm.apply_exp_apply_eq_of_forall_pow`: `B μ (exp T ν) = B (exp S μ) ν` if
  `B μ (Tⁿ ν) = B (Sⁿ μ) ν` for all `n`.
* `LinearMap.BilinForm.apply_pow_apply_eq_of_mapsTo`,
  `LinearMap.BilinForm.apply_exp_apply_eq_of_mapsTo`: the powers and the exponential of an
  operator which maps `s` to itself and is symmetric for `B` there are symmetric there.

## Implementation notes

The symmetry is stated on a set `s`, not on a submodule: in the application `s` is a real
subspace of a complex space (the functions with values in `𝔤` among those with values in `𝔤^c`),
which is not a `𝕜`-submodule.

A Mathlib candidate: the powers on eigenvectors for `Mathlib/LinearAlgebra/Eigenspace/Basic.lean`,
the scalar lemmas for `Mathlib/Analysis/SpecialFunctions/Exponential.lean`, the rest for
`Mathlib/Analysis/Normed/Algebra/Exponential.lean`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:logarithm-walks`: the logarithm of the
  spectral decomposition, the symmetric operator whose exponential is the given one.
-/

open NormedSpace

/-- **The powers of an endomorphism act on its eigenvectors by the powers of the eigenvalue**:
`Module.End.HasEigenvector.pow_apply` without the hypothesis `v ≠ 0`. -/
theorem Module.End.pow_apply_of_apply_eq_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {f : Module.End R M} {v : M} {c : R} (h : f v = c • v) (n : ℕ) :
    (f ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The powers of an operator act on its eigenvectors by the powers of the eigenvalue. -/
theorem pow_apply_of_apply_eq_smul {T : E →L[𝕜] E} {v : E} {c : 𝕜} (h : T v = c • v) (n : ℕ) :
    (T ^ n) v = c ^ n • v := by
  simpa [← toLinearMap_pow] using Module.End.pow_apply_of_apply_eq_smul (f := (T : E →ₗ[𝕜] E)) h n

/-- **The exponential of an operator acts on an eigenvector by the exponential of the
eigenvalue**: `T v = c • v → exp T v = exp c • v`. -/
theorem exp_apply_of_apply_eq_smul [CompleteSpace E] {T : E →L[𝕜] E} {v : E} {c : 𝕜}
    (h : T v = c • v) : exp T v = exp c • v := by
  refine ((exp_series_hasSum_exp' (𝕂 := 𝕜) T).mapL (apply 𝕜 E v)).unique ?_
  convert (exp_series_hasSum_exp' (𝕂 := 𝕜) c).smul_const v using 1
  ext n
  simp [pow_apply_of_apply_eq_smul h, smul_smul]

end ContinuousLinearMap

/-! ### The exponential of a real number in an `RCLike` field -/

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **The exponential commutes with the inclusion of the reals**: `(exp r : 𝕜) = exp (r : 𝕜)`,
the version of `Complex.ofReal_exp_ℝ_ℝ` for `RCLike` fields. -/
theorem ofReal_exp_ℝ_ℝ (r : ℝ) : ((exp r : ℝ) : 𝕜) = exp (r : 𝕜) :=
  map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap _ _) r

/-- **The exponential commutes with the inclusion of the reals**:
`(Real.exp r : 𝕜) = exp (r : 𝕜)`, the version of `Complex.ofReal_exp` for `RCLike` fields. -/
theorem ofReal_exp (r : ℝ) : ((Real.exp r : ℝ) : 𝕜) = exp (r : 𝕜) := by
  rw [Real.exp_eq_exp_ℝ, ofReal_exp_ℝ_ℝ]

end RCLike

namespace LinearMap.BilinForm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] (B : LinearMap.BilinForm 𝕜 E)

/-- **The exponentials of operators whose powers are adjoint for `B` at `μ, ν` are adjoint
there**: if `B μ (Tⁿ ν) = B (Sⁿ μ) ν` for all `n`, then `B μ (exp T ν) = B (exp S μ) ν`.  The
two sides are the sums of the series of the two sides of the hypothesis, divided by `n!`; the form
is continuous in finite dimension. -/
theorem apply_exp_apply_eq_of_forall_pow {T S : E →L[𝕜] E} {μ ν : E}
    (h : ∀ n : ℕ, B μ ((T ^ n) ν) = B ((S ^ n) μ) ν) : B μ (exp T ν) = B (exp S μ) ν := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have hT := (exp_series_hasSum_exp' (𝕂 := 𝕜) T).mapL
    ((LinearMap.toContinuousLinearMap (B μ)).comp (ContinuousLinearMap.apply 𝕜 E ν))
  have hS := (exp_series_hasSum_exp' (𝕂 := 𝕜) S).mapL
    ((LinearMap.toContinuousLinearMap (B.flip ν)).comp (ContinuousLinearMap.apply 𝕜 E μ))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    LinearMap.coe_toContinuousLinearMap', map_smul, flip_apply, h] at hT hS
  exact hT.unique hS

variable {B} {s : Set E} {T : E →L[𝕜] E}

omit [FiniteDimensional 𝕜 E] in
/-- **The powers of an operator which maps `s` to itself and is symmetric for `B` there are
symmetric there.** -/
theorem apply_pow_apply_eq_of_mapsTo (hT : Set.MapsTo T s s)
    (hTB : ∀ μ ∈ s, ∀ ν ∈ s, B μ (T ν) = B (T μ) ν) (n : ℕ) :
    ∀ μ ∈ s, ∀ ν ∈ s, B μ ((T ^ n) ν) = B ((T ^ n) μ) ν := by
  have hpow : ∀ n : ℕ, Set.MapsTo ⇑(T ^ n) s s := fun n ↦ by
    induction n with
    | zero => simpa using Set.mapsTo_id s
    | succ n ih => exact fun μ hμ ↦ by rw [pow_succ', mul_apply_eq_comp]; exact hT (ih hμ)
  induction n with
  | zero => simp
  | succ n ih =>
    intro μ hμ ν hν
    calc B μ ((T ^ (n + 1)) ν) = B μ ((T ^ n) (T ν)) := by rw [pow_succ, mul_apply_eq_comp]
      _ = B (T ((T ^ n) μ)) ν := by rw [ih μ hμ _ (hT hν), hTB _ (hpow n hμ) ν hν]
      _ = B ((T ^ (n + 1)) μ) ν := by rw [pow_succ', mul_apply_eq_comp]

/-- **The exponential of an operator which maps `s` to itself and is symmetric for `B` there is
symmetric there.** -/
theorem apply_exp_apply_eq_of_mapsTo (hT : Set.MapsTo T s s)
    (hTB : ∀ μ ∈ s, ∀ ν ∈ s, B μ (T ν) = B (T μ) ν) :
    ∀ μ ∈ s, ∀ ν ∈ s, B μ (exp T ν) = B (exp T μ) ν := fun μ hμ ν hν ↦
  B.apply_exp_apply_eq_of_forall_pow fun n ↦ apply_pow_apply_eq_of_mapsTo hT hTB n μ hμ ν hν

end LinearMap.BilinForm
