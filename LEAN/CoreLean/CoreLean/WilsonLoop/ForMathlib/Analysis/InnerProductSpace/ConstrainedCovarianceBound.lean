module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverse

/-!
# Bounds of the constrained covariance by the energy

For a precision `T` and a constraint `Q` the constrained covariance `C` of `T` satisfies
`C T C = C`, so that `⟪x, C x⟫` is the energy `⟪y, T y⟫` of `y = C x`.  Hence a source `x` which is
bounded by the energy, `|⟪x, y⟫| ≤ κ ⟪y, T y⟫^{1/2}` at `y = C x`, has `⟪x, C x⟫ ≤ κ²`, and the
Cauchy–Schwarz inequality for the form of `C` bounds `⟪x, C x'⟫` for two such sources.

## Main statements

* `LinearMap.IsPositive.sq_norm_inner_apply_le`: the Cauchy–Schwarz inequality for the form of a
  positive operator.
* `LinearMap.constrainedCovariance_comp_comp_self`: `C T C = C`.
* `LinearMap.IsPositive.norm_inner_apply_le_of_energy`: the bound of `⟪x, C x'⟫` from the energies.
-/

@[expose] public section

open Function RCLike
open scoped InnerProductSpace Ring

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **The Cauchy–Schwarz inequality for the form of a positive operator**:
`|⟪x, T y⟫|² ≤ ⟪x, T x⟫ ⟪y, T y⟫`. -/
theorem IsPositive.sq_norm_inner_apply_le {T : E →ₗ[𝕜] E} (hT : T.IsPositive) (x y : E) :
    ‖⟪x, T y⟫_𝕜‖ ^ 2 ≤ re ⟪x, T x⟫_𝕜 * re ⟪y, T y⟫_𝕜 := by
  let c : PreInnerProductSpace.Core 𝕜 E :=
    { inner := fun u v ↦ ⟪u, T v⟫_𝕜
      conj_inner_symm := fun u v ↦ by rw [inner_conj_symm, hT.isSymmetric]
      re_inner_nonneg := hT.re_inner_nonneg_right
      add_left := fun u v w ↦ inner_add_left _ _ _
      smul_left := fun u v r ↦ inner_smul_left _ _ _ }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le 𝕜 E _ _ _ c x y
  have hs : ‖⟪y, T x⟫_𝕜‖ = ‖⟪x, T y⟫_𝕜‖ := by
    rw [← hT.isSymmetric, ← inner_conj_symm, norm_conj]
  change ‖⟪x, T y⟫_𝕜‖ * ‖⟪y, T x⟫_𝕜‖ ≤ re ⟪x, T x⟫_𝕜 * re ⟪y, T y⟫_𝕜 at h
  rwa [hs, ← sq] at h

/-- **The bound of a covariance from the energies**: let `C` be positive with `C T C = C`, as the
inverse of `T` or its constrained covariance.  If the source `x` satisfies
`|⟪x, y⟫| ≤ κ ⟪y, T y⟫^{1/2}` at `y = C x`, and `x'` the same with `κ'`, then
`|⟪x, C x'⟫| ≤ κ κ'`. -/
theorem IsPositive.norm_inner_apply_le_of_energy {C T : E →ₗ[𝕜] E} (hC : C.IsPositive)
    (hCT : C ∘ₗ T ∘ₗ C = C) {x x' : E} {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (hx : ‖⟪x, C x⟫_𝕜‖ ≤ κ * √(re ⟪C x, T (C x)⟫_𝕜))
    (hx' : ‖⟪x', C x'⟫_𝕜‖ ≤ κ' * √(re ⟪C x', T (C x')⟫_𝕜)) :
    ‖⟪x, C x'⟫_𝕜‖ ≤ κ * κ' := by
  have key {z : E} {r : ℝ} (hz : ‖⟪z, C z⟫_𝕜‖ ≤ r * √(re ⟪C z, T (C z)⟫_𝕜)) :
      re ⟪z, C z⟫_𝕜 ≤ r ^ 2 := by
    have h : ⟪C z, T (C z)⟫_𝕜 = ⟪z, C z⟫_𝕜 := by
      rw [hC.isSymmetric]
      exact congrArg (⟪z, ·⟫_𝕜) (LinearMap.congr_fun hCT z)
    rw [h] at hz
    have h₀ := hC.re_inner_nonneg_right z
    have h₁ := (re_le_norm _).trans hz
    nlinarith [Real.sq_sqrt h₀, sq_nonneg (√(re ⟪z, C z⟫_𝕜) - r)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((hC.sq_norm_inner_apply_le x x').trans ?_)
  rw [mul_pow]
  exact mul_le_mul (key hx) (key hx') (hC.re_inner_nonneg_right _) (sq_nonneg κ)

variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 F]

/-- **`C T C = C`** for the constrained covariance `C` of the precision `T`: `T C x` differs from
`x` by an element of the range of `Q^*`, which `C` annihilates. -/
theorem constrainedCovariance_comp_comp_self {T : E →ₗ[𝕜] E} {Q : E →ₗ[𝕜] F} (hT : IsUnit T)
    (hS : IsUnit (T.averageCovariance Q)) :
    T.constrainedCovariance Q ∘ₗ T ∘ₗ T.constrainedCovariance Q = T.constrainedCovariance Q := by
  refine LinearMap.ext fun x ↦ ?_
  have h (z : F) : T.constrainedCovariance Q (Q.adjoint z) = 0 :=
    LinearMap.congr_fun (constrainedCovariance_comp_adjoint hS) z
  rw [comp_apply, comp_apply, self_constrainedCovariance_apply hT, map_sub, h, sub_zero]

end LinearMap
