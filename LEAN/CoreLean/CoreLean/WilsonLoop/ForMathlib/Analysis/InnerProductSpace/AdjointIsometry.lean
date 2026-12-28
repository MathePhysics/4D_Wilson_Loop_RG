module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gram operators and isometries

The Gram operator `Aᴴ A` of a linear map `A` between finite-dimensional inner product spaces does
not see a linear isometry `e` composed on the target: `(e A)ᴴ (e A) = Aᴴ A`, since `eᴴ e = 1`
(`LinearIsometry.adjoint_comp_self'`).

## Main statements

* `LinearIsometry.adjoint_comp_self_comp`: `(e A)ᴴ (e A) = Aᴴ A` for a linear isometry `e`.
* `LinearIsometryEquiv.adjoint_comp_self_comp`: the same for a linear isometric equivalence.
* `LinearIsometryEquiv.smul_comp_comp_adjoint_eq_conj`: `s² Q G Qᴴ = e (q G qᴴ) e⁻¹` if `s Q = e q`,
  for real spaces.
* `LinearMap.adjoint_adjoint_apply_of_comp_eq_smul`: `Hᵀ Sᵀ = r Φ⁻¹` if `S H = r Φ`,
  for real spaces.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Adjoint.lean`, next to
`LinearIsometry.adjoint_comp_self'`.
-/

@[expose] public section

variable {𝕜 E F F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']

/-- **The Gram operator does not see an isometry of the target**: `(e A)ᴴ (e A) = Aᴴ A` for a
linear isometry `e`. -/
theorem LinearIsometry.adjoint_comp_self_comp (e : F →ₗᵢ[𝕜] F') (A : E →ₗ[𝕜] F) :
    (e.toLinearMap ∘ₗ A).adjoint ∘ₗ (e.toLinearMap ∘ₗ A) = A.adjoint ∘ₗ A := by
  rw [LinearMap.adjoint_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc A,
    e.adjoint_comp_self', LinearMap.id_comp]

/-- **The Gram operator does not see an isometric equivalence of the target**:
`(e A)ᴴ (e A) = Aᴴ A` for a linear isometric equivalence `e`. -/
theorem LinearIsometryEquiv.adjoint_comp_self_comp (e : F ≃ₗᵢ[𝕜] F') (A : E →ₗ[𝕜] F) :
    (e.toLinearEquiv.toLinearMap ∘ₗ A).adjoint ∘ₗ (e.toLinearEquiv.toLinearMap ∘ₗ A) =
      A.adjoint ∘ₗ A :=
  e.toLinearIsometry.adjoint_comp_self_comp A

/-- **The covariance of an average under an isometry of the target**: if `s Q = e q` for a linear
isometric equivalence `e`, then `s² Q G Qᴴ = e (q G qᴴ) e⁻¹`. -/
theorem LinearIsometryEquiv.smul_comp_comp_adjoint_eq_conj {E F F' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] (e : F ≃ₗᵢ[ℝ] F') (T : Module.End ℝ E) {Q : E →ₗ[ℝ] F'}
    {q : E →ₗ[ℝ] F} {s : ℝ} (h : s • Q = e.toLinearEquiv.toLinearMap ∘ₗ q) :
    s ^ 2 • (Q ∘ₗ T ∘ₗ Q.adjoint) = e.toLinearEquiv.conj (q ∘ₗ T ∘ₗ q.adjoint) := by
  have hadj (f : F') : s • Q.adjoint f = q.adjoint (e.symm f) := by
    refine ext_inner_right ℝ fun g ↦ ?_
    rw [real_inner_smul_left, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
      ← real_inner_smul_right, ← LinearMap.smul_apply, h]
    exact (e.symm.inner_map_eq_flip f (q g)).symm
  refine LinearMap.ext fun f ↦ ?_
  refine Eq.trans ?_ (LinearMap.congr_fun h (T (q.adjoint (e.symm f))))
  rw [← hadj, T.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, Q.map_smul, smul_smul,
    sq]
  rfl

/-- The transposes of an average and of a right inverse of it, up to a factor and an isometry of
the values. -/
theorem LinearMap.adjoint_adjoint_apply_of_comp_eq_smul {E F F' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    {S : E →ₗ[ℝ] F'} {H : F →ₗ[ℝ] E} {Φ : F ≃ₗᵢ[ℝ] F'} {r : ℝ}
    (h : S ∘ₗ H = r • Φ.toLinearEquiv.toLinearMap) (Y : F') :
    H.adjoint (S.adjoint Y) = r • Φ.symm Y :=
  ext_inner_right ℝ fun Z ↦ by
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h,
      LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      ← LinearIsometryEquiv.inner_map_map Φ (Φ.symm Y), LinearIsometryEquiv.apply_symm_apply]
    rfl
