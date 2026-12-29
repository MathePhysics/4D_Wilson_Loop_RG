module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The operator norm is at most the Hilbert–Schmidt norm

For a continuous linear map `f : E →L[𝕜] F` out of a finite-dimensional inner product space with
an orthonormal basis `b`, into a normed space, the operator norm is at most the Hilbert–Schmidt
(Frobenius) norm: `‖f‖ ≤ √(Σ_i ‖f (b i)‖²)`, and, with an orthonormal basis `b'` of `F`,
`‖f‖ ≤ √(Σ_i Σ_j ‖⟪b' i, f (b j)⟫‖²)`, the Frobenius norm of the matrix of `f`.  In particular a
bound `c` on the entries of the matrix bounds the operator norm by `√(dim F · dim E) · c`.

## Main statements

* `OrthonormalBasis.opNorm_le_sqrt_sum_norm_apply_sq`: `‖f‖ ≤ √(Σ_i ‖f (b i)‖²)`.
* `OrthonormalBasis.opNorm_le_sqrt_sum_norm_inner_sq`: `‖f‖ ≤ √(Σ_i Σ_j ‖⟪b' i, f (b j)⟫‖²)`.
* `OrthonormalBasis.opNorm_le_of_norm_inner_le`: if `‖⟪b' i, f (b j)⟫‖ ≤ c` for all `i, j`, then
  `‖f‖ ≤ √(card ι' · card ι) · c`.

## Implementation notes

Mathlib has the bound of the operator norm by the norms of the images of a basis
(`Module.Basis.opNorm_le`, with the norm of the coordinate map) and, for matrices, the bound of an
entry by the Frobenius norm (`Matrix.norm_apply_le_frobenius_norm`), but not the bound of the
operator norm by the Hilbert–Schmidt norm.  The proof is Cauchy–Schwarz on the expansion
`f x = Σ_i ⟪b i, x⟫ f (b i)` and Parseval (`OrthonormalBasis.sum_sq_norm_inner_right`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace OrthonormalBasis

variable {𝕜 E F ι ι' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [Fintype ι']

/-- **The operator norm is at most the Hilbert–Schmidt norm**: for an orthonormal basis `b` of
`E`, `‖f‖ ≤ √(Σ_i ‖f (b i)‖²)`. -/
theorem opNorm_le_sqrt_sum_norm_apply_sq [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (b : OrthonormalBasis ι 𝕜 E) (f : E →L[𝕜] F) :
    ‖f‖ ≤ √(∑ i, ‖f (b i)‖ ^ 2) := by
  refine f.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ ?_
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum]
  calc ‖∑ i, f (⟪b i, x⟫_𝕜 • b i)‖ ≤ ∑ i, ‖f (b i)‖ * ‖⟪b i, x⟫_𝕜‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [map_smul, norm_smul, mul_comm]
    _ ≤ √(∑ i, ‖f (b i)‖ ^ 2) * √(∑ i, ‖⟪b i, x⟫_𝕜‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ i, ‖f (b i)‖ ^ 2) * ‖x‖ := by
        rw [b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg x)]

variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **The operator norm is at most the Frobenius norm of the matrix**: for orthonormal bases `b`
of `E` and `b'` of `F`, `‖f‖ ≤ √(Σ_i Σ_j ‖⟪b' i, f (b j)⟫‖²)`, the entries of the matrix of `f`
indexed as in `LinearMap.toMatrix`. -/
theorem opNorm_le_sqrt_sum_norm_inner_sq (b : OrthonormalBasis ι 𝕜 E)
    (b' : OrthonormalBasis ι' 𝕜 F) (f : E →L[𝕜] F) :
    ‖f‖ ≤ √(∑ i, ∑ j, ‖⟪b' i, f (b j)⟫_𝕜‖ ^ 2) := by
  rw [Finset.sum_comm]
  simpa only [b'.sum_sq_norm_inner_right] using b.opNorm_le_sqrt_sum_norm_apply_sq f

/-- **A bound on the entries of the matrix bounds the operator norm**: for orthonormal bases `b`
of `E` and `b'` of `F`, if `‖⟪b' i, f (b j)⟫‖ ≤ c` for all `i, j`, then
`‖f‖ ≤ √(card ι' · card ι) · c`. -/
theorem opNorm_le_of_norm_inner_le (b : OrthonormalBasis ι 𝕜 E) (b' : OrthonormalBasis ι' 𝕜 F)
    (f : E →L[𝕜] F) {c : ℝ} (h : ∀ i j, ‖⟪b' i, f (b j)⟫_𝕜‖ ≤ c) :
    ‖f‖ ≤ √(Fintype.card ι' * Fintype.card ι) * c := by
  refine (b.opNorm_le_sqrt_sum_norm_inner_sq b' f).trans ?_
  by_cases hc : 0 ≤ c
  · calc √(∑ i, ∑ j, ‖⟪b' i, f (b j)⟫_𝕜‖ ^ 2) ≤ √(∑ _i : ι', ∑ _j : ι, c ^ 2) :=
          Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
      _ = √(Fintype.card ι' * Fintype.card ι) * c := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
  · -- a negative bound: one of the two bases is empty, and the sum is zero
    have he : IsEmpty ι' ∨ IsEmpty ι := by
      by_contra! hne
      obtain ⟨⟨i⟩, ⟨j⟩⟩ := hne
      exact hc ((norm_nonneg _).trans (h i j))
    rcases he with he | he <;> simp

end OrthonormalBasis
