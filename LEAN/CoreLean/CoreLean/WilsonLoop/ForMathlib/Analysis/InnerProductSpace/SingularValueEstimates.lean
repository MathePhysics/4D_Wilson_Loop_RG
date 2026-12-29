module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Basis.Flag

/-!
# Norm estimates on subspaces spanned by right singular vectors

Let `T` be a linear map between finite-dimensional inner product spaces. Its right singular
vectors are the ordered orthonormal eigenbasis of `T† T` used by `LinearMap.singularValues`.
The flag of this basis consists of the spans of its initial segments.

## Main statements

* `LinearMap.norm_apply_sq_eq_sum_singularValues` expands `‖T x‖²` in this basis.
* `LinearMap.norm_apply_mem_Icc_of_repr` gives both bounds when the nonzero coordinates
  of `x` lie in an interval of indices.
* `LinearMap.norm_apply_le_singularValues_mul` bounds `‖T x‖` above by `σᵢ ‖x‖` when `x` is
  orthogonal to the first `i` right singular vectors.
* `LinearMap.singularValues_mul_le_norm_apply` gives the reverse inequality on the span of
  the first `i + 1` right singular vectors.

These are the two subspace estimates for the Eckart–Young–Mirsky theorem. Diagonalising
`T† T` directly avoids dividing by a singular value, which may vanish.
-/

public section

open Module

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n)

/-- The squared norm of `T x` is the sum of the squared norms of the coordinates of `x`
in the right singular basis, weighted by the squared singular values of `T`. -/
theorem norm_apply_sq_eq_sum_singularValues (x : E) :
    ‖T x‖ ^ 2 = ∑ j : Fin n, T.singularValues j ^ 2 *
      ‖(T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  rw [@norm_sq_eq_re_inner 𝕜, ← T.adjoint_inner_right, ← LinearMap.comp_apply,
    ← b.repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply hn x j,
    RCLike.inner_apply, mul_assoc, RCLike.mul_conj, RCLike.re_ofReal_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re, T.sq_singularValues_fin hn]

/-- If the nonzero coordinates of `x` in the right singular basis have indices in `[i, j]`,
then `‖T x‖` lies between `σⱼ ‖x‖` and `σᵢ ‖x‖`. -/
theorem norm_apply_mem_Icc_of_repr (i j : ℕ) {x : E}
    (hx : ∀ k : Fin n, (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).repr x k ≠ 0 →
      (k : ℕ) ∈ Set.Icc i j) :
    ‖T x‖ ∈ Set.Icc (T.singularValues j * ‖x‖) (T.singularValues i * ‖x‖) := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hanti : Antitone fun l ↦ T.singularValues l ^ 2 :=
    fun _ _ hl ↦ pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hl) _
  have h (k : Fin n) : T.singularValues k ^ 2 * ‖b.repr x k‖ ^ 2 ∈
      Set.Icc (T.singularValues j ^ 2 * ‖b.repr x k‖ ^ 2)
        (T.singularValues i ^ 2 * ‖b.repr x k‖ ^ 2) := by
    by_cases hk : b.repr x k = 0
    · simp [hk]
    exact (hanti.mul_const (sq_nonneg _)).mapsTo_Icc (hx k hk)
  have hnonneg (m : ℕ) := mul_nonneg (T.singularValues_nonneg m) (norm_nonneg x)
  rw [Set.mem_Icc, ← sq_le_sq₀ (hnonneg j) (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (hnonneg i), T.norm_apply_sq_eq_sum_singularValues hn]
  simp only [mul_pow, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun k _ ↦ (h k).1, Finset.sum_le_sum fun k _ ↦ (h k).2⟩

/-- On the orthogonal complement of the first `i` right singular vectors, the norm of
`T x` is at most the `i`-th singular value times the norm of `x`. -/
theorem norm_apply_le_singularValues_mul (i : Fin n) {x : E}
    (hx : x ∈ ((T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.flag i.castSucc)ᗮ) :
    ‖T x‖ ≤ T.singularValues i * ‖x‖ := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  refine (T.norm_apply_mem_Icc_of_repr hn i n (x := x) fun k hk ↦ ⟨?_, k.isLt.le⟩).2
  refine le_of_not_gt fun hki ↦ hk ?_
  rw [b.repr_apply_apply]
  exact Submodule.inner_right_of_mem_orthogonal (b.toBasis.self_mem_flag hki) hx

/-- On the span of the first `i + 1` right singular vectors, the norm of `T x` is at least
the `i`-th singular value times the norm of `x`. -/
theorem singularValues_mul_le_norm_apply (i : Fin n) {x : E}
    (hx : x ∈ (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.flag i.succ) :
    T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  refine (T.norm_apply_mem_Icc_of_repr hn 0 i (x := x) fun k hk ↦ ⟨Nat.zero_le _, ?_⟩).1
  refine le_of_not_gt fun hik ↦ hk ?_
  rw [← b.coe_toBasis_repr_apply]
  exact b.toBasis.mem_flag_iff_repr_eq_zero.mp hx k hik

end LinearMap
