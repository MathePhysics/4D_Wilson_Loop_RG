module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValueBounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Approximation numbers and orthogonality

## Main statements

* `ContinuousLinearMap.singularValues_le_of_bound_orthogonal` gives an upper bound by
  projecting off a subspace of dimension at most `i`.
* `ContinuousLinearMap.le_singularValues_of_orthonormal` gives a lower bound from more
  than `i` orthonormal vectors mapped to multiples of an orthonormal family.

The two families in the lower bound may belong to different spaces, as in a singular
value decomposition. Neither result requires compactness.
-/

@[expose] public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `‖T x‖ ≤ c ‖x‖` on the orthogonal complement of a subspace `S` of dimension at
most `i`, then `s_i(T) ≤ c`. Approximate `T` by its composition with projection onto `S`. -/
theorem singularValues_le_of_bound_orthogonal [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {i : ℕ} {S : Submodule 𝕜 E}
    (hS : Module.rank 𝕜 S ≤ i) {c : ℝ≥0} (h : ∀ x ∈ Sᗮ, ‖T x‖ ≤ (c : ℝ) * ‖x‖) :
    T.singularValues i ≤ c := by
  have : FiniteDimensional 𝕜 S :=
    Module.rank_lt_aleph0_iff.mp (hS.trans_lt Cardinal.natCast_lt_aleph0)
  refine T.singularValues_le_of_le (A := T.comp S.starProjection) ?_ ?_
  · have hp : S.starProjection.toLinearMap.rank ≤ i := by
      change Module.rank 𝕜 S.starProjection.range ≤ i
      rwa [Submodule.range_starProjection]
    have hr := (LinearMap.lift_rank_comp_le_right S.starProjection.toLinearMap
      T.toLinearMap).trans (Cardinal.lift_le.mpr hp)
    simpa using hr
  · change ‖T - T.comp S.starProjection‖ ≤ (c : ℝ)
    refine opNorm_le_bound _ c.2 fun x ↦ ?_
    rw [sub_apply, comp_apply, ← map_sub, ← Submodule.starProjection_orthogonal_val]
    exact (h _ (Submodule.starProjection_apply_mem _ _)).trans
      (mul_le_mul_of_nonneg_left (Sᗮ.norm_starProjection_apply_le x) c.2)

/-- If `T` maps more than `i` orthonormal vectors to multiples of orthonormal vectors,
and each multiplier has norm at least `c`, then `c ≤ s_i(T)`. -/
theorem le_singularValues_of_orthonormal [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T : E →L[𝕜] F) {ι : Type*} [Fintype ι] {v : ι → E} {w : ι → F} {μ : ι → 𝕜}
    {c : ℝ≥0} {i : ℕ} (hi : i < Fintype.card ι) (hv : Orthonormal 𝕜 v) (hw : Orthonormal 𝕜 w)
    (hT : ∀ j, T (v j) = μ j • w j) (hμ : ∀ j, (c : ℝ) ≤ ‖μ j‖) :
    c ≤ T.singularValues i := by
  refine T.le_singularValues_of_lt_rank (S := Submodule.span 𝕜 (Set.range v)) ?_ ?_
  · have := Module.Finite.span_of_finite 𝕜 (Set.finite_range v)
    rw [← Module.finrank_eq_rank, finrank_span_eq_card hv.linearIndependent]
    exact_mod_cast hi
  intro x hx
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  simp only [map_sum, map_smul, hT, smul_smul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hv' : ‖∑ j, a j • v j‖ ^ 2 = ∑ j, ‖a j‖ ^ 2 :=
    hv.orthogonalFamily.norm_sum a Finset.univ
  have hw' : ‖∑ j, (a j * μ j) • w j‖ ^ 2 = ∑ j, ‖a j * μ j‖ ^ 2 :=
    hw.orthogonalFamily.norm_sum (fun j ↦ a j * μ j) Finset.univ
  rw [mul_pow, hv', hw', Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul, mul_pow, mul_comm]
  gcongr
  exact hμ j

end ContinuousLinearMap
