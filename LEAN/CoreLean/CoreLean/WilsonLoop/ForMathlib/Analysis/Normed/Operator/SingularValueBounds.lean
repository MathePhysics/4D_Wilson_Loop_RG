module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValues

/-!
# Lower bounds on approximation numbers

`ContinuousLinearMap.le_singularValues_of_lt_rank` bounds an approximation number below
by a lower bound for an operator on any subspace of sufficiently large dimension.
The dimension may be infinite, and the domain and target may live in different universes.
-/

@[expose] public section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `‖T x‖ ≥ c ‖x‖` on a subspace of dimension greater than `i`, then `c ≤ s_i(T)`.
Indeed, every operator of rank at most `i` kills a nonzero vector in that subspace. -/
theorem le_singularValues_of_lt_rank (T : E →L[𝕜] F) {i : ℕ} {S : Submodule 𝕜 E}
    (hS : i < Module.rank 𝕜 S) {c : ℝ≥0}
    (h : ∀ x ∈ S, (c : ℝ) * ‖x‖ ≤ ‖T x‖) : c ≤ T.singularValues i := by
  refine T.le_singularValues fun A hA ↦ ?_
  let f := A.toLinearMap.rangeRestrict.comp S.subtype
  have hn : ¬ Function.Injective f := by
    intro hi
    have hle := (f.lift_rank_le_of_injective hi).trans (Cardinal.lift_le.mpr hA)
    exact hS.not_ge (by simpa using hle)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x, hx, hx₀⟩ := hn
  have hAx : A x = 0 := congrArg Subtype.val hx
  change (c : ℝ) ≤ ‖T - A‖
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx₀)
  refine (h x x.property).trans ?_
  simpa only [sub_apply, hAx, sub_zero, Submodule.norm_coe] using (T - A).le_opNorm (x : E)

end ContinuousLinearMap
