import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Quadratic forms on finite-dimensional normed spaces: continuity and coercivity

* `QuadraticMap.continuous_of_finiteDimensional`: a quadratic form on a finite-dimensional normed
  space over a complete field (in which `2` is invertible) is continuous.
* `QuadraticMap.PosDef.exists_mul_norm_sq_le`: a positive definite real quadratic form on a
  finite-dimensional normed space is coercive, `c ‖x‖² ≤ Q x` for some `c > 0`.

The coercivity is the bound behind the integrability of `e^{-Q/2}`
(`ProbabilityTheory.integrable_exp_neg_half_of_posDef`); upstream proves it privately for
bilinear forms (`CoreLean.WalkLocal`, `RetainedFluctuationPropagatorGaussian.lean`).

A Mathlib candidate, for `Mathlib/Analysis/Normed/Module/FiniteDimension.lean` or a new file on
quadratic forms on normed spaces.
-/

open Metric

namespace QuadraticMap

/-- **A quadratic form on a finite-dimensional normed space is continuous**: it is
`x ↦ B x x` for its polar form `B`, a continuous bilinear map. -/
theorem continuous_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [Invertible (2 : 𝕜)] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (Q : QuadraticForm 𝕜 E) : Continuous Q := by
  let B : E →L[𝕜] E →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ QuadraticMap.associated Q)
  have h : ⇑Q = fun x ↦ B x x := funext fun x ↦ by simp [B, associated_eq_self_apply]
  rw [h]
  exact B.continuous.clm_apply continuous_id

/-- **A positive definite quadratic form on a finite-dimensional real normed space is
coercive**: `c ‖x‖² ≤ Q x` for some `c > 0` (the minimum of `Q` on the unit sphere). -/
theorem PosDef.exists_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E} (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ Q x := by
  have hunit {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  by_cases hs : (sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hs
      (continuous_of_finiteDimensional Q).continuousOn
    have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
    refine ⟨Q u, hQ u hu0, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hl : Q u ≤ Q (‖x‖⁻¹ • x) := hm (hunit hx)
    rw [QuadraticMap.map_smul, smul_eq_mul] at hl
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    calc Q u * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * ‖x‖⁻¹ * Q x * ‖x‖ ^ 2 := by gcongr
      _ = Q x := by field_simp
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    obtain rfl : x = 0 := by_contra fun hx ↦ hs ⟨_, hunit hx⟩
    simp

end QuadraticMap
