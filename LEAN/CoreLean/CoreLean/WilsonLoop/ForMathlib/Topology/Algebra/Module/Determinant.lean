module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The sign of a determinant along a homotopy of invertible maps

If `1 - t T` is injective for every `t ∈ [0, 1]`, the determinant of `1 - T` is positive: the
determinant of `1 - t T` is a continuous function of `t`, equal to `1` at `t = 0` and never `0` on
`[0, 1]`.

## Main statements

* `LinearMap.det_one_sub_pos_of_injective`: `0 < det (1 - T)` if `1 - t • T` is injective for
  `t ∈ [0, 1]`.
* `LinearMap.det_one_sub_pos_of_norm_le`, `det_one_sub_pos_of_norm_comp_le`: `0 < det (1 - T)` if
  `T` is a strict contraction for some norm.

## Implementation notes

Upstream's `CoreLean.RetainedUnit.det_one_sub_pos` is the case of a map `T` of `𝔤` with
`‖T x‖ ≤ ‖x‖ / 3` (`det_one_sub_pos_of_norm_le`), proved by the same argument.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `thm:fluctuation-coordinates`(iii):
  "`det(I + t E_c) ≠ 0` for `t ∈ [0, 1]`", "likewise `det(I - t q⁻¹ K) ≠ 0`".
-/

@[expose] public section

namespace LinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `t ↦ det (1 - t • T)` is continuous. -/
theorem continuous_det_one_sub_smul [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) :
    Continuous fun t : ℝ ↦ LinearMap.det (1 - t • T) := by
  classical
  let b := Module.finBasis ℝ E
  have e : (fun t : ℝ ↦ LinearMap.det (1 - t • T)) =
      fun t ↦ (1 - t • LinearMap.toMatrix b b T).det := by
    funext t
    rw [← LinearMap.det_toMatrix b, map_sub, LinearMap.toMatrix_one, map_smul]
  rw [e]
  exact (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det

/-- **The determinant of `1 - T` is positive if `1 - t • T` is injective for `t ∈ [0, 1]`**: by
the intermediate value theorem, since `t ↦ det (1 - t • T)` is continuous, equal to `1` at `0`
and nonzero on `[0, 1]`.  (In infinite dimension the determinant is `1`.) -/
theorem det_one_sub_pos_of_injective (T : E →ₗ[ℝ] E)
    (hT : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective ⇑((1 : E →ₗ[ℝ] E) - t • T)) :
    0 < LinearMap.det (1 - T) := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · rw [LinearMap.det_eq_one_of_not_module_finite hE]
    exact one_pos
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, LinearMap.det (1 - t • T) ≠ 0 := fun t ht h0 ↦ by
    obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (LinearMap.bot_lt_ker_of_det_eq_zero h0)
    exact hx0 ((LinearMap.ker_eq_bot.2 (hT t ht)) ▸ hx)
  rw [show (1 : E →ₗ[ℝ] E) - T = 1 - (1 : ℝ) • T by rw [one_smul]]
  refine lt_of_not_ge fun hle ↦ ?_
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
    (continuous_det_one_sub_smul T).continuousOn ⟨hle, by simp⟩
  exact hne t ht h0

/-- **The determinant of `1 - T` is positive if `T` is a strict contraction**, measured through an
injective linear map `ι` into a normed space: if `‖ι (T x)‖ ≤ c ‖ι x‖` for every `x` with
`c < 1`, then `det (1 - T) > 0` (`det_one_sub_pos_of_injective`). -/
theorem det_one_sub_pos_of_norm_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hι : Function.Injective ι) {c : ℝ} (hc : c < 1)
    (hT : ∀ x, ‖ι (T x)‖ ≤ c * ‖ι x‖) : 0 < LinearMap.det (1 - T) := by
  refine det_one_sub_pos_of_injective T fun t ht ↦ (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have e : ι x = t • ι (T x) := by
    rw [LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply, sub_eq_zero] at hx
    rw [← map_smul, ← hx]
  have h1 : ‖ι x‖ ≤ t * c * ‖ι x‖ :=
    calc ‖ι x‖ = t * ‖ι (T x)‖ := by rw [e, norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ t * (c * ‖ι x‖) := mul_le_mul_of_nonneg_left (hT x) ht.1
      _ = t * c * ‖ι x‖ := (mul_assoc _ _ _).symm
  have htc : t * c < 1 := by
    rcases le_or_gt 0 c with h | h
    · nlinarith [ht.2]
    · nlinarith [ht.1]
  have h0 : ‖ι x‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg (ι x)) (Ne.symm hne)
    nlinarith
  exact hι (by rw [norm_eq_zero.1 h0, map_zero])

/-- **The determinant of a map within `c < 1` of the identity is positive**, measured through an
injective linear map `ι` into a normed space: if `‖ι (D x - x)‖ ≤ c ‖ι x‖` for every `x` with
`c < 1`, then `det D > 0` (`det_one_sub_pos_of_norm_comp_le` at `1 - D`). -/
theorem det_pos_of_norm_comp_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →ₗ[ℝ] E) (ι : E →ₗ[ℝ] F) (hι : Function.Injective ι) {c : ℝ} (hc : c < 1)
    (hD : ∀ x, ‖ι (D x - x)‖ ≤ c * ‖ι x‖) : 0 < LinearMap.det D := by
  have h := det_one_sub_pos_of_norm_comp_le (1 - D) ι hι hc fun x ↦ by
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, norm_sub_rev, ← map_sub]
    exact hD x
  rwa [sub_sub_cancel] at h

/-- **The determinant of `1 - T` is positive if `T` is a strict contraction**: `‖T x‖ ≤ c ‖x‖`
with `c < 1` (`det_one_sub_pos_of_norm_comp_le`). -/
theorem det_one_sub_pos_of_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →ₗ[ℝ] F) {c : ℝ} (hc : c < 1) (hT : ∀ x, ‖T x‖ ≤ c * ‖x‖) :
    0 < LinearMap.det (1 - T) :=
  det_one_sub_pos_of_norm_comp_le T LinearMap.id Function.injective_id hc hT

end LinearMap
