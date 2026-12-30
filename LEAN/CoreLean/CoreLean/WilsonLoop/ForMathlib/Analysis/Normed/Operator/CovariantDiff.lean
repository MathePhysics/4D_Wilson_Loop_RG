module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Differences along bonds with isometric transports

The difference of the values `x` and `x'` of a field at the two ends of a bond of length `a` is
`a⁻¹ (T x' - x)`, where the linear isometry `T` transports the value at the far end to the near one.

## Main definitions

* `LinearIsometry.covDiff T a x x'`: the covariant difference `a⁻¹ (T x' - x)`.
* `LinearIsometry.bondDiff T a src tgt g`: the covariant differences of a field `g`.

## Main statements

* `LinearIsometry.norm_covDiff`: the norm of a covariant difference.
* `LinearIsometry.mul_norm_map_sub_le_rpow`: a Hölder quotient over points at a distance of at
  least `a` is bounded by the supremum.

## Implementation notes

A field is a function on an arbitrary type `ι`. An index `p : δ` of a difference has the near point
`src p`, the far point `tgt p` and the transport `T p`; trivial transports are the case
`LinearIsometry.id`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Operator/LinearIsometry.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:product-field`, for the use of the differences and of
  the Hölder quotient.
-/

public section

namespace LinearIsometry

variable {𝕜 E F ι δ : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The covariant difference `a⁻¹ (T x' - x)` of the values `x` and `x'` at the ends of a bond of
length `a` with the transport `T`. -/
@[expose] def covDiff (T : E →ₗᵢ[𝕜] F) (a : 𝕜) (x : F) (x' : E) : F :=
  a⁻¹ • (T x' - x)

/-- The norm of a covariant difference is `‖a‖⁻¹ ‖T x' - x‖`. -/
theorem norm_covDiff (T : E →ₗᵢ[𝕜] F) (a : 𝕜) (x : F) (x' : E) :
    ‖T.covDiff a x x'‖ = ‖a‖⁻¹ * ‖T x' - x‖ := by
  rw [covDiff, norm_smul, norm_inv]

/-- The covariant differences of the field `g` along the bonds from `src p` to `tgt p`, with the
transports `T p`. -/
@[expose] def bondDiff (T : δ → E →ₗᵢ[𝕜] E) (a : 𝕜) (src tgt : δ → ι) (g : ι → E) (p : δ) : E :=
  (T p).covDiff a (g (src p)) (g (tgt p))

/-- The covariant difference of the field `g` at the index `p`. -/
theorem bondDiff_apply (T : δ → E →ₗᵢ[𝕜] E) (a : 𝕜) (src tgt : δ → ι) (g : ι → E) (p : δ) :
    bondDiff T a src tgt g p = (T p).covDiff a (g (src p)) (g (tgt p)) := rfl

/-- **A Hölder quotient at points of distance at least the spacing.** Two values `D` and `D'` with
`w ‖D‖, w ‖D'‖ ≤ M` have, at a distance `d ≥ a`, a Hölder quotient of exponent `β` at the scale `c`
of at most `2 (c / a)^β M`. -/
theorem mul_norm_map_sub_le_rpow (S : E →ₗᵢ[𝕜] F) {a c d w M β : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : a ≤ d) (hw : 0 ≤ w) (hβ : 0 ≤ β) {D : F} {D' : E} (hD : w * ‖D‖ ≤ M)
    (hD' : w * ‖D'‖ ≤ M) :
    w * ‖S D' - D‖ ≤ 2 * (c / a) ^ β * M * (d / c) ^ β := by
  have hM : 0 ≤ M := (by positivity : 0 ≤ w * ‖D‖).trans hD
  have h₁ : 1 ≤ (c / a) ^ β * (d / c) ^ β := by
    rw [← Real.mul_rpow (by positivity) (div_nonneg (ha.le.trans hd) hc.le)]
    refine Real.one_le_rpow ?_ hβ
    rwa [div_mul_div_cancel₀' hc.ne', one_le_div ha]
  calc w * ‖S D' - D‖ ≤ w * (‖D'‖ + ‖D‖) := by
        gcongr
        exact (norm_sub_le _ _).trans_eq (by rw [S.norm_map])
    _ ≤ 2 * M * 1 := by linarith
    _ ≤ 2 * M * ((c / a) ^ β * (d / c) ^ β) := by gcongr
    _ = _ := by ring

end LinearIsometry
