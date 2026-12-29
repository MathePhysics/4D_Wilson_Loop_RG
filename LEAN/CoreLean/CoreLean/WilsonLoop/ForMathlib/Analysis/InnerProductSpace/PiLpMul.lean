module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pointwise products as operators on `ℓ²` functions

A bounded function `c` on a finite set and bounded bilinear maps `β_d` define the operator
`f ↦ (d ↦ β_d(c(d), f(d)))` on the `ℓ²` functions.  Its norm is at most `sup ‖β_d‖ sup |c|`,
whatever the number of the points.

## Main definitions

* `PiLp.pointwiseL β`: the map `c ↦ (f ↦ (d ↦ β_d(c(d), f(d))))`, as a continuous linear map.

## Main statements

* `PiLp.norm_pointwiseL_le`: its norm is at most `sup ‖β_d‖`.
-/

@[expose] public section

noncomputable section

namespace PiLp

variable {𝕜 D U V W : Type*} [NontriviallyNormedField 𝕜] [Fintype D] [NormedAddCommGroup U]
  [NormedSpace 𝕜 U] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

/-- The bound of the pointwise product of a bounded function and an `ℓ²` function. -/
theorem norm_toLp_bilinear_le (β : D → U →L[𝕜] V →L[𝕜] W) (c : D → U)
    (f : PiLp 2 fun _ : D ↦ V) :
    ‖(WithLp.toLp 2 fun d ↦ β d (c d) (f d) : PiLp 2 fun _ : D ↦ W)‖ ≤ ‖β‖ * ‖c‖ * ‖f‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [← mul_pow]
  gcongr
  refine ((β d).le_opNorm₂ _ _).trans ?_
  gcongr
  · exact norm_le_pi_norm β d
  · exact norm_le_pi_norm c d

/-- **The pointwise product `c ↦ (f ↦ (d ↦ β_d(c(d), f(d))))`** of the bounded functions and the
`ℓ²` functions on a finite set, for bounded bilinear maps `β_d`. -/
def pointwiseL (β : D → U →L[𝕜] V →L[𝕜] W) :
    (D → U) →L[𝕜] PiLp 2 (fun _ : D ↦ V) →L[𝕜] PiLp 2 fun _ : D ↦ W :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun (c : D → U) (f : PiLp 2 fun _ : D ↦ V) ↦
        (WithLp.toLp 2 fun d ↦ β d (c d) (f d) : PiLp 2 fun _ : D ↦ W))
      (fun _ _ _ ↦ PiLp.ext fun _ ↦ by simp) (fun _ _ _ ↦ PiLp.ext fun _ ↦ by simp)
      (fun _ _ _ ↦ PiLp.ext fun _ ↦ by simp) fun _ _ _ ↦ PiLp.ext fun _ ↦ by simp) ‖β‖
    (norm_toLp_bilinear_le β)

@[simp]
theorem pointwiseL_apply_apply (β : D → U →L[𝕜] V →L[𝕜] W) (c : D → U)
    (f : PiLp 2 fun _ : D ↦ V) (d : D) : pointwiseL β c f d = β d (c d) (f d) :=
  rfl

theorem norm_pointwiseL_le (β : D → U →L[𝕜] V →L[𝕜] W) : ‖pointwiseL β‖ ≤ ‖β‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg _) _

end PiLp
