module

public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary
import CoreLean.RelativeAverageReduce

/-!
# The gauge group in the unitary matrices, and the chart `h ↦ e^{ih}`

The estimates for the unitary elements of a C⋆-ring are applied to the elements of the gauge group
through the inclusion `GaugeGroup.toUnitary`. The chart `h ↦ e^{ih}` is equivariant for the adjoint
action, which preserves the self-adjoint matrices for a unitary matrix, and its inverse is Lipschitz
on `‖h‖ ≤ 1/2`.

## Main definitions

* `GaugeGroup.toUnitary`: the inclusion of the gauge group into the unitary matrices.

## Main statements

* `expU_I_smul_Ad`: `e^{i Ad_u h} = u e^{ih} u⁻¹`.
* `isSelfAdjoint_Ad`: `Ad_u h` is self-adjoint for a unitary `u` and a self-adjoint `h`.
* `norm_sub_le_norm_expU_sub_expU`: `‖h - k‖ ≤ 12 ‖e^{ih} - e^{ik}‖` on the chart.

## References

* Core (`BALABAN_CORE.tex`), `lem:norms`, `lem:logarithm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The inclusion of the gauge group into the unitary matrices. -/
def GaugeGroup.toUnitary (G : GaugeGroup N) : G.carrier →* _root_.unitary Mat where
  toFun g := ⟨(g : GLN), G.unitary g g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem GaugeGroup.coe_toUnitary (G : GaugeGroup N) (g : G.carrier) :
    (G.toUnitary g : Mat) = ((g : GLN) : Mat) := rfl

namespace WilsonLoop

open LatticePaths RelativeAverage

/-- `e^{i Ad_u h} = u e^{ih} u⁻¹`. -/
theorem expU_I_smul_Ad (u : GLN) (h : Mat) :
    expU (Complex.I • Ad u h) = u * expU (Complex.I • h) * u⁻¹ := by
  rw [expU_conj, Ad_smul]

/-- `Ad_u h` is self-adjoint for a unitary `u` and a self-adjoint `h`. -/
theorem isSelfAdjoint_Ad {u : GLN} (hu : IsU u) {h : Mat} (hh : IsSelfAdjoint h) :
    IsSelfAdjoint (Ad u h) := by
  rw [Ad, inv_val_eq_star hu]
  exact hh.conjugate _

/-- On the chart `‖h‖ ≤ 1/2` of self-adjoint matrices, `h` is a Lipschitz function of `e^{ih}`. -/
theorem norm_sub_le_norm_expU_sub_expU {h k : Mat} (hsa : IsSelfAdjoint h) (ksa : IsSelfAdjoint k)
    (hh : ‖h‖ ≤ 1 / 2) (hk : ‖k‖ ≤ 1 / 2) :
    ‖h - k‖ ≤ 12 * ‖((expU (Complex.I • h) : GLN) : Mat) - expU (Complex.I • k)‖ := by
  have hlog {X : Mat} (hX : ‖X‖ ≤ 1 / 2) :
      LogM ((expU (Complex.I • X) : GLN) : Mat) = Complex.I • X := by
    rw [expU_val, LogM_exp (by rw [norm_I_smul]; linarith [Real.log_two_gt_d9])]
  have h := LogM_lip ((norm_expU_I_smul_sub_one_le hsa).trans hh)
    ((norm_expU_I_smul_sub_one_le ksa).trans hk)
  rwa [hlog hh, hlog hk, ← smul_sub, norm_I_smul] at h

end WilsonLoop

end CoreLean
