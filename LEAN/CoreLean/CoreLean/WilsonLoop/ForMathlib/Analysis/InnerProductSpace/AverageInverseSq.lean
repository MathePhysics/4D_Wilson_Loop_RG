module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The average of the squared inverse of an operator, `Q T⁻² Q^*`

For an operator `T` of a finite-dimensional inner product space `E` and a linear map `Q : E → F`,
an average, this file defines the operator `LinearMap.averageInverseSq T Q = Q T⁻¹ T⁻¹ Q^*` of `F`.
For `T = Δ'_𝖺` and the average `Q'` of the `0`-forms it is the operator `Q' G'² Q'^*`,
`G' = Δ'_𝖺⁻¹`, of the projection `R = 1 - G' Q'^* (Q' G'² Q'^*)⁻¹ Q' G'` of Core
`def:operators`(iii), whose inverse is the "block inverse" of Core `thm:propagators`(vii).

It is the covariance of the average for `T²`
(`LinearMap.averageInverseSq_eq_averageCovariance`), whether or not `T` is invertible, so that its
properties are those of `LinearMap.averageCovariance`.  For `T` symmetric `T²` is positive, and
`Q T⁻² Q^*` is invertible for `T` invertible and `Q` onto.

## Main definitions

* `LinearMap.averageInverseSq`.

## Main statements

* `LinearMap.averageInverseSq_eq_averageCovariance`: `Q T⁻² Q^*` is `Q (T²)⁻¹ Q^*`.
* `LinearMap.ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul`:
  `T⁻¹ Q^* (Q T⁻² Q^*)⁻¹ Q T⁻¹` does not depend on the scale of `T`.
* `LinearMap.IsSymmetric.averageInverseSq_eq_comp_adjoint`: for `T` symmetric it is `B B^*`,
  `B = Q T⁻¹`.
* `LinearMap.IsSymmetric.isPositive_averageInverseSq`,
  `LinearMap.IsSymmetric.isUnit_averageInverseSq`: it is positive for `T` symmetric, and
  invertible for `T` invertible and `Q` onto.

## References

* Core (`BALABAN_CORE.tex`) `def:operators`(iii), `thm:propagators`(i), (vii).
-/

@[expose] public section

open Function
open scoped Ring

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The average of the squared inverse** `Q T⁻¹ T⁻¹ Q^*`: the operator `Q' G'² Q'^*` of Core
`def:operators`(iii), for `T = Δ'_𝖺`, `G' = T⁻¹` and `Q = Q'`. -/
def averageInverseSq (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) : F →ₗ[𝕜] F :=
  Q ∘ₗ T⁻¹ʳ ∘ₗ T⁻¹ʳ ∘ₗ Q.adjoint

/-- **`Q T⁻² Q^*` is the covariance of the average for `T²`** (`LinearMap.averageCovariance`): the
inverse of `T²` is `T⁻¹ T⁻¹`, also where both are `0`. -/
theorem averageInverseSq_eq_averageCovariance (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    T.averageInverseSq Q = (T ∘ₗ T).averageCovariance Q := by
  rw [averageInverseSq, averageCovariance, ← Module.End.mul_eq_comp T T,
    Ring.mul_inverse_rev' (Commute.refl T)]
  rfl

/-- `Q T⁻² Q^*` for `c T` is `(c c)⁻¹` times that for `T`, `c ≠ 0`. -/
theorem averageInverseSq_smul {c : 𝕜} (hc : c ≠ 0) (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    (c • T).averageInverseSq Q = (c * c)⁻¹ • T.averageInverseSq Q := by
  rw [averageInverseSq_eq_averageCovariance, averageInverseSq_eq_averageCovariance, smul_comp,
    comp_smul, smul_smul, averageCovariance_smul (mul_ne_zero hc hc)]

/-- **`T⁻¹ Q^* (Q T⁻² Q^*)⁻¹ Q T⁻¹` does not change when `T` is multiplied by `c ≠ 0`**: the term
`G' Q'^* (Q' G'² Q'^*)⁻¹ Q' G'` of the projection `R` of Core `def:operators`(iii) does not depend
on the units of `Δ'_𝖺` (`LinearMap.smul_comp_comp_ringInverse_comp_comp_smul`). -/
theorem ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul {c : 𝕜} (hc : c ≠ 0)
    (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    (c • T)⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ ((c • T).averageInverseSq Q)⁻¹ʳ ∘ₗ Q ∘ₗ (c • T)⁻¹ʳ =
      T⁻¹ʳ ∘ₗ Q.adjoint ∘ₗ (T.averageInverseSq Q)⁻¹ʳ ∘ₗ Q ∘ₗ T⁻¹ʳ := by
  rw [averageInverseSq, averageInverseSq, Ring.inverse_smul hc]
  exact smul_comp_comp_ringInverse_comp_comp_smul _ _ _ (inv_ne_zero hc)

variable {T : E →ₗ[𝕜] E}

/-- The square of a symmetric operator is positive. -/
theorem IsSymmetric.isPositive_comp_self (hT : T.IsSymmetric) : (T ∘ₗ T).IsPositive := by
  simpa only [hT.adjoint_eq] using isPositive_adjoint_comp_self T

/-- **`Q T⁻² Q^*` is `B B^*` for `B = Q T⁻¹`**, `T` symmetric. -/
theorem IsSymmetric.averageInverseSq_eq_comp_adjoint (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    T.averageInverseSq Q = (Q ∘ₗ T⁻¹ʳ) ∘ₗ (Q ∘ₗ T⁻¹ʳ).adjoint := by
  rw [adjoint_comp, hT.ringInverse.adjoint_eq]
  rfl

/-- **`Q T⁻² Q^*` is positive** for `T` symmetric (Core `thm:propagators`(i)). -/
theorem IsSymmetric.isPositive_averageInverseSq (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    (T.averageInverseSq Q).IsPositive :=
  averageInverseSq_eq_averageCovariance T Q ▸ hT.isPositive_comp_self.averageCovariance Q

/-- **`Q T⁻² Q^*` is invertible** for `T` symmetric and invertible and `Q` onto (Core
`thm:propagators`(i)). -/
theorem IsSymmetric.isUnit_averageInverseSq (hT : T.IsSymmetric) (hTu : IsUnit T) {Q : E →ₗ[𝕜] F}
    (hQ : Surjective Q) : IsUnit (T.averageInverseSq Q) :=
  averageInverseSq_eq_averageCovariance T Q ▸
    hT.isPositive_comp_self.isUnit_averageCovariance (hTu.mul hTu) hQ

end LinearMap
