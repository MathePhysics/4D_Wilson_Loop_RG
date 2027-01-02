module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Groups with a bi-invariant metric — products, conjugations, unitary groups

Mathlib's `dist_mul_mul_le` is stated for commutative seminormed groups. It holds for every group
whose left and right translations are isometries, for instance for the unitary elements of a
C⋆-ring with the metric of the norm.

## Main statements

* `dist_mul_mul_le_add`: `d(a b, a' b') ≤ d(a, a') + d(b, b')`.
* `dist_mul_mul_inv_le`: `d(a x b⁻¹, a' x b'⁻¹) ≤ d(a, a') + d(b, b')`.
* `dist_conj_conj_le`: `d(a x a⁻¹, b y b⁻¹) ≤ 2 d(a, b) + d(x, y)`.
* `Unitary.instIsIsometricSMulSelf`, `Unitary.instIsIsometricSMulMulOpposite`: the translations of
  the unitary elements of a C⋆-ring are isometries.

Mathlib candidates, for `Mathlib/Topology/MetricSpace/IsometricSMul.lean` and
`Mathlib/Analysis/CStarAlgebra/Basic.lean`.
-/

public section

section Group

variable {M : Type*} [Group M] [PseudoMetricSpace M] [IsIsometricSMul M M]
  [IsIsometricSMul Mᵐᵒᵖ M]

/-- Products are as close as their factors, for a bi-invariant metric. -/
theorem dist_mul_mul_le_add (a b a' b' : M) :
    dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  simpa using dist_triangle (a * b) (a' * b) (a' * b')

/-- Changing the outer factors of `a x b⁻¹` costs their distances, for a bi-invariant metric. -/
theorem dist_mul_mul_inv_le (a a' b b' x : M) :
    dist (a * x * b⁻¹) (a' * x * b'⁻¹) ≤ dist a a' + dist b b' := by
  simpa using dist_mul_mul_le_add (a * x) b⁻¹ (a' * x) b'⁻¹

/-- Conjugates are as close as the conjugated elements, up to twice the distance of the conjugating
elements, for a bi-invariant metric. -/
theorem dist_conj_conj_le (a b x y : M) :
    dist (a * x * a⁻¹) (b * y * b⁻¹) ≤ 2 * dist a b + dist x y := by
  calc dist (a * x * a⁻¹) (b * y * b⁻¹)
      ≤ dist (a * x * a⁻¹) (b * x * b⁻¹) + dist (b * x * b⁻¹) (b * y * b⁻¹) :=
        dist_triangle _ _ _
    _ ≤ (dist a b + dist a b) + dist x y := by
        gcongr
        · exact dist_mul_mul_inv_le a b a b x
        · simp
    _ = _ := by ring

end Group

namespace Unitary

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- Left multiplication by a unitary element is an isometry of the unitary elements. -/
instance instIsIsometricSMulSelf : IsIsometricSMul (unitary A) (unitary A) where
  isometry_smul c := Isometry.of_dist_eq fun x y ↦ by
    simp only [smul_eq_mul, Subtype.dist_eq, Submonoid.coe_mul, dist_eq_norm, ← mul_sub,
      CStarRing.norm_coe_unitary_mul]

/-- Right multiplication by a unitary element is an isometry of the unitary elements. -/
instance instIsIsometricSMulMulOpposite : IsIsometricSMul (unitary A)ᵐᵒᵖ (unitary A) where
  isometry_smul c := Isometry.of_dist_eq fun x y ↦ by
    simp only [MulOpposite.smul_eq_mul_unop, Subtype.dist_eq, Submonoid.coe_mul, dist_eq_norm,
      ← sub_mul, CStarRing.norm_mul_coe_unitary]

omit [CStarRing A] in
/-- The metric of the unitary elements is that of the norm. -/
theorem dist_eq_norm_coe (u v : unitary A) : dist u v = ‖(u : A) - v‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

end Unitary
