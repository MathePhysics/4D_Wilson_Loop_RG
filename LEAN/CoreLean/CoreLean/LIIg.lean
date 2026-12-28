module

public import CoreLean.WalkGpUnit
public import CoreLean.PrincipalMatrixLogarithm
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIg: the covariance of the principal logarithm

`log(gWg⁻¹) = g(log W)g⁻¹` for the principal logarithm `∫₀¹(W − 1)(1 + t(W − 1))⁻¹dt`: the integrand is conjugated
(`Ring.inverse` commutes with the conjugation by a unit), and the conjugation is a continuous linear equivalence,
which commutes with the interval integral.
* `ringInverse_conj`, `principalLog_Ad`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Logarithm

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem ringInverse_conj (g : Matˣ) (X : Mat) :
    Ring.inverse ((g : Mat) * X * ((g⁻¹ : Matˣ) : Mat)) = (g : Mat) * Ring.inverse X * ((g⁻¹ : Matˣ) : Mat) := by
  by_cases hX : IsUnit X
  · obtain ⟨v, rfl⟩ := hX
    have e : (g : Mat) * (v : Mat) * ((g⁻¹ : Matˣ) : Mat) = ((g * v * g⁻¹ : Matˣ) : Mat) := by
      simp only [Units.val_mul]
    rw [e, Ring.inverse_unit, Ring.inverse_unit]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  · have hX' : ¬ IsUnit ((g : Mat) * X * ((g⁻¹ : Matˣ) : Mat)) := by
      intro h
      apply hX
      have e : X = ((g⁻¹ : Matˣ) : Mat) * ((g : Mat) * X * ((g⁻¹ : Matˣ) : Mat)) * (g : Mat) := by
        simp only [← mul_assoc, Units.inv_mul, one_mul]
        rw [mul_assoc, Units.inv_mul, mul_one]
      rw [e]
      exact ((Units.isUnit _).mul h).mul (Units.isUnit _)
    rw [Ring.inverse_non_unit _ hX', Ring.inverse_non_unit _ hX, mul_zero, zero_mul]

/-- **`log(Ad_gW) = Ad_g log W`.** -/
theorem principalLog_Ad (g : Matˣ) (W : Mat) :
    principalLog ((g : Mat) * W * ((g⁻¹ : Matˣ) : Mat)) =
      (g : Mat) * principalLog W * ((g⁻¹ : Matˣ) : Mat) := by
  let E : Mat ≃L[ℂ] Mat :=
    { toFun := fun X => (g : Mat) * X * ((g⁻¹ : Matˣ) : Mat)
      map_add' := fun X Y => by simp only [mul_add, add_mul]
      map_smul' := fun c X => by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
      invFun := fun X => ((g⁻¹ : Matˣ) : Mat) * X * (g : Mat)
      left_inv := fun X => by
        simp only [← mul_assoc, Units.inv_mul, one_mul]
        rw [mul_assoc, Units.inv_mul, mul_one]
      right_inv := fun X => by
        simp only [← mul_assoc, Units.mul_inv, one_mul]
        rw [mul_assoc, Units.mul_inv, mul_one]
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have hint : ∀ t : ℝ, ((g : Mat) * W * ((g⁻¹ : Matˣ) : Mat) - 1) *
      Ring.inverse (1 + t • ((g : Mat) * W * ((g⁻¹ : Matˣ) : Mat) - 1)) =
      E ((W - 1) * Ring.inverse (1 + t • (W - 1))) := by
    intro t
    have e1 : (g : Mat) * W * ((g⁻¹ : Matˣ) : Mat) - 1 = (g : Mat) * (W - 1) * ((g⁻¹ : Matˣ) : Mat) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    have e2 : (1 : Mat) + t • ((g : Mat) * (W - 1) * ((g⁻¹ : Matˣ) : Mat)) =
        (g : Mat) * (1 + t • (W - 1)) * ((g⁻¹ : Matˣ) : Mat) := by
      rw [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc]
    rw [e1, e2, ringInverse_conj]
    show _ = (g : Mat) * ((W - 1) * Ring.inverse (1 + t • (W - 1))) * ((g⁻¹ : Matˣ) : Mat)
    simp only [mul_assoc]
    rw [← mul_assoc ((g⁻¹ : Matˣ) : Mat) (g : Mat), Units.inv_mul, one_mul]
  unfold principalLog
  simp_rw [hint]
  rw [intervalIntegral, intervalIntegral, E.integral_comp_comm, E.integral_comp_comm, ← map_sub]
  rfl

end Logarithm
end CoreLean

end
