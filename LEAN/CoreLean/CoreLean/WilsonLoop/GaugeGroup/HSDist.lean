module

public import CoreLean.BlockHolonomies

/-!
# Normalised Hilbert–Schmidt distance on a gauge group

## Main definition

* `CoreLean.GaugeGroup.hsDist` is the distance `|a b⁻¹ - 1|` used to compare transports
  in the proof of Core `lem:box-gauges`(ii).

## Main statements

* `hsDist_eq_hs_sub` identifies it with the normalised Hilbert–Schmidt norm of `a - b`.
* `hsDist_mul_left`, `hsDist_mul_right` and `hsDist_inv_inv` give invariance under
  translations and inversion.
* `hsDist_triangle` and `hsDist_mul_mul_le` compare transports and their products.

## Implementation notes

The quotient formula makes the distance definitionally equal to the expression in the
Core. It also lets us apply the inequalities of `BlockHolonomies` for inversion,
conjugation and products directly.
No metric instance is installed on the carrier.

## References

* Core, `lem:norms`(i)–(ii), `lem:box-gauges`(ii).
-/

@[expose] public section

namespace CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Normalised Hilbert–Schmidt distance on `G`, in the form used in `lem:box-gauges`(ii). -/
noncomputable def hsDist (a b : G.carrier) : ℝ :=
  hs ((((a * b⁻¹ : G.carrier) : GLN) : Mat) - 1)

/-- Right multiplication by `b` takes `a b⁻¹ - 1` to `a - b` and preserves its
Hilbert–Schmidt norm (Core, `lem:norms`(ii)). -/
theorem hsDist_eq_hs_sub (a b : G.carrier) :
    hsDist a b = hs (((a : GLN) : Mat) - ((b : GLN) : Mat)) := by
  have h := hs_unitary_mul 1 ((b : GLN) : Mat) ((((a * b⁻¹ : G.carrier) : GLN) : Mat) - 1)
    (one_mem _) (G.unitary _ b.2)
  rw [one_mul, sub_mul, one_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel_right] at h
  exact h.symm

@[simp]
theorem hsDist_self (a : G.carrier) : hsDist a a = 0 := by
  rw [hsDist_eq_hs_sub, sub_self, CoreLean.SupportCont.hs_zero]

theorem hsDist_nonneg (a b : G.carrier) : 0 ≤ hsDist a b := hs_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- The distance separates points by the operator norm bound in Core `lem:norms`(i). -/
@[simp]
theorem hsDist_eq_zero {a b : G.carrier} : hsDist a b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hsDist_self _⟩
  rw [hsDist_eq_hs_sub] at h
  have hle := opNorm_le_sqrt_mul_hs (((a : GLN) : Mat) - ((b : GLN) : Mat))
  rw [h, mul_zero] at hle
  exact Subtype.ext (Units.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hle)))

theorem hsDist_comm (a b : G.carrier) : hsDist a b = hsDist b a := by
  rw [hsDist, hsDist, show b * a⁻¹ = (a * b⁻¹)⁻¹ by group]
  exact (BlockHolonomies.hs_inv_sub_one (G.unitary _ (a * b⁻¹).2)).symm

@[simp]
theorem hsDist_one_right (a : G.carrier) : hsDist a 1 = hs (((a : GLN) : Mat) - 1) := by
  rw [hsDist_eq_hs_sub, Subgroup.coe_one, Units.val_one]

/-- The triangle inequality for the distance of Core `lem:box-gauges`(ii). -/
theorem hsDist_triangle (a b c : G.carrier) :
    hsDist a c ≤ hsDist a b + hsDist b c := by
  rw [hsDist, hsDist, hsDist, show a * c⁻¹ = a * b⁻¹ * (b * c⁻¹) by group]
  exact BlockHolonomies.hs_mul_sub_one (G.unitary _ (b * c⁻¹).2)

/-- Left invariance of the Hilbert–Schmidt distance (Core, `lem:norms`(ii)). -/
@[simp]
theorem hsDist_mul_left (a b c : G.carrier) : hsDist (a * b) (a * c) = hsDist b c := by
  rw [hsDist, show a * b * (a * c)⁻¹ = (a⁻¹)⁻¹ * (b * c⁻¹) * a⁻¹ by group]
  exact BlockHolonomies.hs_conj_sub_one (V := ((b * c⁻¹ : G.carrier) : GLN))
    (G.unitary _ (a⁻¹).2)

/-- Right invariance of the Hilbert–Schmidt distance (Core, `lem:norms`(ii)). -/
@[simp]
theorem hsDist_mul_right (a b c : G.carrier) : hsDist (a * c) (b * c) = hsDist a b := by
  rw [hsDist, show a * c * (b * c)⁻¹ = a * b⁻¹ by group]
  rfl

/-- Reversing both paths preserves the distance between transports (Core, `lem:norms`(ii)). -/
@[simp]
theorem hsDist_inv_inv (a b : G.carrier) : hsDist a⁻¹ b⁻¹ = hsDist a b := by
  rw [← hsDist_mul_left a, ← hsDist_mul_right _ _ b, mul_inv_cancel, one_mul,
    inv_mul_cancel_right, hsDist_comm]

/-- Distance between products of two transports (Core, `lem:box-gauges`(ii)). -/
theorem hsDist_mul_mul_le (a b c d : G.carrier) :
    hsDist (a * b) (c * d) ≤ hsDist a c + hsDist b d := by
  simpa only [hsDist_mul_right, hsDist_mul_left] using hsDist_triangle (a * b) (c * b) (c * d)

end CoreLean.GaugeGroup
