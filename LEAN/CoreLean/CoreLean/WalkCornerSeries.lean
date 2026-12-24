/-
The series of the block inverse on a corner (BALABAN_CORE.tex, the proof of the statements of `thm:walks` on the block
inverse, "the series"): if `XC₀E = E - RE` for a projection `E` with `EC₀E = C₀E`, then `A' = XE + (1 - E)` and
`C₀' = C₀E + (1 - E)` satisfy `A'C₀' = 1 - RE`; with `‖RE‖ < 1` the operator `A'` is invertible with the inverse
`C₀'Σ_n(RE)ⁿ` (`inverse_of_remainder`), and `A'^{-1}` restricted to the corner inverts `X` there.

* `corner_identity`, `corner_series`, `corner_inverse_spec`.
-/
module

public import CoreLean.WalkIdentities

@[expose] public section

open Finset

namespace CoreLean
namespace WalkIdentities

section Corner

variable {R : Type*} [Ring R]

/-- **The identity on the whole space**: `(XE + 1 - E)(C₀E + 1 - E) = 1 - RE`. -/
theorem corner_identity (X C₀ Rm E : R) (hE : E * E = E) (hC : E * C₀ * E = C₀ * E)
    (hId : X * C₀ * E = E - Rm * E) :
    (X * E + (1 - E)) * (C₀ * E + (1 - E)) = 1 - Rm * E := by
  have h1 : X * E * (C₀ * E) = E - Rm * E := by
    calc X * E * (C₀ * E) = X * (E * C₀ * E) := by noncomm_ring
      _ = X * (C₀ * E) := by rw [hC]
      _ = E - Rm * E := by rw [← mul_assoc, hId]
  have h2 : X * E * (1 - E) = 0 := by
    calc X * E * (1 - E) = X * (E - E * E) := by noncomm_ring
      _ = 0 := by rw [hE, sub_self, mul_zero]
  have h3 : (1 - E) * (C₀ * E) = 0 := by
    calc (1 - E) * (C₀ * E) = (1 - E) * (E * C₀ * E) := by rw [hC]
      _ = (E - E * E) * C₀ * E := by noncomm_ring
      _ = 0 := by rw [hE, sub_self, zero_mul, zero_mul]
  have h4 : (1 - E) * (1 - E) = 1 - E := by
    calc (1 - E) * (1 - E) = 1 - E - E + E * E := by noncomm_ring
      _ = 1 - E := by rw [hE]; abel
  calc (X * E + (1 - E)) * (C₀ * E + (1 - E))
      = X * E * (C₀ * E) + X * E * (1 - E) + (1 - E) * (C₀ * E) + (1 - E) * (1 - E) := by noncomm_ring
    _ = 1 - Rm * E := by rw [h1, h2, h3, h4]; abel

end Corner

section CornerSeries

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **The series on the corner**: `A' = XE + 1 - E` is invertible with the inverse `(C₀E + 1 - E)Σ_n(RE)ⁿ`. -/
theorem corner_series (X C₀ Rm E : V →L[ℂ] V) (hE : E * E = E) (hC : E * C₀ * E = C₀ * E)
    (hId : X * C₀ * E = E - Rm * E) (hR : ‖Rm * E‖ < 1) :
    IsUnit (X * E + (1 - E)) ∧
      Ring.inverse (X * E + (1 - E)) = (C₀ * E + (1 - E)) * ∑' n : ℕ, (Rm * E) ^ n :=
  inverse_of_remainder _ _ _ (corner_identity X C₀ Rm E hE hC hId) hR

/-- The block-inverse series converges in operator norm on the data corner. -/
theorem corner_series_compressed (X C₀ Rm E : V →L[ℂ] V) (hE : E * E = E)
    (hC : E * C₀ * E = C₀ * E) (hId : X * C₀ * E = E - Rm * E) (hR : ‖Rm * E‖ < 1) :
    IsUnit (X * E + (1 - E)) ∧
      HasSum (fun n : ℕ => C₀ * E * (Rm * E) ^ n * E)
        (E * Ring.inverse (X * E + (1 - E)) * E) := by
  obtain ⟨hA, hinv⟩ := corner_series X C₀ Rm E hE hC hId hR
  have hzero : E * (1 - E) = 0 := by rw [mul_sub, mul_one, hE, sub_self]
  have hinit : E * (C₀ * E + (1 - E)) = C₀ * E := by
    rw [mul_add, hzero, add_zero, ← mul_assoc, hC]
  refine ⟨hA, ?_⟩
  rw [hinv, ← mul_assoc E, hinit]
  exact (((summable_geometric_of_norm_lt_one hR).hasSum).mul_left (C₀ * E)).mul_right E

/-- **The inverse on the corner**: `X(EA'^{-1}E) = E` when `X = EX` (the values of `X` are data). -/
theorem corner_inverse_spec (X E : V →L[ℂ] V) (hE : E * E = E) (hXE : E * X = X) (hA : IsUnit (X * E + (1 - E))) :
    X * (E * Ring.inverse (X * E + (1 - E)) * E) = E := by
  have h1 : (X * E + (1 - E)) * Ring.inverse (X * E + (1 - E)) = 1 := Ring.mul_inverse_cancel _ hA
  set B := Ring.inverse (X * E + (1 - E))
  -- multiply `A'B = 1` by `E` on both sides
  have h2 : E * ((X * E + (1 - E)) * B) * E = E := by rw [h1, mul_one, hE]
  have h3 : E * (X * E + (1 - E)) = X * E := by
    calc E * (X * E + (1 - E)) = E * X * E + (E - E * E) := by noncomm_ring
      _ = X * E := by rw [hXE, hE, sub_self, add_zero]
  calc X * (E * B * E) = X * E * B * E := by noncomm_ring
    _ = E * (X * E + (1 - E)) * B * E := by rw [h3]
    _ = E * ((X * E + (1 - E)) * B) * E := by noncomm_ring
    _ = E := h2

end CornerSeries

end WalkIdentities
end CoreLean
