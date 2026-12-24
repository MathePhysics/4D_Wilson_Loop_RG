/-
`eq:first-remainder` of BALABAN_CORE.tex in the compressed form (`thm:walks`(i) for `G` on `1`-forms with values in the
Lie algebra): with the projection `π` of the compression (the indicator of the bonds of the Dirichlet domain times
`π_𝔤`), the locality and the local inverse hold after `π` only, `πh_□A_sG_□h_□ = πh_□A_{s,□}G_□h_□` and
`πh_□(A_{s,□} - P_{s,□})G_□h_□ = πh_□²`, and give `π(A_s - P_s)G_0 = π - πR_G`; the series follows on the range of
`π` (`inverse_of_remainder`).

* `first_remainder_cube_P`, `first_remainder_G_P`.
-/
module

public import CoreLean.WalkIdentities

@[expose] public section

open Finset

namespace CoreLean
namespace WalkIdentities

section Algebra

variable {R : Type*} [Ring R] {D : Type*} [Fintype D]

/-- **One cube of `eq:first-remainder` after the projection.** -/
theorem first_remainder_cube_P (P A Pp Aq Pq h G : R) (hloc : P * (h * A * G * h) = P * (h * Aq * G * h))
    (hinv : P * (h * (Aq - Pq) * G * h) = P * (h * h)) :
    P * ((A - Pp) * (h * G * h)) = P * (h * h - Wfac A Pp Pq h * G * h) := by
  have e : h * h - Wfac A Pp Pq h * G * h =
      (A - Pp) * (h * G * h) - (h * (Aq - Pq) * G * h - h * h) - (h * A * G * h - h * Aq * G * h) := by
    unfold Wfac; noncomm_ring
  rw [e]
  have e2 : P * ((A - Pp) * (h * G * h) - (h * (Aq - Pq) * G * h - h * h) - (h * A * G * h - h * Aq * G * h)) =
      P * ((A - Pp) * (h * G * h)) - (P * (h * (Aq - Pq) * G * h) - P * (h * h)) -
        (P * (h * A * G * h) - P * (h * Aq * G * h)) := by noncomm_ring
  rw [e2, hinv, hloc, sub_self, sub_self, sub_zero, sub_zero]

/-- **`eq:first-remainder` after the projection**: `π(A_s - P_s)G_0 = π - πR_G`. -/
theorem first_remainder_G_P (P A Pp : R) (Aq Pq h G : D → R)
    (hloc : ∀ q, P * (h q * A * G q * h q) = P * (h q * Aq q * G q * h q))
    (hinv : ∀ q, P * (h q * (Aq q - Pq q) * G q * h q) = P * (h q * h q)) (hpart : ∑ q, h q * h q = 1) :
    P * ((A - Pp) * G0 h G) = P - P * RG A Pp Pq h G := by
  unfold G0 RG
  calc P * ((A - Pp) * ∑ q, h q * G q * h q) = ∑ q, P * ((A - Pp) * (h q * G q * h q)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ q, (P * (h q * h q) - P * (Wfac A Pp (Pq q) (h q) * G q * h q)) := Finset.sum_congr rfl fun q _ => by
        rw [first_remainder_cube_P P A Pp (Aq q) (Pq q) (h q) (G q) (hloc q) (hinv q), mul_sub]
    _ = ∑ q, P * (h q * h q) - ∑ q, P * (Wfac A Pp (Pq q) (h q) * G q * h q) := Finset.sum_sub_distrib _ _
    _ = _ := by rw [← Finset.mul_sum, hpart, mul_one, ← Finset.mul_sum]

end Algebra

end WalkIdentities
end CoreLean
