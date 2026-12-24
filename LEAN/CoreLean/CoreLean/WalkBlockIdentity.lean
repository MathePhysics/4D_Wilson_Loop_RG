/-
`eq:first-remainder-block` of BALABAN_CORE.tex in the form used on the fine model, where the averages are maps between
the sources and the data and only the operators on the data form a ring: with `X = Q'G'^2Q'^*`, `Y = Q'G'^2_□Q'^*` (the
given averages and the local `G'`), and `X'_□` the local `X_□` carried to the data of the given sequence,
`X(h_□C_□h_□) = h_□² + ((1 - χ_□)Xh_□ + χ_□(X - Y)h_□ + [χ_□X'_□, h_□])C_□h_□`, from `χ_□Yh_□ = χ_□X'_□h_□` (the averages
coincide near the cube), `X'_□C_□h_□ = h_□` (`C_□` inverts `X_□` on the functions supported in the cube), and
`χ_□h_□ = h_□`; summed over the cubes with `Σh_□² = 1`, `XC₀ = 1 - R_C`.

* `RCterm'`, `first_remainder_block_cube'`, `first_remainder_block'`.
-/
module

public import CoreLean.WalkIdentities

@[expose] public section

open Finset

namespace CoreLean
namespace WalkIdentities

section Algebra

variable {R : Type*} [Ring R] {D : Type*} [Fintype D]

/-- The summand of `R_C`, without the sign: `((1 - χ)Xh + χ(X - Y)h + [χX'_□, h])C_□h`. -/
def RCterm' (X Y Xq χ h Cq : R) : R :=
  ((1 - χ) * X * h + χ * (X - Y) * h + (χ * Xq * h - h * (χ * Xq))) * Cq * h

/-- **One cube of `eq:first-remainder-block`.** -/
theorem first_remainder_block_cube' (X Y Xq χ h Cq : R) (hY : χ * Y * h = χ * Xq * h)
    (hX : Xq * Cq * h = h) (hχ : χ * h = h) :
    X * (h * Cq * h) = h * h + RCterm' X Y Xq χ h Cq := by
  have e1 : χ * Y * h * Cq * h = χ * Xq * h * Cq * h := by rw [hY]
  have e2 : h * (χ * Xq) * Cq * h = h * h := by
    calc h * (χ * Xq) * Cq * h = h * χ * (Xq * Cq * h) := by noncomm_ring
      _ = h * (χ * h) := by rw [hX]; noncomm_ring
      _ = h * h := by rw [hχ]
  have e : h * h + RCterm' X Y Xq χ h Cq =
      X * (h * Cq * h) - (χ * Y * h * Cq * h - χ * Xq * h * Cq * h) - (h * (χ * Xq) * Cq * h - h * h) := by
    unfold RCterm'; noncomm_ring
  rw [e, e1, e2, sub_self, sub_self, sub_zero, sub_zero]

/-- **`eq:first-remainder-block`**: `XC₀ = 1 - R_C`, `C₀ = Σ_□h_□C_□h_□`, `R_C = -Σ_□RCterm'`. -/
theorem first_remainder_block' (X : R) (Y Xq χ h Cq : D → R)
    (hY : ∀ q, χ q * Y q * h q = χ q * Xq q * h q) (hX : ∀ q, Xq q * Cq q * h q = h q)
    (hχ : ∀ q, χ q * h q = h q) (hpart : ∑ q, h q * h q = 1) :
    X * G0 h Cq = 1 - -∑ q, RCterm' X (Y q) (Xq q) (χ q) (h q) (Cq q) := by
  rw [sub_neg_eq_add, ← hpart, ← Finset.sum_add_distrib]
  unfold G0
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => first_remainder_block_cube' X (Y q) (Xq q) (χ q) (h q) (Cq q) (hY q) (hX q)
    (hχ q)

/-- **One cube of `eq:first-remainder-block` on a corner**: with a projection `E` on the right (the data supported on
`𝐁`), from `χYhC_□hE = χX'_□hC_□hE`, `χX'_□C_□hE = χhE` (`C_□` inverts `X_□` on the local Dirichlet points, which
contain the points seen by `χ`), and `χh = h`. -/
theorem first_remainder_block_cube_E (X Y Xq χ h Cq E : R) (hY : χ * Y * h * Cq * h * E = χ * Xq * h * Cq * h * E)
    (hX : χ * Xq * Cq * h * E = χ * h * E) (hχ : χ * h = h) :
    X * (h * Cq * h) * E = h * h * E + RCterm' X Y Xq χ h Cq * E := by
  have e2 : h * (χ * Xq) * Cq * h * E = h * h * E := by
    calc h * (χ * Xq) * Cq * h * E = h * (χ * Xq * Cq * h * E) := by noncomm_ring
      _ = h * (χ * h) * E := by rw [hX]; noncomm_ring
      _ = h * h * E := by rw [hχ]
  have e : h * h * E + RCterm' X Y Xq χ h Cq * E =
      X * (h * Cq * h) * E - (χ * Y * h * Cq * h * E - χ * Xq * h * Cq * h * E) -
        (h * (χ * Xq) * Cq * h * E - h * h * E) := by
    unfold RCterm'; noncomm_ring
  rw [e, hY, e2, sub_self, sub_self, sub_zero, sub_zero]

/-- **`eq:first-remainder-block` on a corner**: `XC₀E = E - R_CE`. -/
theorem first_remainder_block_E (X E : R) (Y Xq χ h Cq : D → R)
    (hY : ∀ q, χ q * Y q * h q * Cq q * h q * E = χ q * Xq q * h q * Cq q * h q * E)
    (hX : ∀ q, χ q * Xq q * Cq q * h q * E = χ q * h q * E) (hχ : ∀ q, χ q * h q = h q)
    (hpart : ∑ q, h q * h q = 1) :
    X * G0 h Cq * E = E - (-∑ q, RCterm' X (Y q) (Xq q) (χ q) (h q) (Cq q)) * E := by
  rw [neg_mul, sub_neg_eq_add]
  unfold G0
  rw [Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun q _ => first_remainder_block_cube_E X (Y q) (Xq q) (χ q) (h q) (Cq q) E (hY q)
      (hX q) (hχ q), Finset.sum_add_distrib, ← Finset.sum_mul, hpart, one_mul, Finset.sum_mul]

end Algebra

end WalkIdentities
end CoreLean
