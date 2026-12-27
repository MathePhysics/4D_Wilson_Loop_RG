module

public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The points near an enlargement of the old region

A layer of cubes of `𝗋_{j+1}`, of the side `M R_{j+1} a_{j+1}`, lies between `W_j^{∼k}` and the
complement of `W_j^{∼(k+1)}` (`Label.distGE_oldNbhd`).  So the points within this distance of
`W_j^{∼k}` lie in `W_j^{∼(k+1)}`.  In particular the points within `2 a_{j+1}` do, which is the
distance of two points of the blocks of a bond or of a plaquette of a scale of at most `j + 1`.

## Main statements

* `CoreLean.WilsonLoop.Label.mem_oldNbhd_succ_of_dinf_le`: the distance `M R_{j+1} a_{j+1}`.
* `CoreLean.WilsonLoop.Label.mem_oldNbhd_succ_of_dinf_le_two_mul`: the distance `2 a_{j+1}`.

## References

* Core, `def:treated-components`, `lem:preparatory-geometry`, `def:reduced-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {j k : ℕ}
  {x y : Site C.size}

/-- **The points within `M R_{j+1} a_{j+1}` of `W_j^{∼k}` lie in `W_j^{∼(k+1)}`**: a layer of cubes
of `𝗋_{j+1}` is between `W_j^{∼k}` and the complement of `W_j^{∼(k+1)}`. -/
theorem mem_oldNbhd_succ_of_dinf_le (hj : j < n) (hx : x ∈ ℓ.oldNbhd X j k)
    (hxy : Blocks.dinf x y ≤ C.M * C.R (j + 1) * C.L ^ (j + 1)) : y ∈ ℓ.oldNbhd X j (k + 1) := by
  by_contra hy
  have h := distGE_oldNbhd hj k 1 x hx y (mem_compl.2 hy)
  have := C.two_mul_pow_le_M_mul_R_mul_pow (j + 1) (j + 1)
  have := pow_pos C.L_pos (j + 1)
  omega

/-- **The points within `2 a_{j+1}` of `W_j^{∼k}` lie in `W_j^{∼(k+1)}`.** -/
theorem mem_oldNbhd_succ_of_dinf_le_two_mul (hj : j < n) (hx : x ∈ ℓ.oldNbhd X j k)
    (hxy : Blocks.dinf x y ≤ 2 * C.L ^ (j + 1)) : y ∈ ℓ.oldNbhd X j (k + 1) :=
  mem_oldNbhd_succ_of_dinf_le hj hx (hxy.trans (C.two_mul_pow_le_M_mul_R_mul_pow _ _))

end CoreLean.WilsonLoop.Label
