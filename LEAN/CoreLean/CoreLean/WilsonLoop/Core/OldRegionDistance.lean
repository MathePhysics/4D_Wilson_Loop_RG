module

public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.ROperationParams

/-!
# The points near an enlargement of the old region

A layer of cubes of `𝗋_{j+1}`, of the side `M R_{j+1} a_{j+1}`, lies between `W_j^{∼k}` and the
complement of `W_j^{∼(k+1)}` (`Label.distGE_oldNbhd`).  So the points within this distance of
`W_j^{∼k}` lie in `W_j^{∼(k+1)}`.  In particular the points within `2 a_{j+1}` do, which is the
distance of two points of the blocks of a bond or of a plaquette of a scale of at most `j + 1`.

## Main statements

* `CoreLean.WilsonLoop.Label.mem_oldNbhd_succ_of_dinf_le`: the distance `M R_{j+1} a_{j+1}`.
* `CoreLean.WilsonLoop.Label.mem_oldNbhd_succ_of_dinf_le_two_mul`: the distance `2 a_{j+1}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_oldNbhd_succ_of_dinf_le_one` gives the inclusion
  at distance one lattice step from `W_h^{∼k}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_oldNbhd_two_of_dinf_le` gives the inclusion
  at distance `2 a_h` from `W_h^{∼1}`.

## References

* Core, `def:treated-components`, `lem:preparatory-geometry`, `def:reduced-regions`,
  `lem:old-region-configuration`, `prop:chain-regular`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx} {j k : ℕ}
  {x y : Site C.size}

/-- **The points within `M R_{j+1} a_{j+1}` of `W_j^{∼k}` lie in `W_j^{∼(k+1)}`**
(Core, `def:treated-components`, `lem:preparatory-geometry`). A layer of cubes of `𝗋_{j+1}`
separates `W_j^{∼k}` from the complement of `W_j^{∼(k+1)}`. -/
theorem mem_oldNbhd_succ_of_dinf_le (hj : j < n) (hx : x ∈ ℓ.oldNbhd X j k)
    (hxy : Blocks.dinf x y ≤ C.M * C.R (j + 1) * C.L ^ (j + 1)) : y ∈ ℓ.oldNbhd X j (k + 1) := by
  by_contra hy
  have h := distGE_oldNbhd hj k 1 x hx y (mem_compl.2 hy)
  have := C.two_mul_pow_le_M_mul_R_mul_pow (j + 1) (j + 1)
  have := pow_pos C.L_pos (j + 1)
  omega

/-- **The points within `2 a_{j+1}` of `W_j^{∼k}` lie in `W_j^{∼(k+1)}`**
(Core, `def:treated-components`, `lem:preparatory-geometry`). -/
theorem mem_oldNbhd_succ_of_dinf_le_two_mul (hj : j < n) (hx : x ∈ ℓ.oldNbhd X j k)
    (hxy : Blocks.dinf x y ≤ 2 * C.L ^ (j + 1)) : y ∈ ℓ.oldNbhd X j (k + 1) :=
  mem_oldNbhd_succ_of_dinf_le hj hx (hxy.trans (C.two_mul_pow_le_M_mul_R_mul_pow _ _))

namespace IsSmallOld

/-- **The sites within one lattice step of `W_h^{∼k}` lie in `W_h^{∼(k+1)}`**
(Core, the proof of `lem:old-region-configuration`). -/
theorem mem_oldNbhd_succ_of_dinf_le_one {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {k : ℕ} {x y : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) k) (hxy : Blocks.dinf x y ≤ 1) :
    y ∈ ℓ.oldNbhd X (P.oldOrder n) (k + 1) :=
  mem_oldNbhd_succ_of_dinf_le_two_mul hX.oldOrder_lt hx
    (hxy.trans (Nat.mul_pos two_pos (pow_pos C.L_pos _)))

/-- **The points within `2 a_h` of `W_h^{∼1}` lie in `W_h^{∼2}`** (Core, the proof of
`prop:chain-regular`). -/
theorem mem_oldNbhd_two_of_dinf_le {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) {x y : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1)
    (hyx : Blocks.dinf y x ≤ 2 * C.L ^ P.oldOrder n) :
    y ∈ ℓ.oldNbhd X (P.oldOrder n) 2 :=
  mem_oldNbhd_succ_of_dinf_le_two_mul hX.oldOrder_lt hx ((Blocks.dinf_comm x y).trans_le
    (hyx.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _)))))

end IsSmallOld

end CoreLean.WilsonLoop.Label
