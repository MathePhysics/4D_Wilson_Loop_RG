module

public import CoreLean.WilsonLoop.Core.CubeTestPlaquettes
public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.SmallPlaquetteTestCube

/-!
# The enlargements of a cube lie in those of the cube which contains it

For `j ≤ i`, the grid `𝗌_j` of the cubes of the scale `j` refines `𝗌_i`, and so does `𝗆_j` refine
`𝗆_i`.  The enlargement `□^{∼l}` of a cube `□` of `𝗌_j`, formed with the cubes of `𝗆_j`, then lies
in the enlargement `□'^{∼l}` of the cube `□'` of `𝗌_i` which contains `□`, formed with the cubes
of `𝗆_i` (Core, the proof of `lem:old-tests`(i), "The cubes": "`□^{∼4} ⊂ □'^{∼4}` [...] because
`R_n ≤ L R_{n+1}`").

## Main statements

* `CoreLean.WilsonLoop.CubeSystem.s_side_dvd_s_of_le`, `CubeSystem.m_side_dvd_m_of_le`: the grids
  `𝗌_j` and `𝗆_j` refine `𝗌_i` and `𝗆_i` for `j ≤ i`.
* `CoreLean.WilsonLoop.CubeSystem.cubeSupport_subset_cubeSupport_parent`: `□^{∼l} ⊆ □'^{∼l}`.
* `CoreLean.WilsonLoop.Scales.PlaqSmallOn.mono_set`: a bound of the plaquettes in a set holds in
  every smaller set.

## References

* Core, the proof of `lem:old-tests`(i), "The cubes"; `def:parameters`, `def:localisation`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j i : ℕ}

/-- The grid `𝗌_j` is finer than `𝗌_i` for `j ≤ i` (Core, the proof of `lem:old-tests`(i), "The
cubes": `L M₂ R_n a_n ≤ L M₂ R_{n+1} a_{n+1}`). -/
theorem s_side_dvd_s_of_le (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.s j (hji.trans hi)).side ∣ (C.s i hi).side :=
  Scales.grid_side_dvd _ _ (by have := C.eR_add_le_of_le hji hi; omega)

/-- The grid `𝗆_j` is finer than `𝗆_i` for `j ≤ i`: `M₂ R_j a_j ≤ M₂ R_i a_i`. -/
theorem m_side_dvd_m_of_le (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.m j (hji.trans hi)).side ∣ (C.m i hi).side :=
  Scales.grid_side_dvd _ _ (by have := C.eR_add_le_of_le hji hi; omega)

/-- **`□^{∼l} ⊆ □'^{∼l}` for the cube `□'` of `𝗌_i` which contains a cube `□` of `𝗌_j`**, `j ≤ i`,
the enlargements being formed with the grids `𝗆_j` and `𝗆_i` (Core, the proof of
`lem:old-tests`(i), "The cubes": `□^{∼4} ⊂ □'^{∼4}`, `□^{∼2} ⊂ □'^{∼2}` and `□^∼ ⊂ □'^∼`, "because
`R_n ≤ L R_{n+1}`"). -/
theorem cubeSupport_subset_cubeSupport_parent (hji : j ≤ i) (hi : i ≤ C.k)
    (c : (C.s j (hji.trans hi)).Idx) (l : ℕ) :
    cubeSupport C j (hji.trans hi) c l ⊆
      cubeSupport C i hi (CubeGrid.parent (C.s j (hji.trans hi)) (C.s i hi) c) l := by
  have hm := m_side_dvd_m_of_le hji hi
  refine (unionSites_mono (enlargeIter_mono (fun q hq ↦ ?_) l)).trans
    (unionSites_enlargeIter_refine_subset hm
      (Nat.mul_le_mul_left l (Nat.le_of_dvd (C.m i hi).side_pos hm)) _)
  rw [mem_refine, mem_singleton] at hq
  rw [mem_refine, mem_refine, mem_singleton, ← hq,
    ← cubeOf_centre_eq_parent hm, parent_cubeOf (C.m_side_dvd_s hi),
    ← cubeOf_centre_eq_parent (C.m_side_dvd_s (hji.trans hi)),
    parent_cubeOf (s_side_dvd_s_of_le hji hi)]

end CubeSystem

/-- A bound of the plaquettes in a set holds in every smaller set (`Scales.PlaqSmallOn.mono` is
the monotonicity in the bound). -/
theorem Scales.PlaqSmallOn.mono_set {N : ℕ} {S : Scales} {n : ℕ} {hn : n ≤ S.k}
    {G : GaugeGroup N} {Z Z' : Finset (Site S.size)} {s : ℝ} {V : GField G (S.cellNum n)}
    (h : S.PlaqSmallOn n hn Z' s V) (hZ : Z ⊆ Z') : S.PlaqSmallOn n hn Z s V :=
  Scales.plaqSmallOn_iff.2 fun p hp hpZ ↦ Scales.plaqSmallOn_iff.1 h p hp (hpZ.trans hZ)

end WilsonLoop

end CoreLean
