module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.CubeSystemSides
public import CoreLean.WilsonLoop.Core.ReducedRegions
public import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# Separation of the complementary plaquette weight from the box variables

## Main statements

* `Label.IsSmallOld.le_dinf_of_boxActionWeight_ne_one` separates the support of
  `1 - ζ_X` from the neighbourhood of `Λ_X` of radius one coarse spacing.
* `Label.IsSmallOld.le_dinf_of_mem_boxFreeBonds` gives the separation at either
  end of every free bond of the chart.

## Implementation notes

All distances are measured in fine lattice spacings. The margin of `Λ_X` is
`10 M R_n L^n` and the transition ends at `5 M R_n L^n / 2`. The remaining half
unit beyond `7 M R_n L^n` covers a coarse bond. The convention for `DistGE`
also gives one fine spacing between site centres, covering the plaquette.

## References

* Core `prop:box-denominator` (“The exponent”), `lem:reduced-regions`(ii),
  `sec:normalised-weight`, `def:box-weight`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {p : Site C.size × Fin 4 × Fin 4} {c : Site C.size}

/-- Every corner of a plaquette with nonzero complementary weight is at least
`7 M R_n a_n` from any fine site within `a_n` of `Λ_X` (Core `prop:box-denominator`).
In particular this includes the sites of `Λ_X` itself. -/
theorem le_dinf_of_boxActionWeight_ne_one {P : OperationParams} (hX : ℓ.IsSmallOld P X)
    (hp : p.2.1 ≠ p.2.2) (hζ : ℓ.boxActionWeight X p ≠ 1)
    (hc : c ∈ plaqCorners p.1 p.2.1 p.2.2) {z : Site C.size}
    (hz : z ∈ siteNbhd (ℓ.treatedBox P X) (C.L ^ n)) :
    7 * (C.M * C.R n * C.L ^ n) ≤ dinf c z := by
  have hside := C.two_mul_pow_le_M_mul_R_mul_pow n n
  obtain ⟨x, hx, hzx⟩ := mem_siteNbhd.mp hz
  by_contra! hnear
  apply hζ
  apply boxActionWeight_eq_one_of_forall_le
  intro w hw y hy
  have hcw : dinf c w ≤ 1 := dinf_le_iff.2 <| Cubes.near_iff.1 <|
    touch_of_corners hp (by simpa [plaqCorners] using hc) (by simpa [plaqCorners] using hw)
  have hxy := hX.distGE_treatedBox_compl x hx y (mem_compl.mpr hy)
  have hxzy := dinf_triangle x z y
  have hzcy := dinf_triangle z c y
  have hcwy := dinf_triangle c w y
  rw [dinf_comm z x] at hzx
  rw [dinf_comm c z] at hnear
  have h : 5 * (C.M * C.R n * C.L ^ n) ≤ dinf w y * 2 := by omega
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  exact_mod_cast h

/-- The boundary weight is separated from both ends of every bond moved in
`def:box-weight`(ii), in particular the first end used in the derivative estimate
of Core `prop:box-denominator`. -/
theorem le_dinf_of_mem_boxFreeBonds {P : ROperationParams}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {R : SignedPerm (Fin 4)}
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ℓ.boxFreeBonds P X R)
    {y : Site (C.cellNum n)} (hy : y ∈ bondEnds b)
    (hp : p.2.1 ≠ p.2.2) (hζ : ℓ.boxActionWeight X p ≠ 1)
    (hc : c ∈ plaqCorners p.1 p.2.1 p.2.2) :
    7 * (C.M * C.R n * C.L ^ n) ≤ dinf c ((C.cells n ℓ.ord_le).centre y) :=
  hX.le_dinf_of_boxActionWeight_ne_one hp hζ hc
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting (mem_boxFreeBonds.mp hb).1 hy)

end CoreLean.WilsonLoop.Label.IsSmallOld
