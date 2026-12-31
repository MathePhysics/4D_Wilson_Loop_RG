module

public import CoreLean.WilsonLoop.Core.GridLift
public import CoreLean.WilsonLoop.Core.StepTermIndex

/-!
# The step of run B at a shared scale is the lift of the step of run A

[WL] (`sec:two-runs`) compares run A, with the cube system `C`, and run B, with a cube system `C'`
of one more step (`CubeSystem.IsShift`).  The step `n + 1` of run A and the step `n + 2` of run B
act at the same shared scale: the grids, cells and bonds which the step of run B reads are the
lifts of those of run A under the blocking (`Core/GridLift.lean`).  So for labels which agree at
the shared scales, and run B without large fields at its extra step, the regions of the step of
run B are the lifts of those of run A, and every index of a new term of run A lifts to one of run
B with the same answers and agreeing labels (Supplement `S-lem:matched-terms`).

## Main statements

* `CubeSystem.IsShift.pointCube_cast`, `.bondsMeeting_blockPreimage`, `.bondsWithin_blockPreimage`,
  `.centralBondAt_cast`, `.stepStarBonds_blockPreimage`, `.endCubes_map`: the bonds of `T^{(j+1)}`
  of run B are the transports of those of `T^{(j)}` of run A, with the same ends up to the
  blocking.
* `CubeSystem.IsShift.innerCubes_map`, `.cascadeStart_map`, `.bondsAtBoundary_map`, `.badOf_map`,
  `.cascadeRegion_map`, `.map_mem_cascadeRegions`: the cubes of the tests and the cascade of the
  step of run B are the lifts of those of run A (`def:step-regions`(v), (vi)).
* `Label.AgreeShifted.largeCubes_succ_of_one_le`: the same large cubes lift at shared scales
  `j ≥ 1` without any condition at the extra step.
* `Label.AgreeShifted.Z_succ_of_Z_one`, `Label.AgreeShifted.largeCubes_succ`: the regions of large
  fields of run B at the scale `j + 1` are the preimages of those of run A at `j`, for every `j`.
* `Label.AgreeShifted.Zp_eq_map`, `.D₁_eq_map`, `.D₂_map`, `.D₃_map`, `.newΩ_map`,
  `.map_mem_newRegions`: the regions `Ω_{n+2}` of run B are the lifts of the regions `Ω_{n+1}` of
  run A (`def:step-regions`(i)–(iv), `eq:new-omega`).

## Main definitions

* `Label.StepTermIndex.lift`: the index of a new term of the step of run B formed by the lifts of
  the three sets of an index of run A.  `StepTermIndex.agreeShifted_step_lift`: the labels of the
  two indices agree at the shared scales; `StepTermIndex.answers_lift`: the answers at a cube and
  at its lift are the same.

## Implementation notes

The step of run B is compared with that of run A by the lifts of its sets, not by an equality of
the two steps: the index types of the grids of the two runs are not the same by definition
(`Core/GridLift.lean`).  The condition `27 < 8 L R_{n+1}` of the step of run A gives that of run B
(`CubeSystem.IsShift.lt_eight_mul_L_mul_R_succ`).

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`; Supplement `S-lem:matched-terms`.
* Core `def:step-setting`, `def:step-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The cells and the bonds -/

namespace CubeSystem

variable {C C' : CubeSystem} {j : ℕ}

/-- The lattice `T^{(j+1)}` of run B has as many points per side as `T^{(j)}` of run A. -/
theorem IsShift.cellNum_succ (hC : C.IsShift C') (j : ℕ) : C'.cellNum (j + 1) = C.cellNum j := by
  simp only [Scales.cellNum, hC.L_eq, hC.mT_eq, hC.k_eq]
  congr 2
  omega

/-- The condition `27 < 8 L R_{j+1}` of the step of run B at the shared scale `j` is that of run
A. -/
theorem IsShift.lt_eight_mul_L_mul_R_succ (hC : C.IsShift C') (h : 27 < 8 * C.L * C.R j) :
    27 < 8 * C'.L * C'.R (j + 1) := by
  rwa [hC.L_eq, hC.R_succ]

/-- **The block of the point of `T^{(j+1)}` of run B of a point of `T^{(j)}` of run A** is the
point. -/
theorem IsShift.blockSite_centre_cast (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k)
    (y : Site (C.cellNum j)) :
    blockSite C.L C.size
        ((C'.cells (j + 1) hj').centre
          (y.cast (hC.cellNum_succ j).symm : Site (C'.cellNum (j + 1)))) =
      (C.cells j hj).centre y :=
  (hC.isLift_cells hj hj').blockSite_centre_cubeEquiv y

/-- The block of the other end of a transported bond of `T^{(j+1)}` is the other end of the
bond. -/
theorem IsShift.blockSite_centre_cast_add_unit (hC : C.IsShift C') (hj : j ≤ C.k)
    (hj' : j + 1 ≤ C'.k) (y : Site (C.cellNum j)) (μ : Fin 4) :
    blockSite C.L C.size ((C'.cells (j + 1) hj').centre
        (y.cast (hC.cellNum_succ j).symm + unit (C'.cellNum (j + 1)) μ)) =
      (C.cells j hj).centre (y + unit (C.cellNum j) μ) := by
  have h := hC.blockSite_centre_cast hj hj' (y + unit _ μ)
  rwa [Site.cast_add_unit] at h

/-- **The cube of a grid of run B containing a point of `T^{(j+1)}`** is the lift of the cube of
the grid of run A containing the point of `T^{(j)}`. -/
theorem IsShift.pointCube_cast (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k)
    {g : CubeGrid C.size} {g' : CubeGrid C'.size} (hg : IsLift C.L g g')
    (y : Site (C.cellNum j)) :
    C'.pointCube (j + 1) hj' g' (y.cast (hC.cellNum_succ j).symm : Site (C'.cellNum (j + 1))) =
      hg.cubeEquiv (C.pointCube j hj g y) := by
  change g'.cubeOf _ = hg.cubeEquiv (g.cubeOf _)
  rw [hg.cubeOf, hC.blockSite_centre_cast hj]

/-- The bonds of `T^{(j+1)}` of run B with an end in the preimage of `Ω` are the transports of the
bonds of `T^{(j)}` of run A with an end in `Ω`. -/
theorem IsShift.bondsMeeting_blockPreimage (hC : C.IsShift C') (hj : j ≤ C.k)
    (hj' : j + 1 ≤ C'.k) (Ω : Finset (Site C.size)) :
    C'.bondsMeeting (j + 1) hj' (blockPreimage C.L C'.size Ω) =
      (C.bondsMeeting j hj Ω).map (Site.bondCastEquiv (hC.cellNum_succ j).symm).toEmbedding := by
  ext b'
  obtain ⟨b, rfl⟩ := (Site.bondCastEquiv (hC.cellNum_succ j).symm).surjective b'
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  simp only [Scales.mem_bondsMeeting, mem_blockPreimage, Site.bondCastEquiv_apply,
    hC.blockSite_centre_cast hj]
  exact or_congr Iff.rfl
    (iff_of_eq (congrArg (· ∈ Ω) (hC.blockSite_centre_cast_add_unit hj hj' ..)))

/-- The bonds of `T^{(j+1)}` of run B within the preimage of `Λ` are the transports of the bonds of
`T^{(j)}` of run A within `Λ`. -/
theorem IsShift.bondsWithin_blockPreimage (hC : C.IsShift C') (hj : j ≤ C.k)
    (hj' : j + 1 ≤ C'.k) (Λ : Finset (Site C.size)) :
    C'.bondsWithin (j + 1) hj' (blockPreimage C.L C'.size Λ) =
      (C.bondsWithin j hj Λ).map (Site.bondCastEquiv (hC.cellNum_succ j).symm).toEmbedding := by
  ext b'
  obtain ⟨b, rfl⟩ := (Site.bondCastEquiv (hC.cellNum_succ j).symm).surjective b'
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  simp only [Scales.mem_bondsWithin, mem_blockPreimage, Site.bondCastEquiv_apply,
    hC.blockSite_centre_cast hj]
  exact and_congr Iff.rfl
    (iff_of_eq (congrArg (· ∈ Λ) (hC.blockSite_centre_cast_add_unit hj hj' ..)))

/-- The central bond of a transported bond, along equal blocking factors. -/
private theorem centralBond_cast {L L' a a' b b' : ℕ} [NeZero a] [NeZero a'] (hL : L = L')
    (ha : a = a') (hb : L * a = b) (hb' : L' * a' = b') (hbb : b = b')
    (c : Fin 4 × Site a) :
    ((unitCentralBond L' (Site.bondCastEquiv ha c)).1,
        (unitCentralBond L' (Site.bondCastEquiv ha c)).2.cast hb') =
      Site.bondCastEquiv hbb ((unitCentralBond L c).1, (unitCentralBond L c).2.cast hb) := by
  subst hL ha hbb
  rfl

/-- **The central bond of a transported bond of `T^{(n+2)}` is the transport of its central
bond** (`def:step-setting`(ii)). -/
theorem IsShift.centralBondAt_cast (hC : C.IsShift C') {n : ℕ} (hn : n + 1 ≤ C.k)
    (hn' : n + 1 + 1 ≤ C'.k) (c : Fin 4 × Site (C.cellNum (n + 1))) :
    C'.centralBondAt (n + 1) hn' (Site.bondCastEquiv (hC.cellNum_succ (n + 1)).symm c) =
      Site.bondCastEquiv (hC.cellNum_succ n).symm (C.centralBondAt n hn c) :=
  centralBond_cast hC.L_eq.symm _ _ _ _ c

/-- **The bonds `𝖻^*(𝒪)` of the step of run B** of the preimage of `Ω` are the transports of those
of the step of run A (`def:step-setting`(ii)). -/
theorem IsShift.stepStarBonds_blockPreimage (hC : C.IsShift C') {n : ℕ} (hn : n + 1 ≤ C.k)
    (hn' : n + 1 + 1 ≤ C'.k) (Ω : Finset (Site C.size)) :
    C'.stepStarBonds (n + 1) hn' (blockPreimage C.L C'.size Ω) =
      (C.stepStarBonds n hn Ω).map (Site.bondCastEquiv (hC.cellNum_succ n).symm).toEmbedding := by
  rw [Scales.stepStarBonds, Scales.stepStarBonds, Scales.starBondsOf, Scales.starBondsOf,
    hC.bondsMeeting_blockPreimage (by omega), hC.bondsMeeting_blockPreimage hn, Finset.map_sdiff]
  congr 1
  rw [map_eq_image, map_eq_image, image_image, image_image]
  exact image_congr fun c _ ↦ hC.centralBondAt_cast hn hn' c

/-- The cubes of a grid of run B containing an end of a transported bond are the lifts of the cubes
of the grid of run A containing an end of the bond. -/
theorem IsShift.endCubes_map (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k)
    {g : CubeGrid C.size} {g' : CubeGrid C'.size} (hg : IsLift C.L g g')
    (B : Finset (Fin 4 × Site (C.cellNum j))) :
    C'.endCubes (j + 1) hj' g' (B.map (Site.bondCastEquiv (hC.cellNum_succ j).symm).toEmbedding) =
      (C.endCubes j hj g B).map hg.cubeEquiv.toEmbedding := by
  simp only [Scales.endCubes, Finset.map_union]
  congr 1 <;> rw [map_eq_image, image_image, map_eq_image, image_image] <;>
    refine image_congr fun b _ ↦ ?_
  · exact (hg.cubeOf _).trans
      (congrArg (fun x ↦ hg.cubeEquiv (g.cubeOf x)) (hC.blockSite_centre_cast hj hj' b.2))
  · exact (hg.cubeOf _).trans (congrArg (fun x ↦ hg.cubeEquiv (g.cubeOf x))
      (hC.blockSite_centre_cast_add_unit hj hj' b.2 b.1))

/-! ### The cubes of the tests and the cascade -/

section Cascade

variable (hC : C.IsShift C') {n : ℕ} (hk : n < C.k) (hk' : n + 1 < C'.k)
include hC

/-- **The cubes of `𝗌_{n+2}` of run B in `Ω^{∼-1}`** of the lift of `Ω` are the lifts of the cubes
of `𝗌_{n+1}` of run A in `Ω^{∼-1}` (`def:step-regions`(v)). -/
theorem IsShift.innerCubes_map (Ω : Finset (C.r (n + 1) hk).Idx) :
    C'.innerCubes hk' (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (C.innerCubes hk Ω).map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [innerCubes, innerCubes, shrinkCubes, shrinkCubes, shrink_map_castEquiv,
    (hC.isLift_s (j := n + 1) hk hk').refine_map (hC.isLift_r (j := n + 1) hk hk')]

/-- The start `Ω^{∼-2} \ 𝖱'^∼` of the cascade of run B for the lifts of `Ω` and `𝖱` is the lift of
that of run A (`def:step-regions`(vi)). -/
theorem IsShift.cascadeStart_map (Ω : Finset (C.r (n + 1) hk).Idx)
    (R : Finset (C.s (n + 1) hk).Idx) :
    C'.cascadeStart hk' (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (R.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (C.cascadeStart hk Ω R).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [cascadeStart, cascadeStart, shrink_map_castEquiv,
    (hC.isLift_s (j := n + 1) hk hk').meet_map (hC.isLift_r (j := n + 1) hk hk'),
    enlarge_map_castEquiv, Finset.map_sdiff]

/-- The bonds `𝖻^∂(Λ')` of run B for the lifts of `Ω` and `Λ'` are the transports of those of run
A (`def:step-regions`(vi)). -/
theorem IsShift.bondsAtBoundary_map (Ω Λ' : Finset (C.r (n + 1) hk).Idx) :
    C'.bondsAtBoundary hk' (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (Λ'.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (C.bondsAtBoundary hk Ω Λ').map (Site.bondCastEquiv (hC.cellNum_succ n).symm).toEmbedding
    := by
  have hr := hC.isLift_r (j := n + 1) hk hk'
  rw [bondsAtBoundary, bondsAtBoundary, enlarge_map_castEquiv, hr.unionSites_map,
    hr.unionSites_map, hr.unionSites_map, hC.stepStarBonds_blockPreimage hk hk',
    hC.bondsMeeting_blockPreimage hk.le hk'.le, hC.bondsWithin_blockPreimage hk.le hk'.le,
    Finset.map_sdiff, Finset.map_inter]

/-- The cubes removed by a stage of the cascade of run B, for the lifts of `Ω` and `Λ'` and the
transports of the failing bonds, are the lifts of those of run A. -/
theorem IsShift.badOf_map (Ω : Finset (C.r (n + 1) hk).Idx)
    (F : Finset (Fin 4 × Site (C.cellNum n))) (Λ' : Finset (C.r (n + 1) hk).Idx) :
    C'.badOf hk' (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (F.map (Site.bondCastEquiv (hC.cellNum_succ n).symm).toEmbedding)
        (Λ'.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (C.badOf hk Ω F Λ').map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [badOf, badOf, hC.bondsAtBoundary_map hk hk', ← Finset.map_inter,
    hC.endCubes_map hk.le hk'.le (hC.isLift_r (j := n + 1) hk hk')]

/-- **The region `Λ_{n+2}` of the cascade of run B**, for the lifts of `Ω` and `𝖱` and the
transports of the failing bonds, is the lift of the region `Λ_{n+1}` of run A. -/
theorem IsShift.cascadeRegion_map (Ω : Finset (C.r (n + 1) hk).Idx)
    (R : Finset (C.s (n + 1) hk).Idx) (F : Finset (Fin 4 × Site (C.cellNum n))) :
    C'.cascadeRegion hk' (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (R.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (F.map (Site.bondCastEquiv (hC.cellNum_succ n).symm).toEmbedding) =
      (C.cascadeRegion hk Ω R F).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [cascadeRegion, cascadeRegion, hC.cascadeStart_map hk hk']
  exact cascadeLimit_map_castEquiv _ _ (hC.badOf_map hk hk' Ω F) _

/-- The lift of a region of the cascade of run A is a region of the cascade of run B, for the lifts
of `Ω` and `𝖱`. -/
theorem IsShift.map_mem_cascadeRegions {Ω : Finset (C.r (n + 1) hk).Idx}
    {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
    (hΛ : Λ ∈ C.cascadeRegions hk Ω R) :
    Λ.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding ∈
      C'.cascadeRegions hk' (Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (R.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding) := by
  obtain ⟨F, rfl⟩ := mem_cascadeRegions.1 hΛ
  rw [← hC.cascadeRegion_map hk hk']
  exact cascadeRegion_mem_cascadeRegions _

end Cascade

end CubeSystem

/-! ### The regions of the step -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

/-- **The regions of large fields of run B are the preimages of those of run A at every scale**,
`Z^B_{j+1} = φ⁻¹ Z^A_j`, for labels which agree at the shared scales and run B without large fields
at its extra step: at `j = 0` both are empty. -/
theorem AgreeShifted.Z_succ_of_Z_one (h : ℓ.AgreeShifted ℓ') (hZ : ℓ'.Z 1 = ∅) (j : ℕ) :
    ℓ'.Z (j + 1) = blockPreimage C.L C'.size (ℓ.Z j) := by
  rcases j.eq_zero_or_pos with rfl | hj
  · rw [zero_add, hZ, Label.Z, ℓ.Λ_zero, compl_univ, blockPreimage_empty]
  · exact h.Z_succ hj

/-- The cubes of `π_{j+1}` of run B in its region of large fields are the lifts of the cubes of
`π_j` of run A in its region, at the shared scales `j ≥ 1` (Supplement `S-lem:matched-terms`). -/
theorem AgreeShifted.largeCubes_succ_of_one_le (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ') {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    ℓ'.largeCubes (j + 1) hj' = (ℓ.largeCubes j hj).map (hC.isLift_pi hj hj').cubeEquiv.toEmbedding
    := by
  rw [largeCubes, largeCubes, h.Z_succ hj1, (hC.isLift_pi hj hj').inner_blockPreimage]

section Step

variable (hC : C.IsShift C') (h : ℓ.AgreeShifted ℓ') (hZ : ℓ'.Z 1 = ∅) (hk : n < C.k)
  (hk' : n + 1 < C'.k)
include hC h hZ

/-- The cubes of `π_{j+1}` of run B in its region of large fields are the lifts of the cubes of
`π_j` of run A in its region. -/
theorem AgreeShifted.largeCubes_succ {j : ℕ} (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    ℓ'.largeCubes (j + 1) hj' = (ℓ.largeCubes j hj).map (hC.isLift_pi hj hj').cubeEquiv.toEmbedding
    := by
  rw [largeCubes, largeCubes, h.Z_succ_of_Z_one hZ, (hC.isLift_pi hj hj').inner_blockPreimage]

alias AgreeShifted.largeCubes_succ_of_Z_one := AgreeShifted.largeCubes_succ

/-- `Z'_{n+1}` of run B is the lift of `Z'_n` of run A. -/
theorem AgreeShifted.Zp_eq_map :
    ℓ'.Zp hk' = (ℓ.Zp hk).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [Zp, Zp, h.largeCubes_succ hC hZ hk.le hk'.le,
    (hC.isLift_pi hk.le hk'.le).meet_map (hC.isLift_r (j := n + 1) hk hk')]

/-- `D₁` of run B is the lift of `D₁` of run A (`def:step-regions`(i)). -/
theorem AgreeShifted.D₁_eq_map :
    ℓ'.D₁ hk' = (ℓ.D₁ hk).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [D₁, D₁, h.Zp_eq_map hC hZ hk hk', enlargeIter_map_castEquiv, compl_map_castEquiv]

/-- `D₂` of run B for the lift of `𝖯` is the lift of `D₂` of run A (`def:step-regions`(ii)). -/
theorem AgreeShifted.D₂_map (P : Finset (C.s (n + 1) hk).Idx) :
    ℓ'.D₂ hk' (P.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (ℓ.D₂ hk P).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [D₂, D₂, h.Zp_eq_map hC hZ hk hk',
    (hC.isLift_s (j := n + 1) hk hk').meet_map (hC.isLift_r (j := n + 1) hk hk'),
    enlarge_map_castEquiv, enlargeIter_map_castEquiv, ← Finset.map_union, compl_map_castEquiv]

/-- `D₃` of run B for the lift of `𝖯` is the lift of `D₃` of run A (`def:step-regions`(iii)). -/
theorem AgreeShifted.D₃_map (P : Finset (C.s (n + 1) hk).Idx) :
    ℓ'.D₃ hk' (P.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (ℓ.D₃ hk P).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [D₃, D₃, h.D₂_map hC hZ hk hk', shrink_map_castEquiv]

/-- **The region `Ω_{n+2} = Ω(𝖯, 𝖰)` of run B** for the lifts of `𝖯` and `𝖰` is the lift of the
region `Ω_{n+1}` of run A (`eq:new-omega`). -/
theorem AgreeShifted.newΩ_map (P Q : Finset (C.s (n + 1) hk).Idx) :
    ℓ'.newΩ hk' (P.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding)
        (Q.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding) =
      (ℓ.newΩ hk P Q).map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding := by
  rw [newΩ, newΩ, h.D₂_map hC hZ hk hk',
    (hC.isLift_s (j := n + 1) hk hk').meet_map (hC.isLift_r (j := n + 1) hk hk'),
    enlargeIter_map_castEquiv, compl_map_castEquiv, enlargeIter_map_castEquiv, ← Finset.map_union,
    compl_map_castEquiv]

/-- **The lift of a region `Ω_{n+1}` of the step of run A is a region of the step of run B.** -/
theorem AgreeShifted.map_mem_newRegions {Ω : Finset (C.r (n + 1) hk).Idx}
    (hΩ : Ω ∈ ℓ.newRegions hk) :
    Ω.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding ∈ ℓ'.newRegions hk' := by
  have hs := hC.isLift_s (j := n + 1) hk hk'
  have hr := hC.isLift_r (j := n + 1) hk hk'
  obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_newRegions.1 hΩ
  rw [← h.newΩ_map hC hZ hk hk']
  refine newΩ_mem_newRegions _ _ ?_ ?_
  · rw [h.D₁_eq_map hC hZ hk hk', hs.refine_map hr]
    exact map_subset_map.2 hP
  · rw [h.D₃_map hC hZ hk hk', hs.refine_map hr]
    exact map_subset_map.2 hQ

/-- **The index of run B lifting an index of a new term of run A** (Supplement
`S-lem:matched-terms`): the lifts of its region `Ω_{n+1}`, of its set `𝖱` and of its region
`Λ_{n+1}` form an index of a new term of the step of run B. -/
def StepTermIndex.lift (p : ℓ.StepTermIndex hk) : ℓ'.StepTermIndex hk' :=
  ⟨⟨(p.region : Finset (C.r (n + 1) hk).Idx).map
      (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding,
      h.map_mem_newRegions hC hZ hk hk' p.region.2⟩,
    ⟨p.R.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding, mem_powerset.2 <| by
      change _ ⊆ C'.innerCubes hk' _
      rw [hC.innerCubes_map hk hk']
      exact map_subset_map.2 p.R_subset⟩,
    ⟨p.newΛ.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding,
      hC.map_mem_cascadeRegions hk hk' p.newΛ_mem_cascadeRegions⟩⟩

variable (p : ℓ.StepTermIndex hk)

@[simp]
theorem StepTermIndex.region_lift :
    ((p.lift hC h hZ hk hk').region : Finset (C'.r (n + 1 + 1) hk').Idx) =
      (p.region : Finset (C.r (n + 1) hk).Idx).map
        (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding :=
  rfl

@[simp]
theorem StepTermIndex.R_lift :
    (p.lift hC h hZ hk hk').R = p.R.map (hC.isLift_s (j := n + 1) hk hk').cubeEquiv.toEmbedding :=
  rfl

@[simp]
theorem StepTermIndex.newΛ_lift :
    (p.lift hC h hZ hk hk').newΛ =
      p.newΛ.map (hC.isLift_r (j := n + 1) hk hk').cubeEquiv.toEmbedding :=
  rfl

/-- **The labels of an index of run A and of its lift agree at the shared scales** (Supplement
`S-lem:matched-terms`): the step adds the region `Ω_{n+1}`, the region `Λ_{n+1}` and the set
`S_{n+1}` of the index, and their lifts are their preimages under the blocking. -/
theorem StepTermIndex.agreeShifted_step_lift (hLR : 27 < 8 * C.L * C.R (n + 1))
    (hLR' : 27 < 8 * C'.L * C'.R (n + 1 + 1)) :
    (ℓ.step p.choice hLR).AgreeShifted (ℓ'.step (p.lift hC h hZ hk hk').choice hLR') := by
  have hr := hC.isLift_r (j := n + 1) hk hk'
  have hs := hC.isLift_s (j := n + 1) hk hk'
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, h.relics_eq⟩
  · rcases eq_or_ne j (n + 1) with rfl | hjn
    · rw [step_Ω_succ, step_Ω_succ]
      exact hr.unionSites_map _
    · rw [step_Ω_of_ne _ _ (by omega), step_Ω_of_ne _ _ hjn]
      exact h.Ω_succ j hj
  · rcases eq_or_ne j (n + 1) with rfl | hjn
    · rw [step_Λ_succ, step_Λ_succ, StepTermIndex.newΛ_choice, StepTermIndex.newΛ_choice]
      exact hr.unionSites_map _
    · rw [step_Λ_of_ne _ _ (by omega), step_Λ_of_ne _ _ hjn]
      exact h.Λ_succ j hj
  · rcases eq_or_ne j (n + 1) with rfl | hjn
    · rw [step_S_succ, step_S_succ, StepChoice.newS, StepChoice.newS, StepTermIndex.R_choice,
        StepTermIndex.R_choice, StepChoice.ofCascade_region, StepChoice.ofCascade_region,
        region_lift, R_lift, shrink_map_castEquiv, ← Finset.map_sdiff, hr.unionSites_map,
        hs.unionSites_map, blockPreimage_union]
    · change Function.update ℓ'.S (n + 1 + 1) _ (j + 1) =
        blockPreimage C.L C'.size (Function.update ℓ.S (n + 1) _ j)
      rw [Function.update_of_ne (by omega), Function.update_of_ne hjn]
      exact h.S_succ j hj

/-- **An index of run A and its lift have the same answers** at the cubes of `𝗌_{n+1}` of run A
and their lifts (`def:local-density`). -/
@[simp]
theorem StepTermIndex.answers_lift (b : (C.s (n + 1) hk).Idx) :
    (p.lift hC h hZ hk hk').answers ((hC.isLift_s (j := n + 1) hk hk').cubeEquiv b) =
      p.answers b := by
  simp only [StepTermIndex.answers, region_lift, R_lift, newΛ_lift,
    (hC.isLift_s (j := n + 1) hk hk').parent_cubeEquiv (hC.isLift_r (j := n + 1) hk hk'),
    mem_map_equiv, Equiv.symm_apply_apply]

end Step

end Label

end WilsonLoop

end CoreLean
