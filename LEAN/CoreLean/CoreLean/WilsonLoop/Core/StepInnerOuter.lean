module

public import CoreLean.WilsonLoop.Core.OuterLayerBonds
public import CoreLean.WilsonLoop.Core.BoundaryChangeRegion

/-!
# The inner and outer bonds of a step

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The change of
variables") changes the variables of the integral of a union `Λ = Λ_{n+1}` of cubes of `𝗋_{n+1}`
by `Ψ_{n+1}` and splits the variable `A'` on the bonds `𝖻^*(Ω_{n+1})` into the inner variable on
`𝖡^in = 𝖻^*(Λ)` and the outer variable on `𝖡^out = 𝖻^*(Ω_{n+1}) \ 𝖻^*(Λ)` (`def:step-operation`,
`Scales.unitStarBondsIn`, `Scales.unitStarBondsOut`). This file proves the facts about the bonds
behind the split, and that the tests of the fluctuation read the field on their own bonds only:

* the bonds `𝖲` of the boundary field are outer bonds (`def:step-operation`: "the bonds of `𝖲` are
  among these bonds"): `S_{n+1}^{∼2}` shares no site with `Λ`;
* an inner bond is a bond of the test of a cube of `𝗌_{n+1}` in `Λ` (the remark after
  `def:step-operation`);
* the tests of the cubes of `𝖱` read no inner bond.

The facts hold for the unions `Λ` in the start `Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade
(`CubeSystem.cascadeStart`), which contains every value of the cascade
(`CubeSystem.cascadeRegion_subset_cascadeStart`): the Core states them for `Λ_{n+1}` "a value of
the region of `def:step-regions`(vi) for the given `Ω_{n+1}` and `𝖱`" (`def:boundary-field`). For
every other union, which is not a region of the cascade
(`CubeSystem.notMem_cascadeRegions_of_not_subset`), `𝟏_Λ` vanishes
(`CubeSystem.regionIndicator_eq_zero_of_notMem_cascadeRegions`), and so does its term
(`HistoryTests.BoundaryChangeStep.regionChangeIntegral_eq_zero_of_notMem_cascadeRegions`, all in
`Core/BoundaryChangeRegion.lean`).
`Core/StepOuterFactors.lean` draws the consequences for the factors of the term.

## Main statements

* `CubeSystem.cubeSupport_eq_siteBox`, `CubeSystem.mem_cubeSupport_iff`: `□^{∼l}` is a ball about
  the centre of `□`; `CubeSystem.cubeSupport_subset_unionSites_enlarge_of_dinf_le`: it lies in the
  cubes of `𝗋_j` touching a cube whose centre is near that of `□`.
* `Label.enlargedS_eq_biUnion_cubeSupport`: `S_i^{∼2}` is the union of the sets `□^{∼2}` of the
  cubes `□` of `𝗌_i` in `S_i`; `Label.enlargedS_subset_unionSites_enlarge_cover`: it lies in the
  cubes of `𝗋_i` touching a cube which contains one of them.
* `Label.disjoint_enlargedS_step_unionSites`: `S_{n+1}^{∼2}` shares no site with `Λ`;
  `Label.distGE_enlargedS_step_unionSites`: it is at the distance
  `M R_{n+1} a_{n+1} - (s - 1)/2 - 2 m` from `Λ`;
  `Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds`: `𝖲 ⊆ 𝖡^out`.
* `CubeSystem.cascadeStart_anti`: the start of the cascade shrinks as `𝖱` grows.
* `mem_deviationBonds_of_mem_stepStarBonds`, `exists_mem_refine_mem_deviationBonds`: a bond of
  `𝖻^*(Ω_{n+1})` with an end in a cube `□''` of `𝗌_{n+1}` is a bond of `(□''^{∼2})^*`; an inner
  bond is one of a cube of `𝗌_{n+1}` in `Λ`.
* `dinf_centre_le_of_mem_deviationBonds`: the ends of the bonds of `(□^{∼2})^*` lie within
  `(s - 1)/2 + 2 m + a_n` of the centre of `□`.
* `CubeSystem.notMem_bondsWithin_of_mem_deviationBonds`: the test of a cube whose cube of
  `𝗋_{n+1}` touches no cube of `Λ` reads no inner bond.

## Implementation notes

* The Core's justification of the remark after `def:step-operation`, "`□''^{∼2}` lies in
  `Ω_{n+1}`", is not needed: a bond of `𝖻^*(Ω_{n+1})` is no central bond at all
  (`Scales.centralBondAt_ne_of_mem_stepStarBonds`).
* The tests read the field on their own bonds only: `fluctPassProduct_congr`,
  `fluctFailProduct_congr` (`Core/StepTests.lean`) and `localDeviationProduct_congr`
  (`Core/LocalDeviationTest.lean`); the facts here say which bonds those are.
* `CubeGrid.disjoint_unionSites_iff`, `Cubes.disjoint_enlargeIter_comm`,
  `sites_subset_cubeSupport` and `CubeSystem.cascadeStart_anti` belong next to their definitions
  (`Core/Grid.lean`, `Core/Localisation.lean`, `Core/CubeProblem.lean`, `Core/StepRegions.lean`);
  they are here to spare the many dependents of those files a rebuild.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The grids -/

namespace Cubes

variable {m : ℕ} [NeZero m]

/-- Disjointness from an enlargement is symmetric: `X^{∼k} ∩ Y = ∅` iff `X ∩ Y^{∼k} = ∅`. -/
theorem disjoint_enlargeIter_comm {k : ℕ} {X Y : Finset (Fin 4 → ZMod m)} :
    Disjoint (enlargeIter k X) Y ↔ Disjoint X (enlargeIter k Y) := by
  refine ⟨fun h ↦ disjoint_left.2 fun c hc hcY ↦ ?_, fun h ↦ disjoint_left.2 fun c' hc' hc'Y ↦ ?_⟩
  · obtain ⟨d, hd, hn⟩ := mem_enlargeIter.1 hcY
    exact disjoint_left.1 h (mem_enlargeIter.2 ⟨c, hc, hn.symm⟩) hd
  · obtain ⟨c, hc, hn⟩ := mem_enlargeIter.1 hc'
    exact disjoint_left.1 h hc (mem_enlargeIter.2 ⟨c', hc'Y, hn.symm⟩)

/-- `X^∼ ∩ Y = ∅` iff `X ∩ Y^∼ = ∅`. -/
theorem disjoint_enlarge_comm {X Y : Finset (Fin 4 → ZMod m)} :
    Disjoint (enlarge X) Y ↔ Disjoint X (enlarge Y) :=
  disjoint_enlargeIter_comm (k := 1)

/-- **No cube of a union `Λ ⊆ X^{∼-2}` touches a cube of the boundary layer `X \ X^{∼-1}`.** -/
theorem disjoint_enlarge_sdiff_shrink_one {X Λ : Finset (Fin 4 → ZMod m)}
    (h : Λ ⊆ shrink 2 X) : Disjoint (enlarge (X \ shrink 1 X)) Λ := by
  have hΛ : enlarge Λ ⊆ shrink 1 X := by
    rw [← enlargeIter_one, enlargeIter_subset_iff, shrink_shrink]
    exact h
  rw [disjoint_enlarge_comm]
  exact disjoint_left.2 fun _ hc hc' ↦ (mem_sdiff.1 hc).2 (hΛ hc')

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **Two unions of cubes share no site iff they share no cube.** -/
@[simp]
theorem disjoint_unionSites_iff {X Y : Finset g.Idx} :
    Disjoint (g.unionSites X) (g.unionSites Y) ↔ Disjoint X Y := by
  rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, ← unionSites_inter,
    ← unionSites_empty, unionSites_inj]

end CubeGrid

/-! ### The sets `□^{∼l}` -/

namespace CubeSystem

variable (C : CubeSystem)

/-- **`□^{∼l}` is the `ℓ^∞`-ball about the centre of `□`** of the radius `(s - 1)/2 + l m`, for the
sides `s` of `𝗌_j` and `m` of `𝗆_j` (`CubeGrid.unionSites_enlargeIter_refine`). -/
theorem cubeSupport_eq_siteBox (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (l : ℕ) :
    cubeSupport C j hj c l =
      siteBox ((C.s j hj).centre c) (((C.s j hj).side - 1) / 2 + l * (C.m j hj).side) := by
  rw [cubeSupport, unionSites_enlargeIter_refine (C.m_side_dvd_s hj), singleton_biUnion]

variable {C} in
/-- Membership in `□^{∼l}`: the `ℓ^∞`-distance from the centre of `□` is at most
`(s - 1)/2 + l m` (`cubeSupport_eq_siteBox`). -/
theorem mem_cubeSupport_iff {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx} {l : ℕ}
    {y : Site C.size} :
    y ∈ cubeSupport C j hj c l ↔
      Blocks.dinf y ((C.s j hj).centre c) ≤ ((C.s j hj).side - 1) / 2 + l * (C.m j hj).side := by
  rw [cubeSupport_eq_siteBox, mem_siteBox]

/-- **`□^{∼l}` lies in the cubes of `𝗋_j` touching a cube `P` of `𝗋_j` whose centre is within `D`
of that of `□`**, when `(s - 1)/2 + l m + D ≤ (r - 1)/2 + r` for the sides `s`, `m`, `r` of `𝗌_j`,
`𝗆_j`, `𝗋_j`: the points of `□^{∼l}` lie within `(s - 1)/2 + l m` of the centre of `□`. -/
theorem cubeSupport_subset_unionSites_enlarge_of_dinf_le {j : ℕ} {hj : j ≤ C.k}
    (c : (C.s j hj).Idx) (P : (C.r j hj).Idx) {l D : ℕ}
    (hD : Blocks.dinf ((C.s j hj).centre c) ((C.r j hj).centre P) ≤ D)
    (hside : ((C.s j hj).side - 1) / 2 + l * (C.m j hj).side + D ≤
      ((C.r j hj).side - 1) / 2 + (C.r j hj).side) :
    cubeSupport C j hj c l ⊆ (C.r j hj).unionSites (enlarge {P}) := by
  intro y hy
  rw [CubeGrid.mem_unionSites, mem_enlarge]
  refine ⟨_, mem_singleton_self _, Near.symm (CubeGrid.near_cubeOf_iff_dinf_centre_le.2 ?_)⟩
  have := Blocks.dinf_triangle y ((C.s j hj).centre c) ((C.r j hj).centre P)
  have := mem_cubeSupport_iff.1 hy
  omega

end CubeSystem

/-! ### `S_i^{∼2}` on the grid `𝗆_i` -/

/-- **`□^{∼2}` lies in the cubes of `𝗋_j` touching the cube of `𝗋_j` which contains `□`**
(`cubeSupport_subset_unionSites_enlarge`: `(L + 2) M₂ ≤ L² M₂ ≤ M`). -/
theorem cubeSupport_two_subset_unionSites_enlarge (C : CubeSystem) (j : ℕ) (hj : j ≤ C.k)
    (c : (C.s j hj).Idx) :
    cubeSupport C j hj c 2 ⊆ (C.r j hj).unionSites (enlarge {parent (C.s j hj) (C.r j hj) c}) :=
  cubeSupport_subset_unionSites_enlarge C j hj c (by have := C.three_le_L; nlinarith)

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **`S_i^{∼2}` is the union of the sets `□^{∼2}` of the cubes `□` of `𝗌_i` in `S_i`**
(`cubeSupport`; Core, `def:parameters`(ii): both are enlargements in the grid `𝗆_i`). -/
theorem enlargedS_eq_biUnion_cubeSupport (i : ℕ) (hi : i ≤ C.k) :
    ℓ.enlargedS i hi = ((C.s i hi).inner (ℓ.S i)).biUnion fun c ↦ cubeSupport C i hi c 2 := by
  rw [enlargedS, unionSites_enlargeIter_refine (C.m_side_dvd_s hi)]
  exact biUnion_congr rfl fun c _ ↦ (C.cubeSupport_eq_siteBox i hi c 2).symm

/-- `□^{∼2} ⊆ S_i^{∼2}` for a cube `□` of `𝗌_i` in `S_i`. -/
theorem cubeSupport_subset_enlargedS {i : ℕ} {hi : i ≤ C.k} {c : (C.s i hi).Idx}
    (hc : c ∈ (C.s i hi).inner (ℓ.S i)) : cubeSupport C i hi c 2 ⊆ ℓ.enlargedS i hi := by
  rw [enlargedS_eq_biUnion_cubeSupport]
  exact subset_biUnion_of_mem (fun c ↦ cubeSupport C i hi c 2) hc

/-- **`S_i^{∼2}` lies in the cubes of `𝗋_i` touching a cube of `𝗋_i` which contains a cube of `𝗌_i`
in `S_i`** (`cubeSupport_two_subset_unionSites_enlarge`). -/
theorem enlargedS_subset_unionSites_enlarge_cover (i : ℕ) (hi : i ≤ C.k) :
    ℓ.enlargedS i hi ⊆ (C.r i hi).unionSites
      (enlarge (cover (C.s i hi) (C.r i hi) ((C.s i hi).inner (ℓ.S i)))) := by
  rw [enlargedS_eq_biUnion_cubeSupport]
  exact biUnion_subset.2 fun c hc ↦ (cubeSupport_two_subset_unionSites_enlarge C i hi c).trans
    (unionSites_mono (enlarge_mono (singleton_subset_iff.2 (mem_cover.2 ⟨c, hc, rfl⟩))))

end Label

/-! ### `𝖲 ⊆ 𝖡^out` -/

namespace Label.StepChoice

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord} {hk : ord < C.k} (σ : ℓ.StepChoice hk)

/-- **A cube of `𝗌_{n+1}` in `S_{n+1} = (Ω_{n+1} \ Ω_{n+1}^{∼-1}) ∪ 𝖱` lies in a cube of
`Ω_{n+1} \ Ω_{n+1}^{∼-1}` or in a cube of `𝖱'`** (`eq:new-s`). -/
theorem cover_inner_newS_subset :
    cover (C.s (ord + 1) hk) (C.r (ord + 1) hk) ((C.s (ord + 1) hk).inner σ.newS) ⊆
      (↑σ.region \ shrink 1 ↑σ.region) ∪ meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) σ.R := by
  intro P hP
  obtain ⟨c, hc, rfl⟩ := mem_cover.1 hP
  rcases mem_union.1 (mem_inner.1 hc (centre_mem_sites c)) with hx | hx
  · rw [mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)] at hx
    exact mem_union_left _ hx
  · rw [mem_unionSites, cubeOf_centre] at hx
    exact mem_union_right _ (cover_subset_meet _ (mem_cover.2 ⟨c, hx, rfl⟩))

/-- **No cube of a union `Λ` in the start of the cascade touches a cube of `𝗋_{n+1}` which contains
a cube of `𝗌_{n+1}` in `S_{n+1}`.** -/
theorem disjoint_enlarge_cover_inner_newS {Λ : Finset (C.r (ord + 1) hk).Idx}
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    Disjoint
      (enlarge (cover (C.s (ord + 1) hk) (C.r (ord + 1) hk) ((C.s (ord + 1) hk).inner σ.newS)))
      Λ := by
  refine Disjoint.mono_left (enlarge_mono σ.cover_inner_newS_subset) ?_
  rw [enlarge_union, disjoint_union_left]
  exact ⟨disjoint_enlarge_sdiff_shrink_one (hΛ.trans CubeSystem.cascadeStart_subset_shrink_two),
    CubeSystem.disjoint_cascadeStart_enlarge_meet.symm.mono_right hΛ⟩

end Label.StepChoice

namespace Scales

variable {S : Scales}

/-- **A bond with an end in `X` and both ends in `Y` has an end in `X ∩ Y`**: the bonds meeting
`X` and the bonds within `Y` are disjoint if `X` and `Y` are. -/
theorem disjoint_bondsMeeting_bondsWithin {j : ℕ} {hj : j ≤ S.k} {X Y : Finset (Site S.size)}
    (h : Disjoint X Y) :
    Disjoint (S.bondsMeeting j hj X) (S.bondsWithin j hj Y) := by
  refine disjoint_left.2 fun b hbX hbY ↦ ?_
  obtain ⟨h₁, h₂⟩ := mem_bondsWithin.1 hbY
  rcases mem_bondsMeeting.1 hbX with hb | hb
  exacts [disjoint_left.1 h hb h₁, disjoint_left.1 h hb h₂]

variable {n : ℕ} {hn : n + 1 ≤ S.k}

/-- `𝖡^out ⊆ 𝖻^*(Ω)`. -/
theorem unitStarBondsOut_subset (n : ℕ) (hn : n + 1 ≤ S.k) (Ω Λ : Finset (Site S.size)) :
    S.unitStarBondsOut n hn Ω Λ ⊆ S.unitStarBonds n hn Ω :=
  sdiff_subset

/-- **The outer bonds `𝖡^out`** are the bonds of `𝖻^*(Ω)` which do not have both ends in `Λ`. -/
theorem mem_unitStarBondsOut {Ω Λ : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum n)} :
    S.unitBond n hn b ∈ S.unitStarBondsOut n hn Ω Λ ↔
      b ∈ S.stepStarBonds n hn Ω ∧ b ∉ S.bondsWithin n (by omega) Λ := by
  rw [unitStarBondsOut, mem_sdiff, mem_unitStarBonds, mem_unitStarBondsIn]
  tauto

end Scales

namespace Label

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord} {hk : ord < C.k} (σ : ℓ.StepChoice hk)
  (hLR : 27 < 8 * C.L * C.R (ord + 1)) {Λ : Finset (C.r (ord + 1) hk).Idx}

/-- **`S_{n+1}^{∼2}` shares no site with a union `Λ` of cubes of `𝗋_{n+1}` in the start
`Ω^{∼-2}_{n+1} \ 𝖱'^∼` of the cascade** (Core, `def:step-operation`: the bonds of `𝖲` are outer
bonds). The Core states it in the setting of `def:boundary-field`, for `Λ_{n+1}` "a value of the
region of `def:step-regions`(vi) for the given `Ω_{n+1}` and `𝖱`", and these values lie in the start
(`CubeSystem.cascadeRegion_subset_cascadeStart`). -/
theorem disjoint_enlargedS_step_unionSites (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    Disjoint ((ℓ.step σ hLR).enlargedS (ord + 1) hk) ((C.r (ord + 1) hk).unionSites Λ) := by
  refine Disjoint.mono_left ((ℓ.step σ hLR).enlargedS_subset_unionSites_enlarge_cover _ _) ?_
  rw [step_S_succ, disjoint_unionSites_iff]
  exact σ.disjoint_enlarge_cover_inner_newS hΛ

/-- **`S_{n+1}^{∼2}` is far from a union `Λ` of cubes of `𝗋_{n+1}` in the start of the cascade**
(Core, `def:step-regions`, `def:parameters`(ii)): it is at the distance
`M R_{n+1} a_{n+1} - (s - 1)/2 - 2 m` from `Λ`, for the sides `s` of `𝗌_{n+1}` and `m` of
`𝗆_{n+1}`.  The cubes of `𝗋_{n+1}` which contain a cube of `𝗌_{n+1}` in `S_{n+1}` do not touch
those of `Λ` (`StepChoice.disjoint_enlarge_cover_inner_newS`), and the points of `□^{∼2}` are
within `(s - 1)/2 + 2 m` of the centre of `□` (`CubeSystem.mem_cubeSupport_iff`).  The
disjointness `disjoint_enlargedS_step_unionSites` is the case of a positive distance. -/
theorem distGE_enlargedS_step_unionSites (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) :
    DistGE ((C.r (ord + 1) hk).side - ((C.s (ord + 1) hk).side - 1) / 2 -
        2 * (C.m (ord + 1) hk).side)
      ((ℓ.step σ hLR).enlargedS (ord + 1) hk) ((C.r (ord + 1) hk).unionSites Λ) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 1)
    (X := cover (C.s (ord + 1) hk) (C.r (ord + 1) hk) ((C.s (ord + 1) hk).inner σ.newS))
    (Y := Λ) fun c hc c' hc' hnear ↦ disjoint_left.1
      (σ.disjoint_enlarge_cover_inner_newS hΛ) (mem_enlarge.2 ⟨c, hc, hnear⟩) hc'
  intro x hx y hy
  rw [enlargedS_eq_biUnion_cubeSupport, step_S_succ, mem_biUnion] at hx
  obtain ⟨c, hc, hxc⟩ := hx
  have hcen : (C.s (ord + 1) hk).centre c ∈ (C.r (ord + 1) hk).unionSites
      (cover (C.s (ord + 1) hk) (C.r (ord + 1) hk) ((C.s (ord + 1) hk).inner σ.newS)) := by
    rw [mem_unionSites, cubeOf_centre_eq_parent (C.s_side_dvd_r hk)]
    exact mem_cover.2 ⟨c, hc, rfl⟩
  have hd := h _ hcen y hy
  have hxc' := CubeSystem.mem_cubeSupport_iff.1 hxc
  have htri := Blocks.dinf_triangle ((C.s (ord + 1) hk).centre c) x y
  rw [Blocks.dinf_comm ((C.s (ord + 1) hk).centre c) x] at htri
  omega

/-- **`S_{n+1}^{∼2}` is far from `Λ_{n+1}`** for the label formed by a step
(`distGE_enlargedS_step_unionSites`, `StepChoice.newΛ_subset_cascadeStart`). -/
theorem distGE_enlargedS_step_Λ_succ :
    DistGE ((C.r (ord + 1) hk).side - ((C.s (ord + 1) hk).side - 1) / 2 -
        2 * (C.m (ord + 1) hk).side)
      ((ℓ.step σ hLR).enlargedS (ord + 1) hk) ((ℓ.step σ hLR).Λ (ord + 1)) :=
  step_Λ_succ σ hLR ▸ distGE_enlargedS_step_unionSites σ hLR σ.newΛ_subset_cascadeStart

/-- **A bond of `𝖲` does not have both ends in `Λ`**, for `Λ` in the start of the cascade. -/
theorem notMem_bondsWithin_of_mem_stepBoundaryBonds (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    {b : Fin 4 × Site (C.cellNum ord)} (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds ord hk) :
    b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ) := by
  have h := hb
  rw [stepBoundaryBonds, Set.mem_preimage,
    (ℓ.step σ hLR).boundaryBonds_of_one_le (Nat.succ_pos ord) hk] at h
  obtain ⟨b', hb', he⟩ := h.2
  rw [C.fineBond_injective _ _ he] at hb'
  exact disjoint_left.1
    (Scales.disjoint_bondsMeeting_bondsWithin (disjoint_enlargedS_step_unionSites σ hLR hΛ)) hb'

/-- **`𝖲 ⊆ 𝖡^out`** (Core, `def:step-operation`: "the bonds of `𝖲` are among these bonds"): the
bonds of `𝖲` are bonds of `𝖻^*(Ω_{n+1})` which do not have both ends in `Λ`, for `Λ` in the start
of the cascade. -/
theorem unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds
    (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) {b : Fin 4 × Site (C.cellNum ord)}
    (hb : b ∈ (ℓ.step σ hLR).stepBoundaryBonds ord hk) :
    C.unitBond ord hk b ∈ C.unitStarBondsOut ord hk ((C.r (ord + 1) hk).unionSites σ.region)
      ((C.r (ord + 1) hk).unionSites Λ) := by
  refine (Scales.mem_unitStarBondsOut (hn := hk) (b := b)).2
    ⟨?_, notMem_bondsWithin_of_mem_stepBoundaryBonds σ hLR hΛ hb⟩
  have h := (ℓ.step σ hLR).stepBoundaryBonds_subset_stepStarBonds hk hb
  rwa [ℓ.step_Ω_succ σ hLR] at h

end Label

/-! ### The start of the cascade -/

namespace CubeSystem

variable {C : CubeSystem} {ord : ℕ} {hk : ord < C.k} {Ω : Finset (C.r (ord + 1) hk).Idx}
  {R R' : Finset (C.s (ord + 1) hk).Idx} {Λ : Finset (C.r (ord + 1) hk).Idx}

/-- The start of the cascade shrinks as `𝖱` grows. -/
theorem cascadeStart_anti (h : R ⊆ R') : C.cascadeStart hk Ω R' ⊆ C.cascadeStart hk Ω R :=
  sdiff_subset_sdiff Subset.rfl (enlarge_mono (meet_mono h))

end CubeSystem

/-! ### The tests read the bonds of their cubes -/

section Tests

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k}

/-- `□ ⊆ □^{∼l}` for a cube `□` of `𝗌_j`. -/
theorem sites_subset_cubeSupport (j : ℕ) (hj : j ≤ C.k) (c : (C.s j hj).Idx) (l : ℕ) :
    (C.s j hj).sites c ⊆ cubeSupport C j hj c l := by
  rw [← unionSites_singleton, ← unionSites_refine (C.m_side_dvd_s hj)]
  exact unionSites_mono (subset_enlargeIter l _)

/-- **A bond of `𝖻^*(X)` with an end in a cube `□''` of `𝗌_{n+1}` is a bond of `(□''^{∼2})^*`**,
for a union `X` of cells of `T^{(n+1)}` (Core, the remark after `def:step-operation`, with
`X = Ω_{n+1}`; the Core's reason "`□''^{∼2}` lies in `Ω_{n+1}`" is not needed). -/
theorem mem_deviationBonds_of_mem_stepStarBonds {X : Finset (Site C.size)}
    (hX : (C.cells (n + 1) hk).IsUnion X) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.stepStarBonds n hk X) {c : (C.s (n + 1) hk).Idx}
    (hc : b ∈ C.bondsMeeting n hk.le ((C.s (n + 1) hk).sites c)) : b ∈ deviationBonds n hk c :=
  Scales.mem_stepStarBonds_of_mem_bondsMeeting hX hb
    (C.bondsMeeting_mono (sites_subset_cubeSupport _ _ c 2) hc)

/-- **An inner bond is a bond of the test of a cube of `𝗌_{n+1}` in `Λ`** (Core, the remark after
`def:step-operation`): a bond of `𝖻^*(Ω_{n+1})` with both ends in `Λ` is a bond of `(□''^{∼2})^*`
for the cube `□''` of `𝗌_{n+1}` of its first end, a cube of `Λ`. -/
theorem exists_mem_refine_mem_deviationBonds {Ω Λ : Finset (C.r (n + 1) hk).Idx}
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites Ω))
    (hbΛ : b ∈ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ)) :
    ∃ c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ, b ∈ deviationBonds n hk c := by
  set x := (C.cells n hk.le).centre b.2
  refine ⟨(C.s (n + 1) hk).cubeOf x, ?_, mem_deviationBonds_of_mem_stepStarBonds
    ((isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)) hb
    (Scales.mem_bondsMeeting.2 (Or.inl (mem_sites.2 rfl)))⟩
  rw [mem_refine, parent_cubeOf (C.s_side_dvd_r hk), ← mem_unionSites]
  exact (Scales.mem_bondsWithin.1 hbΛ).1

/-- **The ends of the bonds of `(□^{∼2})^*` lie near the centre of `□`**: for a cube `□` of
`𝗌_{n+1}`, the ends of a bond of `(□^{∼2})^*` lie within `(s - 1)/2 + 2 m + a_n` of the centre of
`□`, for the sides `s`, `m` of `𝗌_{n+1}`, `𝗆_{n+1}`: one end lies in `□^{∼2}`
(`CubeSystem.mem_cubeSupport_iff`), and the other within `a_n` of it
(`Scales.centre_mem_siteNbhd_of_mem_bondsMeeting`). -/
theorem dinf_centre_le_of_mem_deviationBonds {c : (C.s (n + 1) hk).Idx}
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) {y : Site (C.cellNum n)}
    (hy : y ∈ bondEnds b) :
    Blocks.dinf ((C.s (n + 1) hk).centre c) ((C.cells n hk.le).centre y) ≤
      ((C.s (n + 1) hk).side - 1) / 2 + 2 * (C.m (n + 1) hk).side + C.L ^ n := by
  obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting (C.stepStarBonds_subset _ _ _ hb) hy)
  have := CubeSystem.mem_cubeSupport_iff.1 hw
  have := Blocks.dinf_triangle ((C.s (n + 1) hk).centre c) w ((C.cells n hk.le).centre y)
  have := Blocks.dinf_comm w ((C.s (n + 1) hk).centre c)
  have := Blocks.dinf_comm w ((C.cells n hk.le).centre y)
  omega

end Tests

namespace CubeSystem

variable {C : CubeSystem} {n : ℕ} {hk : n < C.k} {Ω Λ : Finset (C.r (n + 1) hk).Idx}
  {R : Finset (C.s (n + 1) hk).Idx}

/-- **The cubes of `𝗌_{n+1}` in a union `Λ` in the start of the cascade are cubes of
`Ω^{∼-1}_{n+1} \ 𝖱`.** -/
theorem refine_subset_innerCubes_sdiff (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ C.innerCubes hk Ω \ R := by
  intro c hc
  have hP := hΛ (mem_refine.1 hc)
  refine mem_sdiff.2 ⟨mem_innerCubes.2 (shrink_anti_left (by omega) _
    (cascadeStart_subset_shrink_two hP)), fun hcR ↦ ?_⟩
  exact disjoint_left.1 disjoint_cascadeStart_enlarge_meet hP
    (subset_enlarge _ (cover_subset_meet _ (mem_cover.2 ⟨c, hcR, rfl⟩)))

/-- **A bond of the test of a cube `□'` of `𝗌_{n+1}` does not have both ends in `Λ` if the cube of
`𝗋_{n+1}` which contains `□'` touches no cube of `Λ`**: its end in `□'^{∼2}` lies in the cubes
touching that cube (`cubeSupport_two_subset_unionSites_enlarge`). -/
theorem notMem_bondsWithin_of_mem_deviationBonds {c : (C.s (n + 1) hk).Idx}
    (hc : Disjoint (enlarge {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c}) Λ)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    b ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites Λ) :=
  disjoint_left.1 (Scales.disjoint_bondsMeeting_bondsWithin
    (((disjoint_unionSites_iff _).2 hc).mono_left
      (cubeSupport_two_subset_unionSites_enlarge C (n + 1) hk c)))
    (C.stepStarBonds_subset _ _ _ hb)

end CubeSystem

end WilsonLoop

end CoreLean
