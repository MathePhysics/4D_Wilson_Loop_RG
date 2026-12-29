module

public import CoreLean.WilsonLoop.Core.TouchComponentFamilies
public import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Core.LocalDensity
public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# Small and old components of labels which agree near them

Whether a union `X` of cubes is a small and old component of the region `Z_n` of a label (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:treated-components`) is decided by the sets of the
label in `X^{∼1}`, with the operation of `𝗋_n`, except for the freeness (v), which refers to the
other components of `Z_n`.  The proof of `lem:local-density-seeds` uses this for the labels of two
terms of a local density whose histories agree near `X`.

## Main statements

* `CoreLean.WilsonLoop.Label.AgreeIn.mem_largeComponents`: the components of `Z_n` for labels which
  agree near them; for the cubes see `Label.AgreeIn.mem_largeCubes_iff` (`Core/LocalDensity`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.refine_cover`: a small and old component, as a union of
  cubes of `𝗋_n`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.of_agreeIn`: the transport of `def:treated-components`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n}

/-! ### Labels which agree in a set -/

/-- **A component of `Z_n` is a component for every label which agrees with the given one in
`X^{∼1}`**, with the operation of `𝗋_n`. -/
theorem AgreeIn.mem_largeComponents {X : Finset (C.pi n ℓ.ord_le).Idx}
    (h : ℓ.AgreeIn ℓ' ((C.r n ℓ.ord_le).unionSites
      (enlargeIter 1 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))))
    (hX : X ∈ ℓ.largeComponents) : X ∈ ℓ'.largeComponents := by
  refine mem_touchComponents_of_forall_mem_enlarge_iff hX fun c hc ↦ h.mem_largeCubes_iff
    ((sites_subset_unionSites_iff (C.pi_side_dvd_r ℓ.ord_le)).2 ?_)
  obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 hc
  exact mem_enlargeIter.2 ⟨_, mem_cover.2 ⟨d, hd, rfl⟩,
    Touch.parent (C.pi_side_dvd_r ℓ.ord_le) hdc⟩

/-! ### Small and old components -/

variable {P : OperationParams}

/-- **A small and old component as a union of cubes of `𝗋_n`.** -/
theorem IsSmallOld.refine_cover {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) :
    refine (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X) = X :=
  hX.isUnion_r.refine_cover (C.pi_side_dvd_r ℓ.ord_le)

/-- **The transport of `def:treated-components`** (Core, the proof of `lem:local-density-seeds`): a
small and old component `X` of `Z_n` is a small and old component for every label which agrees with
the given one in `X^{∼1}`, with the operation of `𝗋_n`, and in which `X` is free. -/
theorem IsSmallOld.of_agreeIn {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (h : ℓ.AgreeIn ℓ' ((C.r n ℓ.ord_le).unionSites
      (enlargeIter 1 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))))
    (hfree : ∀ X' ∈ ℓ'.largeComponents, X' ≠ X →
      Disjoint (enlargeIter (2 * P.width + 2) (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X))
        (enlargeIter P.width (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X'))) :
    ℓ'.IsSmallOld P X := by
  have hXS : (C.pi n ℓ.ord_le).unionSites X ⊆ (C.r n ℓ.ord_le).unionSites
      (enlargeIter 1 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)) :=
    (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X).trans
      (unionSites_mono (subset_enlargeIter 1 _))
  have hZ := h.Z_inter_eq hXS
  have hold : ∀ j k, ℓ'.oldNbhd X j k = ℓ.oldNbhd X j k := fun j k ↦ by
    by_cases hj : j < n
    · rw [oldNbhd_of_lt hj, oldNbhd_of_lt hj, oldCubes, oldCubes]
      congr 3
      refine unionSites_injective ?_
      rw [unionSites_largeCubes_inter_refine hj.le, unionSites_largeCubes_inter_refine hj.le]
      exact (hZ j).symm
    · simp only [oldNbhd, hj, ↓reduceDIte]
  exact
    { mem_largeComponents := h.mem_largeComponents hX.mem_largeComponents
      isActive := hX.isActive
      inCube := hX.inCube
      inShortBox := hX.inShortBox
      isBox_inter := fun j hj hjn ↦ hZ j ▸ hX.isBox_inter j hj hjn
      inCube_inter := fun j hj hjn ↦ hZ j ▸ hX.inCube_inter j hj hjn
      sdiff_Ω := fun j hj hjn ↦ by
        rw [hold, ← hX.sdiff_Ω j hj hjn]
        ext x
        simp only [mem_sdiff]
        exact and_congr_right fun hx ↦ not_congr (h.mem_Ω_iff (hXS hx) _).symm
      Z_inter := fun j hj hjn ↦ by rw [hold, ← hX.Z_inter j hj hjn, hZ]
      S_inter := fun j hj hjn ↦ by
        have hS : ℓ'.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X =
            ℓ.S (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X := by
          ext x
          simp only [mem_inter]
          exact and_congr_left fun hx ↦ (h.mem_S_iff (hXS hx) _).symm
        rw [hS, hX.S_inter j hj hjn]
        have hd := C.r_side_dvd_r_of_le (Nat.succ_le_of_lt hjn) ℓ.ord_le
        ext x
        simp only [mem_inter, mem_sdiff, shrinkSites, mem_unionSites (g := C.r (j + 1) _),
          mem_shrink]
        refine and_congr_right fun hx ↦ and_congr (h.mem_Ω_iff (hXS hx) _) (not_congr
          (forall₂_congr fun c hc ↦ ?_))
        have hcS : (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).sites c ⊆ (C.r n ℓ.ord_le).unionSites
            (enlargeIter 1 (cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) X)) := fun y hy ↦ by
          refine mem_unionSites.2 (mem_enlargeIter.2 ⟨(C.r n ℓ.ord_le).cubeOf x,
            mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) X hx), ?_⟩)
          rw [← parent_cubeOf hd x, ← parent_cubeOf hd y, mem_sites.1 hy]
          exact Near.parent hd hc
        rw [mem_inner, mem_inner]
        exact forall₂_congr fun y hy ↦ h.mem_Ω_iff (hcS hy) _
      free := hfree }

end Label

end CoreLean.WilsonLoop
