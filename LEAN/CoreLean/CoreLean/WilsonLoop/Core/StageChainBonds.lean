module

public import CoreLean.WilsonLoop.Core.RLabelComponents
public import CoreLean.WilsonLoop.Core.StageHaarBonds

/-!
# The bonds of successive stages of a small and old component

The stages `m = j - h`, `h ≤ j < n`, of the operation on a small and old component `X` (Core,
`sec:preparatory`) are changes of variables chained downwards: the stage `j` writes the field
`V^{(m)}_j` on `𝖻(D_j)` in terms of the averages `W` on `𝖼(D_j)` and the coordinates `B_j`
(`lem:stage-coordinates`).  To compose them one needs to know how the bonds of neighbouring stages
fit together, and where the chain begins and ends.

* **Between two stages.** A bond of `𝖻(D_{j+1})` with no end in `Ω_{j+1}` is a bond of `𝖼(D_j)`
  (the proof of `lem:stage-coordinates`(i), `lem:preparatory-geometry`(iii),(iv)): its end in
  `D_{j+1}` lies in `X ∩ Ω''_{j+2} ⊆ X ∩ Ω''_{j+1}` and outside `Ω_{j+1}`, hence in `D_j`.  The
  other bonds of `𝖻(D_{j+1})`, those with an end in `Ω_{j+1}`, carry the data `V_{j+1}` of the
  label, and no bond of `𝖼(D_j)` is among them.  So the field of the stage `j + 1` is the field
  of the label on the bonds of `𝖻(D_{j+1})` with an end in `Ω_{j+1}`, together with the averages
  `W` of the stage `j` on `𝖼(D_j) ∩ 𝖻(D_{j+1})`.
* **The first stage.** Every bond of `𝖻(D_h)` has an end in `Ω_h`, since `D_h ⊆ Ω''_{h+1} ⊆ Ω''_h =
  Ω_h` (`lem:reduced-regions`): the field of the first stage is the field of the label.
* **The last stage.** At the order `n = j + 1` the slab of `X` (`Label.slabBonds`: the bonds of
  `T^{(n)}` of the component off its box) is `𝖼(D_{n-1})` without the bonds of the box `Λ_X`.  A
  bond of the component has no end in `Ω_n` (with isolated relic regions none of the scale `n`
  meets `X`), and its end in `X \ Ω_n` lies in `D_{n-1}` or in `Z''_n ⊆ Λ_X`.  So the averages `W`
  of the last stage off the box are the field `V_n` of the term on the slab, over which the
  integral of the component is taken (`ComponentIntegral.IsOverSlab`).

## Main statements

* `Label.IsSmallOld.stageCoarseBonds_inter_stageFineBonds_succ`: `𝖼(D_j) ∩ 𝖻(D_{j+1})` is the set
  of the bonds of `𝖻(D_{j+1})` with no end in `Ω_{j+1}`.
* `Label.IsSmallOld.stageFineBonds_oldOrder_subset`: the bonds of `𝖻(D_h)` have an end in `Ω_h`.
* `Label.IsSmallOld.componentBonds_eq`: the bonds of a small and old component are the bonds which
  meet it and have no end in `Ω_n`, as in Core `def:density`(iv).
* `Label.IsSmallOld.slabBonds_eq`: the slab is `𝖼(D_{n-1})` without the bonds of the box.

## References

* Core, `def:successive-sequences`, `def:preparatory-tests`, `lem:preparatory-geometry`,
  `lem:reduced-regions`, `lem:stage-coordinates`, `def:density`(iv), `def:reduced-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

/-- **A bond with an end in `A` and none in `B` has an end in `A \ B`.**  Its home is next to
`Scales.bondsMeeting_union` (`Core/MinimalSequence.lean`); it is here to spare the many dependents
of that file a rebuild. -/
theorem Scales.bondsMeeting_sdiff_subset {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    (A B : Finset (Site S.size)) :
    S.bondsMeeting j hj A \ S.bondsMeeting j hj B ⊆ S.bondsMeeting j hj (A \ B) := fun _ hb ↦ by
  obtain ⟨hA, hB⟩ := mem_sdiff.1 hb
  rw [Scales.mem_bondsMeeting, not_or] at hB
  exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hA).imp
    (fun h ↦ mem_sdiff.2 ⟨h, hB.1⟩) fun h ↦ mem_sdiff.2 ⟨h, hB.2⟩)

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

section Stages

variable (hX : ℓ.IsSmallOld P X)
include hX

/-! ### The sets `D_j` of successive stages -/

/-- **`D_h ⊆ Ω_h`**: `D_h ⊆ Ω''_{h+1} ⊆ Ω''_h = Ω_h` (Core, `lem:reduced-regions`,
`def:successive-sequences`(iv)). -/
theorem stageDomain_oldOrder_subset_Ω :
    ℓ.stageDomain P X (P.oldOrder n) ⊆ ℓ.Ω (P.oldOrder n) := fun _ hx ↦ by
  have h := hX.reducedΩ_succ_subset _ (mem_sdiff.1 (mem_inter.1 hx).2).1
  rwa [reducedΩ_of_le_oldOrder le_rfl] at h

/-- **`D_{j+1} \ Ω_{j+1} ⊆ D_j`**: a point of `D_{j+1}` lies in `X ∩ Ω''_{j+2} ⊆ X ∩ Ω''_{j+1}`
(Core, `def:successive-sequences`(iv), `lem:preparatory-geometry`(iii)). -/
theorem stageDomain_succ_sdiff_Ω_subset (j : ℕ) :
    ℓ.stageDomain P X (j + 1) \ ℓ.Ω (j + 1) ⊆ ℓ.stageDomain P X j := fun _ hx ↦ by
  obtain ⟨hxD, hxΩ⟩ := mem_sdiff.1 hx
  obtain ⟨hxX, hxΩ''⟩ := mem_inter.1 hxD
  exact mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨hX.reducedΩ_succ_subset _ (mem_sdiff.1 hxΩ'').1, hxΩ⟩⟩

/-! ### The bonds of successive stages -/

/-- **The bonds of `𝖻(D_h)` have an end in `Ω_h`** (Core, `lem:reduced-regions`): the field of the
first stage is the field of the label. -/
theorem stageFineBonds_oldOrder_subset (hh : P.oldOrder n < n) :
    ℓ.stageFineBonds P X (P.oldOrder n) hh ⊆
      C.bondsMeeting (P.oldOrder n) (hh.trans_le ℓ.ord_le).le (ℓ.Ω (P.oldOrder n)) :=
  fun _ hb ↦ Scales.bondsMeeting_mono hX.stageDomain_oldOrder_subset_Ω (mem_stageFineBonds.1 hb).1

/-- **A bond of `𝖻(D_{j+1})` with no end in `Ω_{j+1}` is a bond of `𝖼(D_j)`** (Core, the proof of
`lem:stage-coordinates`(i), `lem:preparatory-geometry`(iii),(iv)): there the field of the stage
`j + 1` is the average `W` which the stage `j` writes on `𝖼(D_j)`. -/
theorem stageFineBonds_succ_sdiff_subset {j : ℕ} (hj : j + 1 < n) :
    ℓ.stageFineBonds P X (j + 1) hj \
        C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)) ⊆
      ℓ.stageCoarseBonds P X j (Nat.lt_of_succ_lt hj) := fun b hb ↦ by
  obtain ⟨hbF, hbΩ⟩ := mem_sdiff.1 hb
  refine mem_stageCoarseBonds.2 ⟨Scales.bondsMeeting_mono (hX.stageDomain_succ_sdiff_Ω_subset j)
    (Scales.bondsMeeting_sdiff_subset _ _ (mem_sdiff.2 ⟨(mem_stageFineBonds.1 hbF).1, hbΩ⟩)), hbΩ⟩

/-- **The bonds which two successive stages share** (Core, `def:preparatory-tests`, the proof of
`lem:stage-coordinates`(i)): `𝖼(D_j) ∩ 𝖻(D_{j+1})` is the set of the bonds of `𝖻(D_{j+1})` with no
end in `Ω_{j+1}`.  On the other bonds of `𝖻(D_{j+1})` the field of the stage `j + 1` is the datum
`V_{j+1}` of the label. -/
theorem stageCoarseBonds_inter_stageFineBonds_succ {j : ℕ} (hj : j + 1 < n) :
    ℓ.stageCoarseBonds P X j (Nat.lt_of_succ_lt hj) ∩ ℓ.stageFineBonds P X (j + 1) hj =
      ℓ.stageFineBonds P X (j + 1) hj \
        C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)) := by
  refine Subset.antisymm (fun b hb ↦ ?_) fun b hb ↦
    mem_inter.2 ⟨hX.stageFineBonds_succ_sdiff_subset hj hb, (mem_sdiff.1 hb).1⟩
  obtain ⟨hbC, hbF⟩ := mem_inter.1 hb
  exact mem_sdiff.2 ⟨hbF, (mem_stageCoarseBonds.1 hbC).2⟩

end Stages

/-! ### The bonds of the component and its slab -/

section Component

variable (hX : ℓ.IsSmallOld P X) (hℓ : ℓ.IsolatedRelics)
include hX hℓ

/-- **A bond of `T^{(n)}` which meets a small and old component meets no relic region of the scale
`n`**, in a label with isolated relic regions: the relic region would lie in `X`, so its scale would
be at most `h < n` (`relic_scale_le_oldOrder`). -/
theorem notMem_relicBonds_of_mem_regionBonds {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.regionBonds X) : b ∉ ℓ.relicBonds := fun hr ↦ by
  obtain ⟨r, hr, hrn, hbr⟩ := ℓ.mem_relicBonds.1 hr
  obtain ⟨x, hxX, hxr⟩ := Scales.exists_mem_siteNbhd_of_mem_bondsMeeting hb hbr
  rw [← hrn] at hxr
  have := hX.relic_scale_le_oldOrder hℓ hr (hX.relic_subset_unionSites_of_mem_siteNbhd hr hxr hxX)
  have := hX.oldOrder_lt
  omega

/-- **The bonds of a small and old component** (Core, `def:density`(iv)): the bonds of `T^{(n)}`
which meet `X` and have no end in `Ω_n`.  The relic regions of the scale `n`, which
`Label.componentBonds` adds to these (ledger #79), do not meet `X` if they are isolated. -/
theorem componentBonds_eq :
    ℓ.componentBonds X = ℓ.regionBonds X \ ℓ.innerBonds := by
  ext b
  simp only [mem_componentBonds, mem_sdiff, mem_haarBonds, not_and, not_not]
  exact and_congr_right fun hb ↦
    ⟨fun h hi ↦ hX.notMem_relicBonds_of_mem_regionBonds hℓ hb (h hi), fun h hi ↦ (h hi).elim⟩

end Component

section Slab

variable {j : ℕ} {ℓ : Label C (j + 1)} {P : ROperationParams}
  {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **`X \ Ω_n ⊆ D_{n-1} ∪ Λ_X`**, `n = j + 1` (Core, `lem:preparatory-geometry`(iii),
`lem:reduced-regions`(i)): in `X` the complement of `Ω''_n` is `Z''_n ⊆ Λ_X`. -/
theorem unionSites_sdiff_Ω_subset :
    (C.pi (j + 1) ℓ.ord_le).unionSites X \ ℓ.Ω (j + 1) ⊆
      ℓ.stageDomain P.toOperationParams X j ∪ ℓ.treatedBox P.toOperationParams X := fun x hx ↦ by
  obtain ⟨hxX, hxΩ⟩ := mem_sdiff.1 hx
  by_cases hx'' : x ∈ ℓ.reducedΩ P.toOperationParams X (j + 1)
  · exact mem_union_left _ (mem_inter.2 ⟨hxX, mem_sdiff.2 ⟨hx'', hxΩ⟩⟩)
  · rw [mem_reducedΩ_iff_of_mem_unionSites hX.oldOrder_lt hxX, not_not] at hx''
    exact mem_union_right _ (hX.reducedRegion_self_subset_treatedBox hx'')

/-- **The slab of a small and old component is `𝖼(D_{n-1})` without the bonds of the box**, `n = j
+ 1` (Core, `def:density`(iv), `def:preparatory-tests`, `lem:preparatory-geometry`(iii)), in a label
with isolated relic regions: on the slab the averages `W` which the last stage writes on
`𝖼(D_{n-1})` are the field `V_n` of the term. -/
theorem slabBonds_eq (hℓ : ℓ.IsolatedRelics) :
    ℓ.slabBonds P X =
      ℓ.stageCoarseBonds P.toOperationParams X j j.lt_succ_self \ ℓ.treatedBoxBonds P X := by
  rw [slabBonds, hX.componentBonds_eq hℓ]
  refine Subset.antisymm (fun b hb ↦ ?_) fun b hb ↦ ?_
  · obtain ⟨hbR, hbB⟩ := mem_sdiff.1 hb
    obtain ⟨hbX, hbΩ⟩ := mem_sdiff.1 hbR
    have hb' := Scales.bondsMeeting_mono hX.unionSites_sdiff_Ω_subset
      (Scales.bondsMeeting_sdiff_subset _ _ hbR)
    rw [Scales.bondsMeeting_union, mem_union] at hb'
    exact mem_sdiff.2 ⟨mem_stageCoarseBonds.2 ⟨hb'.resolve_right hbB, hbΩ⟩, hbB⟩
  · obtain ⟨hbC, hbB⟩ := mem_sdiff.1 hb
    obtain ⟨hbD, hbΩ⟩ := mem_stageCoarseBonds.1 hbC
    exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨Scales.bondsMeeting_mono inter_subset_left hbD, hbΩ⟩, hbB⟩

/-- **The slab lies in `𝖼(D_{n-1})`**, `n = j + 1` (`slabBonds_eq`). -/
theorem slabBonds_subset_stageCoarseBonds (hℓ : ℓ.IsolatedRelics) :
    ℓ.slabBonds P X ⊆ ℓ.stageCoarseBonds P.toOperationParams X j j.lt_succ_self :=
  (hX.slabBonds_eq hℓ).subset.trans sdiff_subset

end Slab

end Label.IsSmallOld

end WilsonLoop

end CoreLean
