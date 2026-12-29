module

public import CoreLean.WilsonLoop.Core.BondsMeetingSets
public import CoreLean.WilsonLoop.Core.ComponentHaarBonds
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Core.StageData

/-!
# The bonds of the stages are Haar distributed bonds of the component

The stage `m = j - h` of the operation on a small and old component `X` (Core,
`def:preparatory-tests`, `lem:stage-coordinates`(iii)) integrates the field at the scale `j` on the
bonds `𝖻(D_j)` against the Haar measure.  On those of them with an end in `Ω_j` the field is the
datum `V_j` of the label (`def:successive-sequences`(ii)).  These bonds are Haar distributed bonds
of `X` (`Label.componentHaarBonds`): they have no end in `Ω_{j+1}` and meet `X` by definition, and
they meet no relic region of the scale `j`.  A relic region which such a bond meets lies in `X`,
so its scale is at most `h` if the relic regions are isolated
(`Label.IsSmallOld.relic_scale_le_oldOrder`), and a bond of the scale `h` with an end in `D_h`
keeps away from the region `Z_h ∩ X` in which such a relic region lies.

## Main statements

* `Label.IsSmallOld.notMem_relicBondsAt_of_mem_bondsMeeting`: a bond of a scale `j > h` which meets
  `X` meets no relic region of the scale `j`.
* `Label.IsSmallOld.mem_componentHaarBonds_of_mem_stageFineBonds`: a bond of `𝖻(D_j)` with an end
  in `Ω_j` is a Haar distributed bond of `X`.

## References

* Core, `def:preparatory-tests`, `def:successive-sequences`, `def:reduced-regions`,
  `lem:reduced-regions`, `lem:stage-coordinates`(iii), the relic regions after `def:label`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **A relic region which a bond from a part `S` of a small and old component `X` meets lies in
`X`**, within the length `a_j` of a point of `S`, `j` the scale of the bond and of the region
(`relic_subset_unionSites_of_mem_siteNbhd`). -/
theorem exists_relic_of_mem_relicBondsAt (hX : ℓ.IsSmallOld P X) {S : Finset (Site C.size)}
    (hS : S ⊆ (C.pi n ℓ.ord_le).unionSites X) {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)} (hbS : b ∈ C.bondsMeeting j hj S)
    (hb : b ∈ ℓ.relicBondsAt j hj) :
    ∃ r ∈ ℓ.relics, r.1 = j ∧ r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X ∧
      ∃ x ∈ S, x ∈ siteNbhd r.2 (C.L ^ r.1) := by
  obtain ⟨r, hr, hrj, hbr⟩ := mem_relicBondsAt.1 hb
  obtain ⟨x, hxS, hxr⟩ := Scales.exists_mem_siteNbhd_of_mem_bondsMeeting hbS hbr
  rw [← hrj] at hxr
  exact ⟨r, hr, hrj, hX.relic_subset_unionSites_of_mem_siteNbhd hr hxr (hS hxS), x, hxS, hxr⟩

/-- **A bond of a scale `j > h` which meets a small and old component `X` meets no relic region of
the scale `j`**, in a label with isolated relic regions: such a region lies in `X`
(`exists_relic_of_mem_relicBondsAt`), so its scale is at most `h`
(`relic_scale_le_oldOrder`).

In the Core a relic region `(Y, j)` is a component of `Z_j` other than `X`, which the freeness of
`X` keeps away from it (the paragraphs after `def:label`, `def:treated-components`(iv)); the
structure `Label` does not carry that invariant.  Here `Label.IsolatedRelics` takes its place; the
labels of a run have it (`Density.isSpaced_label_stepOpt`). -/
theorem notMem_relicBondsAt_of_mem_bondsMeeting (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.IsolatedRelics) {j : ℕ} {hj : j ≤ C.k} (hhj : P.oldOrder n < j)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ C.bondsMeeting j hj ((C.pi n ℓ.ord_le).unionSites X)) :
    b ∉ ℓ.relicBondsAt j hj := fun hr ↦ by
  obtain ⟨r, hr, hrj, hrX, -⟩ := hX.exists_relic_of_mem_relicBondsAt Subset.rfl hb hr
  have := hX.relic_scale_le_oldOrder hℓ hr hrX
  omega

/-- **A bond of `𝖻(D_j)` meets no relic region of the scale `j`** of a label with isolated relic
regions.  For `j > h` this is `notMem_relicBondsAt_of_mem_bondsMeeting`.  Below `h` the domain `D_j`
is empty, and at the scale `h` it lies outside `Z''_{h+1} ⊇ W_h^{∼1}`, beyond the reach of a bond
from `Z_h ∩ X`, in which a relic region of the scale `h` in `X` lies.

In the Core the relic regions in `X` are excluded by `def:treated-components`(iv), which keeps the
relic regions of the scales `j ≥ h` out of `X`.  Here that condition is replaced by
`Label.IsolatedRelics`, which the labels of a run have (`Density.isSpaced_label_stepOpt`), and by
the geometry of `D_h` for the relic regions of the scale `h` itself. -/
theorem notMem_relicBondsAt_of_mem_stageFineBonds (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.IsolatedRelics) {j : ℕ} (hj : j < n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ ℓ.stageFineBonds P X j hj) :
    b ∉ ℓ.relicBondsAt j (hj.le.trans ℓ.ord_le) := by
  rcases lt_or_ge (P.oldOrder n) j with hhj | hjh
  · exact hX.notMem_relicBondsAt_of_mem_bondsMeeting hℓ hhj
      (Scales.bondsMeeting_mono inter_subset_left (mem_sdiff.1 hb).1)
  intro hb'
  obtain ⟨r, hr, rfl, hrX, x, hxD, hxr⟩ :=
    hX.exists_relic_of_mem_relicBondsAt inter_subset_left (mem_sdiff.1 hb).1 hb'
  have hxW := hX.siteNbhd_relic_subset_oldNbhd hr hrX hjh hxr
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 hxD
  obtain ⟨hxΩ'', hxΩ⟩ := mem_sdiff.1 hxΩ
  rcases hjh.lt_or_eq with hjh | heq
  · rw [reducedΩ_of_le_oldOrder (by omega)] at hxΩ''
    exact hxΩ hxΩ''
  · rw [heq] at hxΩ''
    exact (mem_reducedΩ_iff_of_mem_unionSites (by omega) hxX).1 hxΩ''
      (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl hX.isActive.oldOrder_lt_baseOrder.le
        (heq ▸ hxW))

/-- **A bond of `𝖻(D_j)` with an end in `Ω_j` is a Haar distributed bond of `X`** (Core,
`def:preparatory-tests`, `def:successive-sequences`(ii), `lem:stage-coordinates`(iii)), for a label
with isolated relic regions: it has an end in `Ω_j`, none in `Ω_{j+1}`, an end in `D_j ⊆ X`, and
none in a relic region of the scale `j` (`notMem_relicBondsAt_of_mem_stageFineBonds`).  The Core
gets the last point from `def:treated-components`(iv); here `Label.IsolatedRelics`, which holds
along the run, replaces it. -/
theorem mem_componentHaarBonds_of_mem_stageFineBonds (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.IsolatedRelics) {j : ℕ} (hj : j < n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ ℓ.stageFineBonds P X j hj)
    (hbΩ : b ∈ C.bondsMeeting j (hj.le.trans ℓ.ord_le) (ℓ.Ω j)) :
    (⟨j, b⟩ : C.toScales.Bond) ∈ ℓ.componentHaarBonds X :=
  mem_componentHaarBonds.2 ⟨hj, mem_layerHaarBonds.2 ⟨hbΩ, (mem_sdiff.1 hb).2,
    hX.notMem_relicBondsAt_of_mem_stageFineBonds hℓ hj hb,
    Scales.bondsMeeting_mono inter_subset_left (mem_sdiff.1 hb).1⟩⟩

end Label.IsSmallOld

end WilsonLoop

end CoreLean
