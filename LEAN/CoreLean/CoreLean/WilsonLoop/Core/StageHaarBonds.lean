module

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

/-- **A bond which meets two sets has an end in the first within the length `L^j` of the
second**: its two ends are at most `L^j` apart (`Scales.centre_mem_siteNbhd_of_mem_bondsMeeting`).
Its home is next to that lemma (`Core/StepRegionDistance.lean`); it is here to spare the many
dependents of that file a rebuild. -/
theorem Scales.exists_mem_siteNbhd_of_mem_bondsMeeting {S : Scales} {j : ℕ} {hj : j ≤ S.k}
    {A B : Finset (Site S.size)} {b : Fin 4 × Site (S.cellNum j)}
    (hA : b ∈ S.bondsMeeting j hj A) (hB : b ∈ S.bondsMeeting j hj B) :
    ∃ x ∈ A, x ∈ siteNbhd B (S.L ^ j) := by
  rcases Scales.mem_bondsMeeting.1 hA with h | h
  · exact ⟨_, h, Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hB (Sym2.mem_mk_left _ _)⟩
  · exact ⟨_, h, Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hB (Sym2.mem_mk_right _ _)⟩

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **A bond of `𝖻(D_j)` meets no relic region of the scale `j`** of a label with isolated relic
regions: such a region lies in `X`, so its scale is at most `h`.  Below `h` the domain `D_j` is
empty, and at the scale `h` it lies outside `Z''_{h+1} ⊇ W_h^{∼1}`, beyond the reach of a bond from
`Z_h ∩ X`.

In the Core the relic regions in `X` are excluded by `def:treated-components`(iv), which keeps the
relic regions of the scales `j ≥ h` out of `X`.  Here that condition is replaced by
`Label.IsolatedRelics`, which the labels of a run have (`Density.isSpaced_label_stepOpt`), and by
the geometry of `D_h` for the relic regions of the scale `h` itself. -/
theorem notMem_relicBondsAt_of_mem_stageFineBonds (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.IsolatedRelics) {j : ℕ} (hj : j < n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ ℓ.stageFineBonds P X j hj) :
    b ∉ ℓ.relicBondsAt j (hj.le.trans ℓ.ord_le) := by
  intro hr
  obtain ⟨r, hr, hrj, hbr⟩ := mem_relicBondsAt.1 hr
  obtain ⟨x, hxD, hxr⟩ :=
    Scales.exists_mem_siteNbhd_of_mem_bondsMeeting (mem_sdiff.1 hb).1 hbr
  rw [← hrj] at hxr
  obtain ⟨hxX, hxΩ⟩ := mem_inter.1 hxD
  have hrX := hX.relic_subset_unionSites_of_mem_siteNbhd hr hxr hxX
  have hrh := hX.relic_scale_le_oldOrder hℓ hr hrX
  have hxW := hX.siteNbhd_relic_subset_oldNbhd hr hrX hrh hxr
  obtain ⟨hxΩ'', hxΩ⟩ := mem_sdiff.1 hxΩ
  rcases (hrj ▸ hrh).lt_or_eq with hjh | rfl
  · rw [reducedΩ_of_le_oldOrder (by omega)] at hxΩ''
    exact hxΩ hxΩ''
  · exact (mem_reducedΩ_iff_of_mem_unionSites (by omega) hxX).1 hxΩ''
      (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl hX.isActive.oldOrder_lt_baseOrder.le hxW)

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
