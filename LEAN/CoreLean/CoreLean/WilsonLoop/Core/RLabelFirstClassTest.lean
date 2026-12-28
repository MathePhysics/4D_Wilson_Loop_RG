module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.HistoryRegularOperation

/-!
# The test function of the new label on a component of the first class

An operation of the order `n` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`,
the new label after `lem:r-integrals`) puts the treated components `𝒵` into the region `Ω_n` of the
new label.  A component `X` of the first class forms no relic region, so that every cube of `𝗌_n`
in `X` carries a factor of the test function `χ_n(Ω_n)` of the new label: "the product of these
factors with `χ_n(X^{∼-6})` is the product over all the cubes of `𝗌_n` in `X`, which is the part in
`X` of the test function `χ_n(Ω_n)` of the new label when `X` is of the first class"
(`lem:box-tests`).  Where the new test function does not vanish, the test function `χ_n(X)` of `X`
does not vanish either: the field `V_n` is regular on `X`
(`HistoryTests.plaqDev_le_of_regionTest_ne_zero`).

## Main statements

* `Label.RChoice.TreatsSmallOld.inner_unionSites_subset_inner_densityTestRegion_rLabel`: the cubes
  of `𝗌_n` in a component of the first class are cubes of the test function of the new label.
* `HistoryTests.regionTest_unionSites_ne_zero_of_labelTest_rLabel_ne_zero`: where the test
  function of the new label does not vanish, that of a component of the first class does not.

## References

* Core, `lem:box-tests`, `def:r-operation`, `def:density`, `def:soft-test`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice}

/-- **The cubes of a component of the first class carry factors of the test function of the new
label** (Core, `lem:box-tests`: the part in `X` of the test function `χ_n(Ω_n)` of the new label is
the product over all the cubes of `𝗌_n` in `X` when `X` is of the first class), for a choice which
treats small and old components.  A cube of `X` without a factor would lie in the set `Y^{∼-6}` of a
component `Y` of the second class (`exists_mem_shrinkSites_of_notMem_inner`), which is disjoint from
`X`. -/
theorem Label.RChoice.TreatsSmallOld.inner_unionSites_subset_inner_densityTestRegion_rLabel
    (hρ : ρ.TreatsSmallOld P) (hLR : 27 < C.L * C.R n) {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ρ.first) :
    (C.s n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X) ⊆
      (C.s n ℓ.ord_le).inner (ℓ.rLabel ρ hLR).densityTestRegion := by
  intro c hc
  by_contra h
  have hzX := mem_inner.1 hc ((C.s n ℓ.ord_le).centre_mem_sites c)
  rw [← (C.s n ℓ.ord_le).cubeOf_centre c] at h
  obtain ⟨Y, hY, hzY⟩ := hρ.exists_mem_shrinkSites_of_notMem_inner hLR
    (ρ.unionSites_subset_region (ρ.first_subset hX) hzX) h
  obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
  exact disjoint_left.1 (ρ.disjoint_unionSites (ρ.first_subset hX) hYt
    fun hXY ↦ hYf (hXY ▸ hX)) hzX ((C.r n ℓ.ord_le).shrinkSites_subset _ _ hzY)

/-- **Where the test function of the new label does not vanish, that of a component of the first
class does not** (Core, `lem:box-tests`, `def:density`): the cubes of `𝗌_n` in the component carry
factors of the new test function
(`Label.RChoice.TreatsSmallOld.inner_unionSites_subset_inner_densityTestRegion_rLabel`).  So the
field `V_n` is regular on the component (`HistoryTests.plaqDev_le_of_regionTest_ne_zero`). -/
theorem HistoryTests.regionTest_unionSites_ne_zero_of_labelTest_rLabel_ne_zero {G : GaugeGroup N}
    [CompactSpace G.carrier] (H : HistoryTests C G) (hρ : ρ.TreatsSmallOld P)
    (hLR : 27 < C.L * C.R n) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.first)
    {V : GField G (C.cellNum n)} (hV : H.labelTest (ℓ.rLabel ρ hLR) V ≠ 0) :
    H.regionTest n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V ≠ 0 :=
  H.regionTest_ne_zero_of_inner_subset
    (hρ.inner_unionSites_subset_inner_densityTestRegion_rLabel hLR hX) (fun _ _ _ _ ↦ rfl) hV

end WilsonLoop

end CoreLean
