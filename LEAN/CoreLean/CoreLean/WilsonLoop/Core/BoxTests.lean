module

public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.ReducedRegions
public import CoreLean.WilsonLoop.Core.ShortBox

@[expose] public section

/-!
# The tests of the new region in a small and old component — the geometry of `lem:box-tests`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
resamples, in a small and old component `X` of a label of the order `n`, the field `V_n` on the
bonds with an end in the box `Λ_X`, and the new label (the text after `lem:r-integrals`) has the
test function `χ_n(Ω'_n)` over the cubes of `𝗌_n` in `Ω_n ∪ 𝒵` which lie in none of the sets
`Y^{∼-6}` of its relic regions, among them the components `(Y, n)` of the second class.
`lem:box-tests` says, with its proof, that the factors of `χ_n(Ω_n)` are among those of the new
test function, and that "the fields which these factors read are not changed by the operation".
This file proves both, with the facts of the proof:

* `X^{∼-6} = W_{n-1}^{∼4}` (`IsSmallOld.shrinkSites_eq_oldNbhd`), so `X^{∼-6}` misses `Ω_n`,
  for `X \ Ω_n = W_{n-1}^{∼8}`;
* the set `□^{∼4}` which the plaquette test of a cube `□` of `𝗌_n` in `Ω_n` reads misses the box
  `Λ_X ⊂ W_{n-1}` (`IsSmallOld.disjoint_cubeSupport_treatedBox`), the cubes of `𝗌_n` being
  finer than those of `𝗋_n`.

It also proves that the box lies in `𝒵^{∼-2}` (`IsSmallOld.treatedBox_subset_shrunkRegion`), the
set off which `def:history`(iii)(b) asks the new data to be the old ones.

## Main statements

* `Label.IsSmallOld.shrinkSites_eq_oldNbhd`: `X^{∼-6} = W_{n-1}^{∼4}` (the proof of
  `lem:box-tests`), for a component which does not wrap around the torus;
  `IsSmallOld.disjoint_shrinkSites_Ω`: `X^{∼-6}` misses `Ω_n`.
* `Label.IsSmallOld.disjoint_cubeSupport_treatedBox`: the plaquette test of a cube of `𝗌_n` with
  its centre in `Ω_n` does not read the field on `Λ_X`.
* `Label.IsSmallOld.treatedBox_subset_shrunkRegion`: `Λ_X ⊂ 𝒵^{∼-2}`.
* `Label.RChoice.SecondClassInShortBox`: the components of the second class of an operation lie
  in short boxes; `Label.RChoice.secondClassInShortBox_of_size`: so they do if `100 M R_n a_n` is
  shorter than the torus.
* `Label.densityTestRegion_subset_densityTestRegion_rLabel`: the region of the test function
  `χ_n(Ω_n)` of a label lies in that of the new label.
* `HistoryTests.regionTest_ne_zero_of_inner_subset`: the test function of fewer cubes, at a field
  which agrees with another on the sets `□^{∼4}` of these cubes, does not vanish where the first
  does not.
* `HistoryTests.labelTest_ne_zero_of_rLabel` (the consequence of `lem:box-tests` used for
  `def:density`(iv)): where the test function
  `χ_n(Ω'_n)` of the new label does not vanish at a field `V_n`, the test function `χ_n(Ω_n)` of
  the old label does not vanish at every field which agrees with `V_n` off the bonds with an end in
  the boxes.

## Implementation notes

* **Short components.**  `X^{∼-6} = W_{n-1}^{∼4}` needs `X` not to wrap around the torus, which
  the Core leaves implicit and which neither its setting nor ours implies (ledger #481); the
  hypothesis is `Cubes.InShortBox` of the sites of `X`, as for
  `Label.IsSmallOld.isFreeDataRegion`.  Without it the statement fails: a component which wraps
  around the torus in a direction is the whole circle there, and so is `X^{∼-6}`, which can then
  meet `Ω_n` (when `W_{n-1}^{∼8}` does not wrap).  Only the components of the second class need
  it, those whose sets `Y^{∼-6}` the new test function omits: the named assumption
  `Label.RChoice.SecondClassInShortBox`, which follows from a size condition on the torus
  (`Label.RChoice.secondClassInShortBox_of_size`).

## References

* Core, `lem:box-tests` and its proof, `lem:reduced-regions`(i), (ii), `def:treated-components`,
  the new label after `lem:r-integrals`, `def:history`(iii)(b), `def:density`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

namespace Label

namespace IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **`X \ Ω_n = W_{n-1}^{∼8}`**: `eq:old-component` at `j = n - 1`. -/
theorem unionSites_sdiff_Ω_eq_oldNbhd :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n = ℓ.oldNbhd X (n - 1) 8 := by
  have h := hX.oldOrder_lt
  have := hX.sdiff_Ω (n - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

/-- **`W_{n-1}^{∼k}` misses `Ω_n` for `k ≤ 8`.** -/
theorem disjoint_oldNbhd_Ω {k : ℕ} (hk : k ≤ 8) : Disjoint (ℓ.oldNbhd X (n - 1) k) (ℓ.Ω n) :=
  disjoint_left.2 fun _ hx hΩ ↦
    (mem_sdiff.1 (hX.unionSites_sdiff_Ω_eq_oldNbhd ▸ oldNbhd_mono hk hx)).2 hΩ

/-- **`Λ_X ⊂ W_{n-1}`** (Core, the proof of `lem:reduced-regions`(ii)). -/
theorem treatedBox_subset_oldNbhd : ℓ.treatedBox P X ⊆ ℓ.oldNbhd X (n - 1) 0 := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  exact hX.oldNbhd_subset_oldNbhd h1.le (by omega) (by omega) (by norm_num)

/-- **`X^{∼-6} = W_{n-1}^{∼4}`** (Core, the proof of `lem:box-tests`), the operation `∼` being that
of `𝗋_n`, for a small and old component which does not wrap around the torus: `X = W_{n-1}^{∼10}`
(`unionSites_eq_oldNbhd`) and `W_{n-1}` is a box of cubes of `𝗋_n` (`isBox_oldNbhd`), so removing
six layers from `W_{n-1}^{∼10}` leaves `W_{n-1}^{∼4}`
(`Cubes.IsBox.shrink_enlargeIter_add`). -/
theorem shrinkSites_eq_oldNbhd (hS : InShortBox ((C.pi n ℓ.ord_le).unionSites X)) :
    (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6 = ℓ.oldNbhd X (n - 1) 4 := by
  have h := hX.oldOrder_lt
  have hbox := hX.isBox_oldNbhd (j := n - 1) (by omega) (by omega) 0
  rw [hX.unionSites_eq_oldNbhd] at hS ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hS hbox ⊢
  rw [oldNbhd_of_lt (Nat.lt_succ_self m)] at hS hbox ⊢
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), CubeGrid.shrinkSites, inner_unionSites]
  have hO : IsBox (ℓ.oldCubes X (Nat.lt_succ_self m)) := by
    simpa using isBox_of_isBox_unionSites hbox
  rw [hO.shrink_enlargeIter_add 4 6 (inShortBox_of_inShortBox_unionSites hS)]

/-- **`X^{∼-6}` misses `Ω_n`** (Core, `lem:box-tests`: the cubes of `𝗌_n` in `Ω_n` are not those
of `X^{∼-6}`), for a small and old component which does not wrap around the torus:
`X^{∼-6} = W_{n-1}^{∼4} ⊂ W_{n-1}^{∼8} = X \ Ω_n`. -/
theorem disjoint_shrinkSites_Ω (hS : InShortBox ((C.pi n ℓ.ord_le).unionSites X)) :
    Disjoint ((C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6) (ℓ.Ω n) := by
  rw [hX.shrinkSites_eq_oldNbhd hS]
  exact hX.disjoint_oldNbhd_Ω (by norm_num)

/-- **The plaquette test of a cube of `𝗌_n` with its centre in `Ω_n` does not read the field on the
box** (Core, the proof of `lem:box-tests`): the set `□^{∼4}` lies in the cubes of `𝗋_n` touching
the cube of the centre of `□` (`CubeSystem.disjoint_cubeSupport_unionSites`), which is not in
`W_{n-1}^{∼1} ⊂ X \ Ω_n`; so `□^{∼4}` misses `W_{n-1} ⊃ Λ_X`. -/
theorem disjoint_cubeSupport_treatedBox {c : (C.s n ℓ.ord_le).Idx}
    (hc : (C.s n ℓ.ord_le).centre c ∈ ℓ.Ω n) :
    Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) := by
  have h := hX.oldOrder_lt
  have hΩ := hX.disjoint_oldNbhd_Ω (k := 1) (by norm_num)
  refine Disjoint.mono_right hX.treatedBox_subset_oldNbhd ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hΩ ⊢
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), enlargeIter_zero]
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), enlargeIter_one] at hΩ
  refine CubeSystem.disjoint_cubeSupport_unionSites le_rfl ℓ.ord_le c (fun hcZ ↦ ?_)
    (by have := C.three_le_L; nlinarith)
  exact disjoint_left.1 hΩ (mem_unionSites.2 hcZ) hc

/-- **The box lies in `𝒵^{∼-2}`** (Core, `def:history`(iii)(b) with `lem:reduced-regions`(ii)):
`Λ_X` is at the distance `10 M R_n a_n` from the complement of `X ⊂ 𝒵`, more than the three sides
of the cubes of `𝗋_n` which the inner part `𝒵^{∼-2}` asks
(`CubeGrid.subset_shrinkSites_of_distGE`). -/
theorem treatedBox_subset_shrunkRegion {ρ : ℓ.RChoice} (hXρ : X ∈ ρ.treated) :
    ℓ.treatedBox P X ⊆ ρ.shrunkRegion :=
  subset_shrinkSites_of_distGE <| hX.distGE_treatedBox_compl.mono
    (by rw [CubeSystem.r_side]; omega) Subset.rfl
    (compl_subset_compl.2 (ρ.unionSites_subset_region hXρ))

end IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace RChoice

/-- **The components of the second class of an operation lie in short boxes**: the sites of each
component `Y ∈ 𝒳 \ 𝒳₁` lie in a box shorter than the torus (`Cubes.InShortBox`).  The proof of
`lem:box-tests` takes `W_{n-1}` to be a product of intervals and reads
`(W_{n-1}^{∼10})^{∼-6} = W_{n-1}^{∼4}` off it; this holds only if `Y = W_{n-1}^{∼10}` does not wrap
around the torus, which the Core leaves implicit (ledger #481).  Without it the step is false:
if, in one direction, `W_{n-1}` has `w` cubes of `𝗋_n` and the torus `m` with
`w + 16 < m ≤ w + 20`, then `Y` wraps around and `Y^{∼-6}` is the whole circle there, while
`W_{n-1}^{∼8} = Y \ Ω_n` does not, so `Y^{∼-6}` meets `Ω_n`.  It follows from a size condition on
the torus (`secondClassInShortBox_of_size`). -/
def SecondClassInShortBox (ρ : ℓ.RChoice) : Prop :=
  ∀ Y ∈ ρ.treated \ ρ.first, InShortBox ((C.pi n ℓ.ord_le).unionSites Y)

/-- **The components of the second class lie in short boxes if `100 M R_n a_n` is shorter than the
torus**: each is a box of at most `100` cubes of `𝗋_n` per side (`RChoice.isRelicBox`). -/
theorem secondClassInShortBox_of_size (ρ : ℓ.RChoice)
    (hsize : 100 * (C.M * C.R n * C.L ^ n) < C.size) : ρ.SecondClassInShortBox := by
  intro Y hY
  obtain ⟨hm, c, l, hl, he⟩ := ρ.isRelicBox Y hY
  rw [he]
  refine inShortBox_unionSites_box c fun μ ↦ ?_
  rw [C.r_side hm]
  calc C.M * C.R n * C.L ^ n * l μ ≤ C.M * C.R n * C.L ^ n * 100 :=
        Nat.mul_le_mul_left _ (hl μ).2
    _ < C.size := by rw [mul_comm]; exact hsize

end RChoice

variable {P : OperationParams} {ρ : ℓ.RChoice}

/-- **The region of the test function of a label lies in that of the new label** (Core,
`lem:box-tests`: the factors of `χ_n(Ω_n)` are factors of the new test function), for a choice
which treats small and old components, those of the second class lying in short boxes
(`RChoice.SecondClassInShortBox`, ledger #481).
The new region is `Ω_n ∪ 𝒵` without the sets `Y^{∼-6}` of the relic regions of the new label: those
of the old label which it keeps, and those of the components of the second class, which miss `Ω_n`
(`IsSmallOld.disjoint_shrinkSites_Ω`). -/
theorem densityTestRegion_subset_densityTestRegion_rLabel (hρ : ρ.TreatsSmallOld P)
    (hS : ρ.SecondClassInShortBox) (hLR : 27 < C.L * C.R n) :
    ℓ.densityTestRegion ⊆ (ℓ.rLabel ρ hLR).densityTestRegion := by
  intro x hx
  obtain ⟨hΩ, hrel⟩ := mem_densityTestRegion.1 hx
  refine mem_densityTestRegion.2 ⟨ℓ.Ω_subset_rLabel_Ω ρ hLR n hΩ, fun r hr hxr ↦ ?_⟩
  obtain ⟨hr, hrn⟩ := mem_relicsAt.1 hr
  rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨Y, hY, rfl⟩ | ⟨hr', -⟩
  · exact disjoint_left.1 ((hρ Y (mem_sdiff.1 hY).1).disjoint_shrinkSites_Ω (hS Y hY)) hxr hΩ
  · exact hrel r (mem_relicsAt.2 ⟨hr', hrn⟩) hxr

end Label

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)

/-- **The test function of fewer cubes does not vanish where that of more cubes does not**, at a
field which agrees with the other on the sets `□^{∼4}` of the fewer cubes (Core, `def:soft-test`,
`lem:box-tests`): every cube of `𝗌_j` in `X'` is a cube of `X`, and its factor `χ̄(f_□ / ε_j)` reads
the field on `□^{∼4}` only (`CubeTestParams.test_congr`). -/
theorem regionTest_ne_zero_of_inner_subset {j : ℕ} {hj : j ≤ C.k} {X X' : Finset (Site C.size)}
    {V V' : GField G (C.cellNum j)} (hXX' : (C.s j hj).inner X' ⊆ (C.s j hj).inner X)
    (hVV' : ∀ c ∈ (C.s j hj).inner X',
      EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V')
    (h : H.regionTest j hj X V ≠ 0) : H.regionTest j hj X' V' ≠ 0 := by
  unfold regionTest at h ⊢
  split_ifs at h ⊢
  · exact one_ne_zero
  rw [CubeTestParams.testProduct_eq_softProduct, softProduct] at h ⊢
  refine prod_ne_zero_iff.2 fun c hc ↦ ?_
  rw [← H.cubeTest.test_congr (hVV' c hc)]
  exact prod_ne_zero_iff.1 h c (hXX' hc)

variable {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice}

/-- **The tests of the new region in the small and old components** (the consequence of Core
`lem:box-tests` used for `def:density`(iv)): where
the test function `χ_n(Ω'_n)` of the new label does not vanish at a gauge field `V_n` of
`T^{(n)}`, the test function `χ_n(Ω_n)` of the old label does not vanish at a field `V'_n` which
agrees with `V_n` off the bonds with an end in the boxes `Λ_X` of the treated components; "the
fields which these factors read are not changed by the operation".  The cubes of `χ_n(Ω_n)` are
cubes of `χ_n(Ω'_n)` (`Label.densityTestRegion_subset_densityTestRegion_rLabel`), and their sets
`□^{∼4}` miss the boxes (`Label.IsSmallOld.disjoint_cubeSupport_treatedBox`).  The components of
the second class are to lie in short boxes (`Label.RChoice.SecondClassInShortBox`, ledger #481). -/
theorem labelTest_ne_zero_of_rLabel (hρ : ρ.TreatsSmallOld P)
    (hS : ρ.SecondClassInShortBox) (hLR : 27 < C.L * C.R n) {V V' : GField G (C.cellNum n)}
    (hVV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V b.1 b.2 = V' b.1 b.2)
    (h : H.labelTest (ℓ.rLabel ρ hLR) V ≠ 0) : H.labelTest ℓ V' ≠ 0 :=
  H.regionTest_ne_zero_of_inner_subset
    (inner_mono (Label.densityTestRegion_subset_densityTestRegion_rLabel hρ hS hLR))
    (fun c hc ↦ Scales.eqOnBondsIn_pointsIn_of_disjoint
      ((disjoint_biUnion_right _ _ _).2 fun X hX ↦ (hρ X hX).disjoint_cubeSupport_treatedBox
        (ℓ.densityTestRegion_subset_Ω (mem_inner.1 hc (centre_mem_sites c)))) hVV') h

end HistoryTests

end WilsonLoop

end CoreLean
