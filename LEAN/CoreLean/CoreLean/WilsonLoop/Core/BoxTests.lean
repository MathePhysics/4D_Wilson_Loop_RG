module

public import CoreLean.WilsonLoop.Core.TouchComponents
public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.ReducedRegions
public import CoreLean.WilsonLoop.Core.ShortBox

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

Conversely, the lemma says that the factors of the new test function are those of `χ_n(Ω_n)`, those
of the cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}`, which a term of a fresh density carries, and those of
`χ_n(X^{∼-6})` for the components of the first class: every cube of the new test function is one of
these (`Label.inner_densityTestRegion_rLabel_subset`), so the new test function does not vanish
where these tests do not (`HistoryTests.labelTest_rLabel_ne_zero`).  This direction needs no
component to lie in a short box: `W_{n-1}^{∼4} ⊂ X^{∼-6}` holds for every component
(`IsSmallOld.oldNbhd_subset_shrinkSites`).

It also proves that the box lies in `𝒵^{∼-2}` (`IsSmallOld.treatedBox_subset_shrunkRegion`), the
set off which `def:history`(iii)(b) asks the new data to be the old ones.

## Main statements

* `Label.IsSmallOld.shrinkSites_eq_oldNbhd`: `X^{∼-6} = W_{n-1}^{∼4}` (the proof of
  `lem:box-tests`), a small and old component not wrapping around the torus
  (`IsSmallOld.inShortBox`, our reading of `def:treated-components`(i));
  `IsSmallOld.disjoint_shrinkSites_Ω`: `X^{∼-6}` misses `Ω_n`.
* `Label.IsSmallOld.disjoint_cubeSupport_treatedBox`: the plaquette test of a cube of `𝗌_n` with
  its centre in `Ω_n` does not read the field on `Λ_X`.
* `Label.IsSmallOld.treatedBox_subset_shrunkRegion`: `Λ_X ⊂ 𝒵^{∼-2}`.
* `Label.densityTestRegion_subset_densityTestRegion_rLabel`: the region of the test function
  `χ_n(Ω_n)` of a label lies in that of the new label.
* `HistoryTests.regionTest_ne_zero_of_inner_subset`: the test function of fewer cubes, at a field
  which agrees with another on the sets `□^{∼4}` of these cubes, does not vanish where the first
  does not.
* `Label.IsSmallOld.disjoint_cubeSupport_treatedBox_of_notMem`,
  `Label.IsSmallOld.disjoint_cubeSupport_treatedBox_of_mem`,
  `Label.IsSmallOld.disjoint_cubeSupport_treatedBox_of_mem_sdiff`: neither does the test of a cube
  whose centre lies outside `W_{n-1}^{∼1}`, or in a second component, or in a component outside
  its `W_{n-1}^{∼4}`; `Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox(_of_mem_sdiff)`:
  the same for all the boxes of an operation, and `Label.RChoice.eqOnBondsIn_cubeSupport`: the
  fields before and after the operation agree where these tests read them.
* `Label.IsSmallOld.oldNbhd_subset_shrinkSites_of_add_eq`: `W_{n-1}^{∼k} ⊂ X^{∼-l}` for every
  component and `k + l = 10`; `Label.IsSmallOld.oldNbhd_subset_shrinkSites`: the case `k = 4`.
* `Label.IsSmallOld.inter_enlargeIter_Ω_subset`: `X ∩ Ω_n^{∼4} ⊂ X \ W_{n-1}^{∼4}`.
* The regions of the last step in `X` (the proof of `lem:box-tests`):
  `Label.mem_oldNbhd_iff`: a site lies in `W_j^{∼k}` exactly when its cube of `𝗋_{j+1}` lies in
  the enlargement of `W_j`;
  `Label.IsSmallOld.mem_oldCubes_of_near`: near `X`, the cubes of `𝗋_n` which meet `Z_{n-1}` are
  those of `W_{n-1}` (by the freeness (v));
  `Label.IsSmallOld.cubeOf_notMem_enlargeIter_meet_largeCubes`: `D₁ ∩ X ⊂ X \ W_{n-1}^{∼4}`;
  `Label.IsSmallOld.exists_near_sites_subset_inter_Ω`: a cube of `𝗋_n` of `X \ W_{n-1}^{∼4}` is
  within `4` of a cube of `X ∩ Ω_n`.
* `Label.inner_densityTestRegion_rLabel_subset` (`lem:box-tests`): a cube of the new test function
  is a cube of the old one, a cube of a treated component outside `W_{n-1}^{∼4}`, or a cube of
  `X^{∼-6}` for a component of the first class.
* `HistoryTests.prod_regionTest_le_of_forall`: a test function is at least the product of test
  functions which carry each of its factors; `HistoryTests.regionTest_ne_zero_of_forall`: so it
  does not vanish if each of its factors is one of a test function which does not vanish.
* `HistoryTests.labelTest_rLabel_ne_zero` (`lem:box-tests`): the new test function does not vanish
  where the old one, the tests of the cubes outside `W_{n-1}^{∼4}` and those of `X^{∼-6}` for the
  components of the first class do not.
* `HistoryTests.labelTest_ne_zero_of_rLabel` (the consequence of `lem:box-tests` used for
  `def:density`(iv)): where the test function
  `χ_n(Ω'_n)` of the new label does not vanish at a field `V_n`, the test function `χ_n(Ω_n)` of
  the old label does not vanish at every field which agrees with `V_n` off the bonds with an end in
  the boxes.

## Implementation notes

* **Short components.**  `X^{∼-6} = W_{n-1}^{∼4}` needs `X` not to wrap around the torus, which
  the Core's proof uses without saying so: a component which wraps around the torus in a
  direction is the whole circle there, and so is `X^{∼-6}`, which can then meet `Ω_n` (when
  `W_{n-1}^{∼8}` does not wrap).  The Core's convention lets a cube larger than the torus wrap
  around it (the remark before `thm:walks`); we read the cube of side `100 M R_n a_n` of
  `def:treated-components`(i) as one which does not wrap, and `Label.IsSmallOld` records it
  (`IsSmallOld.inShortBox`).  On a torus shorter than `100 M R_n a_n` this excludes components
  which the literal (i) admits (ledger #481, tentative).
* `Label.mem_oldNbhd_iff` belongs in `Core/SmallOldComponents.lean`, next to
  `Label.oldNbhd_of_lt`; it is kept here because that file has many dependents.

## References

* Core, `lem:box-tests` and its proof, `lem:reduced-regions`(i), (ii), `def:treated-components`,
  the new label after `lem:r-integrals`, `def:history`(iii)(b), `def:density`.
-/

@[expose] public section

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

/-- **`X^{∼-l} = W_{n-1}^{∼k}` for `k + l = 10`**, the operation `∼` being that of `𝗋_n`, for a
small and old component, which does not wrap around the torus (`IsSmallOld.inShortBox`, our reading
of `def:treated-components`(i)): `X = W_{n-1}^{∼10}` (`unionSites_eq_oldNbhd`) and `W_{n-1}` is a
box of cubes of `𝗋_n` (`isBox_oldNbhd`), so removing `l` layers from `W_{n-1}^{∼10}` leaves
`W_{n-1}^{∼k}` (`Cubes.IsBox.shrink_enlargeIter_add`). -/
theorem shrinkSites_eq_oldNbhd_of_add_eq {k l : ℕ} (hkl : k + l = 10) :
    (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) l = ℓ.oldNbhd X (n - 1) k := by
  have h := hX.oldOrder_lt
  have hS := hX.inShortBox
  have hbox := hX.isBox_oldNbhd (j := n - 1) (by omega) (by omega) 0
  rw [hX.unionSites_eq_oldNbhd] at hS ⊢
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hS hbox ⊢
  rw [oldNbhd_of_lt (Nat.lt_succ_self m)] at hS hbox ⊢
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), CubeGrid.shrinkSites, inner_unionSites]
  have hO : IsBox (ℓ.oldCubes X (Nat.lt_succ_self m)) := by
    simpa using isBox_of_isBox_unionSites hbox
  rw [← hkl] at hS ⊢
  rw [hO.shrink_enlargeIter_add k l (inShortBox_of_inShortBox_unionSites hS)]

/-- **`X^{∼-6} = W_{n-1}^{∼4}`** (Core, the proof of `lem:box-tests`), the operation `∼` being that
of `𝗋_n` (`shrinkSites_eq_oldNbhd_of_add_eq`). -/
theorem shrinkSites_eq_oldNbhd :
    (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6 = ℓ.oldNbhd X (n - 1) 4 :=
  hX.shrinkSites_eq_oldNbhd_of_add_eq (by norm_num)

/-- **`X^{∼-6}` misses `Ω_n`** (Core, `lem:box-tests`: the cubes of `𝗌_n` in `Ω_n` are not those
of `X^{∼-6}`), for a small and old component:
`X^{∼-6} = W_{n-1}^{∼4} ⊂ W_{n-1}^{∼8} = X \ Ω_n`. -/
theorem disjoint_shrinkSites_Ω :
    Disjoint ((C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6) (ℓ.Ω n) := by
  rw [hX.shrinkSites_eq_oldNbhd]
  exact hX.disjoint_oldNbhd_Ω (by norm_num)

/-- **`W_{n-1}^{∼k} ⊂ X` for `k ≤ 10`** (`eq:old-component` at `j = n - 1`). -/
theorem oldNbhd_pred_subset_unionSites {k : ℕ} (hk : k ≤ 10) :
    ℓ.oldNbhd X (n - 1) k ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  hX.unionSites_eq_oldNbhd ▸ oldNbhd_mono hk

/-- **The plaquette test of a cube of `𝗌_n` with its centre outside `W_{n-1}^{∼1}` does not read
the field on the box** (Core, the proof of `lem:box-tests`: "a factor of a cube `□` outside
`W_{n-1}^{∼4}` reads `V_n` on the neighbourhood `□^{∼4}` …, which does not meet the box
`Λ_X ⊂ W_{n-1}`"): the set `□^{∼4}` lies in the cubes of `𝗋_n` touching the cube of the centre of
`□` (`CubeSystem.disjoint_cubeSupport_unionSites`), which is not in `W_{n-1}`; so `□^{∼4}` misses
`W_{n-1} ⊃ Λ_X`. -/
theorem disjoint_cubeSupport_treatedBox_of_notMem {c : (C.s n ℓ.ord_le).Idx}
    (hc : (C.s n ℓ.ord_le).centre c ∉ ℓ.oldNbhd X (n - 1) 1) :
    Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) := by
  have h := hX.oldOrder_lt
  refine Disjoint.mono_right hX.treatedBox_subset_oldNbhd ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), enlargeIter_zero]
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), enlargeIter_one] at hc
  exact CubeSystem.disjoint_cubeSupport_unionSites le_rfl ℓ.ord_le c
    (fun hcZ ↦ hc (mem_unionSites.2 hcZ)) (by have := C.three_le_L; nlinarith)

/-- **The plaquette test of a cube of `𝗌_n` with its centre in `Ω_n` does not read the field on the
box** (Core, the proof of `lem:box-tests`): the centre is not in `W_{n-1}^{∼1} ⊂ X \ Ω_n`
(`disjoint_cubeSupport_treatedBox_of_notMem`). -/
theorem disjoint_cubeSupport_treatedBox {c : (C.s n ℓ.ord_le).Idx}
    (hc : (C.s n ℓ.ord_le).centre c ∈ ℓ.Ω n) :
    Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) :=
  hX.disjoint_cubeSupport_treatedBox_of_notMem fun h ↦
    disjoint_left.1 (hX.disjoint_oldNbhd_Ω (k := 1) (by norm_num)) h hc

/-- **The plaquette test of a cube of `𝗌_n` with its centre in a second small and old component `Y`
does not read the field on the box of `X`**: the centre is not in `W_{n-1}^{∼1} ⊂ X`, which misses
`Y`. -/
theorem disjoint_cubeSupport_treatedBox_of_mem {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ℓ.IsSmallOld P Y) (hXY : X ≠ Y) {c : (C.s n ℓ.ord_le).Idx}
    (hc : (C.s n ℓ.ord_le).centre c ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) :=
  hX.disjoint_cubeSupport_treatedBox_of_notMem fun h ↦ disjoint_left.1
    (Cubes.disjoint_of_mem_touchComponents hX.mem_largeComponents hY.mem_largeComponents hXY)
    (mem_unionSites.1 (hX.oldNbhd_pred_subset_unionSites (by norm_num) h)) (mem_unionSites.1 hc)

/-- **The plaquette test of a cube of `𝗌_n` with its centre in a small and old component `Y`
outside `W'_{n-1}^{∼4}` does not read the field on the box of `X`** (Core, the proof of
`lem:box-tests`: the cubes of `X \ W_{n-1}^{∼4}` carry factors which "the operation does not
change"), whether `Y = X` (`disjoint_cubeSupport_treatedBox_of_notMem`) or not
(`disjoint_cubeSupport_treatedBox_of_mem`). -/
theorem disjoint_cubeSupport_treatedBox_of_mem_sdiff {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ℓ.IsSmallOld P Y) {c : (C.s n ℓ.ord_le).Idx}
    (hc : (C.s n ℓ.ord_le).centre c ∈ (C.pi n ℓ.ord_le).unionSites Y \ ℓ.oldNbhd Y (n - 1) 4) :
    Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) := by
  obtain ⟨hcY, hcW⟩ := mem_sdiff.1 hc
  rcases eq_or_ne X Y with rfl | hXY
  · exact hX.disjoint_cubeSupport_treatedBox_of_notMem fun h ↦ hcW (oldNbhd_mono (by norm_num) h)
  · exact hX.disjoint_cubeSupport_treatedBox_of_mem hY hXY hcY

/-- **`W_{n-1}^{∼k}` is a union of cubes of `𝗌_n`**: it is one of cubes of `𝗋_n`
(`isUnion_oldNbhd`), which are unions of cubes of `𝗌_n`. -/
theorem isUnion_s_oldNbhd (k : ℕ) : (C.s n ℓ.ord_le).IsUnion (ℓ.oldNbhd X (n - 1) k) := by
  have h := hX.oldOrder_lt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact (isUnion_oldNbhd (Nat.lt_succ_self m) k).of_dvd (C.s_side_dvd_r _)

/-- **A small and old component is a union of cubes of `𝗌_n`** (`isUnion_r`). -/
theorem isUnion_s : (C.s n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X) :=
  hX.isUnion_r.of_dvd (C.s_side_dvd_r _)

/-- **`W_{n-1}^{∼k} ⊂ X^{∼-l}` for `k + l = 10`**, the operations `∼` being those of `𝗋_n`:
`X = W_{n-1}^{∼10}` (`unionSites_eq_oldNbhd`), and removing `l` layers from the enlargement of
`W_{n-1}^{∼k}` by `l` layers leaves at least `W_{n-1}^{∼k}` (`Cubes.subset_shrink_enlargeIter`). -/
theorem oldNbhd_subset_shrinkSites_of_add_eq {k l : ℕ} (hkl : k + l = 10) :
    ℓ.oldNbhd X (n - 1) k ⊆ (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) l := by
  have h := hX.oldOrder_lt
  rw [hX.unionSites_eq_oldNbhd]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [oldNbhd_of_lt (Nat.lt_succ_self m), oldNbhd_of_lt (Nat.lt_succ_self m),
    CubeGrid.shrinkSites, inner_unionSites, ← hkl, ← enlargeIter_enlargeIter k l]
  exact unionSites_mono (subset_shrink_enlargeIter l _)

/-- **`W_{n-1}^{∼4} ⊂ X^{∼-6}`** (Core, the proof of `lem:box-tests`), the operations `∼` being
those of `𝗋_n` (`oldNbhd_subset_shrinkSites_of_add_eq`).  Equality is `shrinkSites_eq_oldNbhd`; the
inclusion needs no short box. -/
theorem oldNbhd_subset_shrinkSites :
    ℓ.oldNbhd X (n - 1) 4 ⊆ (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6 :=
  hX.oldNbhd_subset_shrinkSites_of_add_eq (by norm_num)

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

/-! ### The regions of the last step in a small and old component -/

/-- **A site lies in `W_j^{∼k}` exactly when its cube of `𝗋_{j+1}` lies in the enlargement of `W_j`
by `k` layers**, for `j < n`. -/
theorem mem_oldNbhd_iff {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {j k : ℕ} (hj : j < n) {x : Site C.size} :
    x ∈ ℓ.oldNbhd X j k ↔
      (C.r (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x ∈ enlargeIter k (ℓ.oldCubes X hj) := by
  rw [oldNbhd_of_lt hj, mem_unionSites]

/-! The statements of this section are about a label of an order `m + 1`, which is no loss of
generality: a small and old component has an old order below the order of the label
(`IsSmallOld.oldOrder_lt`), so the order is positive, and writing it `m + 1` spares the
subtractions `n - 1`. -/

namespace IsSmallOld

variable {C : CubeSystem} {m : ℕ} {ℓ : Label C (m + 1)} {P : OperationParams}
  {X : Finset (C.pi (m + 1) ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- **Near `X`, the cubes of `𝗋_n` which meet `Z_{n-1}` meet `Z_{n-1} ∩ X`**: a cube `q` of `𝗋_n`
which meets `Z_{n-1}`, within `2c + 2` of a cube of `𝗋_n` of `X` (`c` the width), meets `Z_{n-1}`
in `X`, i.e. it is a cube of `W_{n-1}`.  A cube of `π_{n-1}` in `Z_{n-1} ⊂ Z_n` lies in a component
of `Z_n`; were it another component `X'`, `q` would be a cube of `X'^∼` within `2c + 2` of `X`,
which the freeness `def:treated-components`(v) excludes. -/
theorem mem_oldCubes_of_near {p q : (C.r (m + 1) ℓ.ord_le).Idx}
    (hp : p ∈ cover (C.pi (m + 1) ℓ.ord_le) (C.r (m + 1) ℓ.ord_le) X)
    (hq : q ∈ meet (C.pi m ((Nat.le_succ m).trans ℓ.ord_le)) (C.r (m + 1) ℓ.ord_le)
      (ℓ.largeCubes m ((Nat.le_succ m).trans ℓ.ord_le)))
    {k : ℕ} (hk : k ≤ 2 * P.width + 2) (hpq : Near k p q) :
    q ∈ ℓ.oldCubes X (Nat.lt_succ_self m) := by
  have hm : m ≤ C.k := (Nat.le_succ m).trans ℓ.ord_le
  have hππ := C.pi_side_dvd_pi_of_le (Nat.le_succ m) ℓ.ord_le
  have hπr := C.pi_side_dvd_r ℓ.ord_le
  obtain ⟨d', rfl, d, hd, hdd'⟩ := mem_meet.1 hq
  -- the cube of `π_n` of `d` is a cube of `Z_n`, hence of a component of `Z_n`
  set D := parent (C.pi m hm) (C.pi (m + 1) ℓ.ord_le) d with hD
  suffices hDX : D ∈ X from mem_meet.2 ⟨d', rfl, d, mem_inter.2 ⟨hd, mem_refine.2 hDX⟩, hdd'⟩
  have hcd : (C.pi m hm).centre d ∈ ℓ.Z (m + 1) :=
    ℓ.Z_mono (Nat.le_succ m) (ℓ.mem_largeCubes.1 hd (mem_sites.2 (cubeOf_centre _)))
  have hDZ : D ∈ ℓ.largeCubes (m + 1) ℓ.ord_le := by
    rw [hD, ← cubeOf_centre_eq_parent hππ]
    exact ℓ.mem_largeCubes.2 ((ℓ.isUnion_Λ (m + 1) le_rfl).compl _ hcd)
  rw [← biUnion_touchComponents (ℓ.largeCubes (m + 1) ℓ.ord_le), mem_biUnion] at hDZ
  obtain ⟨X', hX', hDX'⟩ := hDZ
  by_contra hDX
  have hne : X' ≠ X := by rintro rfl; exact hDX hDX'
  -- `q` touches the cube of `𝗋_n` of `D`, a cube of the cover of `X'`
  have hR : parent (C.pi m hm) (C.r (m + 1) ℓ.ord_le) d ∈
      cover (C.pi (m + 1) ℓ.ord_le) (C.r (m + 1) ℓ.ord_le) X' := by
    refine mem_cover.2 ⟨D, hDX', ?_⟩
    rw [hD, ← cubeOf_centre_eq_parent hππ, parent_cubeOf hπr,
      cubeOf_centre_eq_parent (C.pi_side_dvd_r_succ ℓ.ord_le)]
  have hqR := Touch.parent (C.pi_side_dvd_r_succ ℓ.ord_le) hdd'
  exact disjoint_left.1 (hX.free X' hX' hne) (mem_enlargeIter.2 ⟨p, hp, hpq.mono hk⟩)
    (mem_enlargeIter.2 ⟨_, hR, hqR.mono (by have := P.three_le_width; omega)⟩)

/-- **`D₁ ∩ X ⊂ X \ W_{n-1}^{∼4}`, cube by cube** (Core, the proof of `lem:box-tests`: "`D₁ ∩ X =
X \ W_{n-1}^{∼4}`"): the cube of `𝗋_n` of a site of `X \ W_{n-1}^{∼4}` is not within `4` of a cube
of `𝗋_n` which meets `Z_{n-1}` (`mem_oldCubes_of_near`). -/
theorem cubeOf_notMem_enlargeIter_meet_largeCubes {x : Site C.size}
    (hx : x ∈ (C.pi (m + 1) ℓ.ord_le).unionSites X \ ℓ.oldNbhd X m 4) :
    (C.r (m + 1) ℓ.ord_le).cubeOf x ∉ enlargeIter 4 (meet (C.pi m ((Nat.le_succ m).trans ℓ.ord_le))
      (C.r (m + 1) ℓ.ord_le) (ℓ.largeCubes m ((Nat.le_succ m).trans ℓ.ord_le))) := by
  obtain ⟨hxX, hxW⟩ := mem_sdiff.1 hx
  intro h
  obtain ⟨q, hq, hqx⟩ := mem_enlargeIter.1 h
  have := hX.mem_oldCubes_of_near (cubeOf_mem_cover (C.pi_side_dvd_r ℓ.ord_le) hxX) hq
    (by have := P.three_le_width; omega) hqx.symm
  exact hxW ((mem_oldNbhd_iff (Nat.lt_succ_self m)).2 (mem_enlargeIter.2 ⟨q, this, hqx⟩))

/-- **A cube of `𝗋_n` of `X \ W_{n-1}^{∼4}` is within `4` of a cube of `𝗋_n` in `X ∩ Ω_n`**
(Core, the proof of `lem:box-tests`): `X = W_{n-1}^{∼10}` and `X \ Ω_n = W_{n-1}^{∼8}`
(`eq:old-component`), `W_{n-1}` is a box which, enlarged by ten layers, does not wrap around the
torus (`IsSmallOld.inShortBox`), and a cube of `W_{n-1}^{∼10}` outside `W_{n-1}^{∼4}` is within
`4` of a cube of `W_{n-1}^{∼10}` outside `W_{n-1}^{∼8}`
(`Cubes.IsBox.exists_near_mem_enlargeIter_notMem`; our reading of `def:treated-components`(i),
ledger #481, tentative).  So a test which fails at that cube puts a
cube of `X ∩ Ω_n` outside `Ω_n`: "`X \ Ω_n = W_{n-1}^{∼8}` is the case exactly when no cube of `𝖯`
or `𝖰` contributes in `X`". -/
theorem exists_near_sites_subset_inter_Ω {x : Site C.size}
    (hx : x ∈ (C.pi (m + 1) ℓ.ord_le).unionSites X \ ℓ.oldNbhd X m 4) :
    ∃ q, Near 4 ((C.r (m + 1) ℓ.ord_le).cubeOf x) q ∧
      (C.r (m + 1) ℓ.ord_le).sites q ⊆ (C.pi (m + 1) ℓ.ord_le).unionSites X ∩ ℓ.Ω (m + 1) := by
  have hS := hX.inShortBox
  have hbox := hX.isBox_oldNbhd (j := m) (Nat.lt_succ_iff.1 hX.oldOrder_lt) (Nat.lt_succ_self m) 0
  have hΩ := hX.unionSites_sdiff_Ω_eq_oldNbhd
  have hXW := hX.unionSites_eq_oldNbhd
  simp only [Nat.add_sub_cancel] at hΩ hXW
  rw [hXW] at hS hx hΩ ⊢
  simp only [oldNbhd_of_lt (Nat.lt_succ_self m)] at hS hbox hx hΩ ⊢
  have hO : IsBox (ℓ.oldCubes X (Nat.lt_succ_self m)) := by
    simpa using isBox_of_isBox_unionSites hbox
  obtain ⟨hx10, hx4⟩ := mem_sdiff.1 hx
  obtain ⟨q, hq10, hq8, hxq⟩ := hO.exists_near_mem_enlargeIter_notMem (s := 4) (d := 4) (t := 10)
    (by norm_num) (inShortBox_of_inShortBox_unionSites hS) (mem_unionSites.1 hx10)
    fun h ↦ hx4 (mem_unionSites.2 h)
  refine ⟨q, hxq, fun y hy ↦ ?_⟩
  have hyq := mem_sites.1 hy
  have hy10 : y ∈ (C.r (m + 1) ℓ.ord_le).unionSites
      (enlargeIter 10 (ℓ.oldCubes X (Nat.lt_succ_self m))) := mem_unionSites.2 (hyq ▸ hq10)
  refine mem_inter.2 ⟨hy10, by_contra fun hyΩ ↦ hq8 ?_⟩
  rw [← hyq, ← mem_unionSites, ← hΩ]
  exact mem_sdiff.2 ⟨hy10, hyΩ⟩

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

/-- **`X ∩ Ω_n^{∼4}` misses `W_{n-1}^{∼4}`** (Core, `eq:old-component`): `X \ Ω_n = W_{n-1}^{∼8}`,
so no cube of `𝗋_n` within four layers of `W_{n-1}^{∼4}` lies in `Ω_n`. -/
theorem IsSmallOld.inter_enlargeIter_Ω_subset {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) :
    (C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
      (enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n))) ⊆
        (C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4 := by
  have h := hX.oldOrder_lt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine fun x hx ↦ mem_sdiff.2 ⟨(mem_inter.1 hx).1, fun hxW ↦ ?_⟩
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (mem_unionSites.1 (mem_inter.1 hx).2)
  obtain ⟨d, hd, hdx⟩ := mem_enlargeIter.1 ((mem_oldNbhd_iff (Nat.lt_succ_self m)).1 hxW)
  have hcW : (C.r (m + 1) ℓ.ord_le).centre c ∈ ℓ.oldNbhd X (m + 1 - 1) 8 := by
    refine (mem_oldNbhd_iff (Nat.lt_succ_self m)).2 (mem_enlargeIter.2 ⟨d, hd, ?_⟩)
    rw [cubeOf_centre]
    exact hdx.trans hcx.symm
  exact disjoint_left.1 (hX.disjoint_oldNbhd_Ω le_rfl) hcW (mem_inner.1 hc (centre_mem_sites c))

namespace RChoice.TreatsSmallOld

variable (hρ : ρ.TreatsSmallOld P)
include hρ

/-- **The plaquette test of a cube of the test function `χ_n(Ω_n)` reads no field on the boxes**
(Core, `lem:box-tests`: "the fields which these factors read are not changed by the operation"),
for a choice which treats small and old components (`IsSmallOld.disjoint_cubeSupport_treatedBox`).
-/
theorem disjoint_cubeSupport_treatedBox {c : (C.s n ℓ.ord_le).Idx}
    (hc : c ∈ (C.s n ℓ.ord_le).inner ℓ.densityTestRegion) :
    ∀ X ∈ ρ.treated, Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) := fun X hX ↦
  (hρ X hX).disjoint_cubeSupport_treatedBox
    (ℓ.densityTestRegion_subset_Ω (mem_inner.1 hc (centre_mem_sites c)))

/-- **The plaquette test of a cube of `𝗌_n` in `Y \ W'_{n-1}^{∼4}`, for a small and old component
`Y`, reads no field on the boxes** (Core, the proof of `lem:box-tests`), for a choice which treats
small and old components (`IsSmallOld.disjoint_cubeSupport_treatedBox_of_mem_sdiff`). -/
theorem disjoint_cubeSupport_treatedBox_of_mem_sdiff {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : ℓ.IsSmallOld P Y) {c : (C.s n ℓ.ord_le).Idx}
    (hc : c ∈ (C.s n ℓ.ord_le).inner
      ((C.pi n ℓ.ord_le).unionSites Y \ ℓ.oldNbhd Y (n - 1) 4)) :
    ∀ X ∈ ρ.treated, Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X) := fun X hX ↦
  (hρ X hX).disjoint_cubeSupport_treatedBox_of_mem_sdiff hY (mem_inner.1 hc (centre_mem_sites c))

end RChoice.TreatsSmallOld

/-- **The region of the test function of a label lies in that of the new label** (Core,
`lem:box-tests`: the factors of `χ_n(Ω_n)` are factors of the new test function), for a choice
which treats small and old components.
The new region is `Ω_n ∪ 𝒵` without the sets `Y^{∼-6}` of the relic regions of the new label: those
of the old label which it keeps, and those of the components of the second class, which miss `Ω_n`
(`IsSmallOld.disjoint_shrinkSites_Ω`). -/
theorem densityTestRegion_subset_densityTestRegion_rLabel (hρ : ρ.TreatsSmallOld P)
    (hLR : 27 < C.L * C.R n) :
    ℓ.densityTestRegion ⊆ (ℓ.rLabel ρ hLR).densityTestRegion := by
  intro x hx
  obtain ⟨hΩ, hrel⟩ := mem_densityTestRegion.1 hx
  refine mem_densityTestRegion.2 ⟨ℓ.Ω_subset_rLabel_Ω ρ hLR n hΩ, fun r hr hxr ↦ ?_⟩
  obtain ⟨hr, hrn⟩ := mem_relicsAt.1 hr
  rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨Y, hY, rfl⟩ | ⟨hr', -⟩
  · exact disjoint_left.1 (hρ Y (mem_sdiff.1 hY).1).disjoint_shrinkSites_Ω hxr hΩ
  · exact hrel r (mem_relicsAt.2 ⟨hr', hrn⟩) hxr

/-- **The cubes of the test function of the new label** (Core, `lem:box-tests`: "the product of
these factors with `χ_n(X^{∼-6})` is the product over all the cubes of `𝗌_n` in `X`, which is the
part in `X` of the test function `χ_n(Ω_n)` of the new label when `X` is of the first class; when it
is of the second class, this part consists of these factors alone"), for a choice which treats
small and old components: a cube of `𝗌_n` of the region of the new test function is

* a cube of the region of the old test function, if its centre lies in no treated component;
* a cube of a treated component `X` outside `W_{n-1}^{∼4}`, the cubes of `lem:box-tests`;
* or a cube of `X^{∼-6}` for a component `X` of the first class, whose test the part of `𝐑_X`
  carries (`Label.rComponentTerm`).

The components and `W_{n-1}^{∼4}` are unions of cubes of `𝗌_n` (`IsSmallOld.isUnion_s`,
`IsSmallOld.isUnion_s_oldNbhd`).  A cube in `W_{n-1}^{∼4} ⊂ X^{∼-6}`
(`IsSmallOld.oldNbhd_subset_shrinkSites`) of a component of the second class lies in the set
`X^{∼-6}` of the new relic region `(X, n)`, which the new test function omits.  A cube outside the
treated components lies in `Ω_n`, and in none of the sets `Y^{∼-6}` of the old relic regions: those
which the new label keeps are omitted by the new test function, and the others lie in `𝒵`.  No
component need lie in a short box. -/
theorem inner_densityTestRegion_rLabel_subset (hρ : ρ.TreatsSmallOld P)
    (hLR : 27 < C.L * C.R n) :
    (C.s n ℓ.ord_le).inner (ℓ.rLabel ρ hLR).densityTestRegion ⊆
      ((C.s n ℓ.ord_le).inner ℓ.densityTestRegion ∪
        ρ.treated.biUnion fun X ↦ (C.s n ℓ.ord_le).inner
          ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4)) ∪
        ρ.first.biUnion fun X ↦ (C.s n ℓ.ord_le).inner
          ((C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6) := by
  intro c hc
  have hcs := mem_inner.1 hc
  have hcen := centre_mem_sites c
  -- a site of the cube in a union `A` of cubes of `𝗌_n` puts the whole cube in `A`
  have hsub {A : Finset (Site C.size)} (hA : (C.s n ℓ.ord_le).IsUnion A) {x : Site C.size}
      (hx : x ∈ (C.s n ℓ.ord_le).sites c) (hxA : x ∈ A) : (C.s n ℓ.ord_le).sites c ⊆ A := by
    have := hA x hxA
    rwa [mem_sites.1 hx] at this
  have hrel (r) (hr : r ∈ (ℓ.rLabel ρ hLR).relicsAt n) {x : Site C.size}
      (hx : x ∈ (C.s n ℓ.ord_le).sites c) : x ∉ (C.r n ℓ.ord_le).shrinkSites r.2 6 :=
    (mem_densityTestRegion.1 (hcs hx)).2 r hr
  by_cases hZ : ∃ X ∈ ρ.treated, (C.s n ℓ.ord_le).centre c ∈ (C.pi n ℓ.ord_le).unionSites X
  · obtain ⟨X, hX, hcX⟩ := hZ
    have hXs := hsub (hρ X hX).isUnion_s hcen hcX
    by_cases hcW : (C.s n ℓ.ord_le).centre c ∈ ℓ.oldNbhd X (n - 1) 4
    · have hcore := (hsub ((hρ X hX).isUnion_s_oldNbhd 4) hcen hcW).trans
        (hρ X hX).oldNbhd_subset_shrinkSites
      by_cases hX₁ : X ∈ ρ.first
      · exact mem_union_right _ (mem_biUnion.2 ⟨X, hX₁, mem_inner.2 hcore⟩)
      · refine absurd (hcore hcen) (hrel _ (mem_relicsAt.2 ⟨(mem_rLabel_relics ρ hLR).2
          (Or.inl ⟨X, mem_sdiff.2 ⟨hX, hX₁⟩, rfl⟩), rfl⟩) hcen)
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨X, hX, mem_inner.2 fun x hx ↦
        mem_sdiff.2 ⟨hXs hx, fun hxW ↦ hcW ?_⟩⟩))
      exact hsub ((hρ X hX).isUnion_s_oldNbhd 4) hx hxW hcen
  · simp only [not_exists, not_and] at hZ
    -- the cube misses `𝒵`
    have hcZ {x : Site C.size} (hx : x ∈ (C.s n ℓ.ord_le).sites c) : x ∉ ρ.region := fun hxZ ↦ by
      obtain ⟨X, hX, hxX⟩ := ρ.mem_region.1 hxZ
      exact hZ X hX (hsub (hρ X hX).isUnion_s hx hxX hcen)
    refine mem_union_left _ (mem_union_left _ (mem_inner.2 fun x hx ↦ ?_))
    obtain ⟨hΩ, -⟩ := mem_densityTestRegion.1 (hcs hx)
    rw [rLabel_Ω_of_le ρ hLR le_rfl] at hΩ
    refine mem_densityTestRegion.2 ⟨(mem_union.1 hΩ).resolve_right (hcZ hx), fun r hr hxr ↦ ?_⟩
    obtain ⟨hr, hrn⟩ := mem_relicsAt.1 hr
    by_cases hrZ : r.2 ⊆ ρ.region
    · exact hcZ hx (hrZ ((C.r n ℓ.ord_le).shrinkSites_subset _ _ hxr))
    · exact hrel r (mem_relicsAt.2 ⟨(mem_rLabel_relics ρ hLR).2 (Or.inr ⟨hr, hrZ⟩), hrn⟩) hx hxr

namespace RChoice

/-- **Fields which agree off the bonds with an end in the boxes agree on the set `□^{∼4}` of a cube
of `𝗌_n` which misses the boxes**, the set which the plaquette test of the cube reads. -/
theorem eqOnBondsIn_cubeSupport {G : GaugeGroup N} {V V' : GField G (C.cellNum n)}
    (hVV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V b.1 b.2 = V' b.1 b.2) {c : (C.s n ℓ.ord_le).Idx}
    (hc : ∀ X ∈ ρ.treated, Disjoint (cubeSupport C n ℓ.ord_le c 4) (ℓ.treatedBox P X)) :
    EqOnBondsIn (n := C.cellNum n) ((C.cells n ℓ.ord_le).pointsIn (cubeSupport C n ℓ.ord_le c 4))
      V V' :=
  Scales.eqOnBondsIn_pointsIn_of_disjoint ((disjoint_biUnion_right _ _ _).2 hc) hVV'

end RChoice

end Label

namespace HistoryTests

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] (H : HistoryTests C G)

/-- **A test function is at least the product of test functions which carry each of its factors**
(Core, `def:soft-test`, `lem:box-tests`): if every cube `□` of `𝗌_j` in `X` is a cube of one of the
sets `X'_i`, `i ∈ s`, at whose field `V'_i` the field `V` agrees on `□^{∼4}`, then
`∏_{i ∈ s} χ_j(X'_i)(V'_i) ≤ χ_j(X)(V)`.  Each factor `χ̄(f_□ / ε_j)` of `χ_j(X)(V)` is a factor of
the test function chosen for `□`, `χ̄(f_□ / ε_j)` reading the field on `□^{∼4}` only
(`CubeTestParams.test_congr`), and the other factors lie in `[0, 1]`. -/
theorem prod_regionTest_le_of_forall {j : ℕ} {hj : j ≤ C.k} {X : Finset (Site C.size)}
    {V : GField G (C.cellNum j)} {ι : Type*} {s : Finset ι} {X' : ι → Finset (Site C.size)}
    {V' : ι → GField G (C.cellNum j)}
    (h : ∀ c ∈ (C.s j hj).inner X, ∃ i ∈ s, c ∈ (C.s j hj).inner (X' i) ∧
      EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) (V' i) V) :
    ∏ i ∈ s, H.regionTest j hj (X' i) (V' i) ≤ H.regionTest j hj X V := by
  by_cases hj0 : j = 0
  · simp [regionTest, hj0]
  classical
  rcases ((C.s j hj).inner X).eq_empty_or_nonempty with hX | ⟨c₀, hc₀⟩
  · rw [regionTest_of_ne_zero _ hj0, CubeTestParams.testProduct_eq_softProduct, softProduct, hX,
      prod_empty]
    exact prod_le_one₀ (fun _ _ ↦ (H.regionTest_mem_Icc ..).1) fun _ _ ↦ (H.regionTest_mem_Icc ..).2
  have : Nonempty ι := ⟨(h c₀ hc₀).choose⟩
  choose! f hfs hfX hfV using h
  simp only [regionTest_of_ne_zero _ hj0, CubeTestParams.testProduct_eq_softProduct, softProduct]
  rw [← prod_fiberwise_of_maps_to hfs]
  refine prod_le_prod₀ (fun i _ ↦ prod_nonneg fun _ _ ↦ softChi_nonneg _ _) fun i _ ↦ ?_
  calc _ ≤ ∏ c ∈ (C.s j hj).inner X with f c = i,
        softChi H.κs (H.cubeTest.test j hj c (V' i) / H.ε j) :=
        prod_le_prod_of_subset_of_le_one₀
          (fun c hc ↦ (mem_filter.1 hc).2 ▸ hfX c (mem_filter.1 hc).1)
          (fun _ _ ↦ softChi_nonneg _ _) fun _ _ _ ↦ softChi_le_one _ _
    _ = _ := prod_congr rfl fun c hc ↦ by
        obtain ⟨hcX, rfl⟩ := mem_filter.1 hc
        rw [H.cubeTest.test_congr (hfV c hcX)]

/-- **A test function does not vanish if each of its factors is a factor of a test function which
does not vanish**, at a field which agrees with the other on the set `□^{∼4}` of the cube (Core,
`def:soft-test`, `lem:box-tests`): for every cube `□` of `𝗌_j` in `X` there are a set `X'` with
`□` among its cubes and a field `V'` which agrees with `V` on `□^{∼4}` at which `χ_j(X')` does not
vanish (`prod_regionTest_le_of_forall`, with one test function for each cube). -/
theorem regionTest_ne_zero_of_forall {j : ℕ} {hj : j ≤ C.k} {X : Finset (Site C.size)}
    {V : GField G (C.cellNum j)}
    (h : ∀ c ∈ (C.s j hj).inner X, ∃ (X' : Finset (Site C.size)) (V' : GField G (C.cellNum j)),
      c ∈ (C.s j hj).inner X' ∧
        EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V' V ∧
        H.regionTest j hj X' V' ≠ 0) :
    H.regionTest j hj X V ≠ 0 := by
  choose! X' V' hX' hV' hne using h
  refine ((prod_pos fun c hc ↦ (H.regionTest_mem_Icc ..).1.lt_of_ne (hne c hc).symm).trans_le
    (H.prod_regionTest_le_of_forall (s := (C.s j hj).inner X) (X' := X') (V' := V')
      fun c hc ↦ ⟨c, hc, hX' c hc, hV' c hc⟩)).ne'

/-- **The test function of fewer cubes does not vanish where that of more cubes does not**, at a
field which agrees with the other on the sets `□^{∼4}` of the fewer cubes (Core, `def:soft-test`,
`lem:box-tests`): every cube of `𝗌_j` in `X'` is a cube of `X`, and its factor `χ̄(f_□ / ε_j)` reads
the field on `□^{∼4}` only (`CubeTestParams.test_congr`). -/
theorem regionTest_ne_zero_of_inner_subset {j : ℕ} {hj : j ≤ C.k} {X X' : Finset (Site C.size)}
    {V V' : GField G (C.cellNum j)} (hXX' : (C.s j hj).inner X' ⊆ (C.s j hj).inner X)
    (hVV' : ∀ c ∈ (C.s j hj).inner X',
      EqOnBondsIn (n := C.cellNum j) ((C.cells j hj).pointsIn (cubeSupport C j hj c 4)) V V')
    (h : H.regionTest j hj X V ≠ 0) : H.regionTest j hj X' V' ≠ 0 :=
  H.regionTest_ne_zero_of_forall fun c hc ↦ ⟨X, V, hXX' hc, hVV' c hc, h⟩

variable {n : ℕ} {ℓ : Label C n} {P : OperationParams} {ρ : ℓ.RChoice}

/-- **The tests of the new region in the small and old components** (the consequence of Core
`lem:box-tests` used for `def:density`(iv)): where
the test function `χ_n(Ω'_n)` of the new label does not vanish at a gauge field `V_n` of
`T^{(n)}`, the test function `χ_n(Ω_n)` of the old label does not vanish at a field `V'_n` which
agrees with `V_n` off the bonds with an end in the boxes `Λ_X` of the treated components; "the
fields which these factors read are not changed by the operation".  The cubes of `χ_n(Ω_n)` are
cubes of `χ_n(Ω'_n)` (`Label.densityTestRegion_subset_densityTestRegion_rLabel`), and their sets
`□^{∼4}` miss the boxes (`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox`). -/
theorem labelTest_ne_zero_of_rLabel (hρ : ρ.TreatsSmallOld P)
    (hLR : 27 < C.L * C.R n) {V V' : GField G (C.cellNum n)}
    (hVV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V b.1 b.2 = V' b.1 b.2)
    (h : H.labelTest (ℓ.rLabel ρ hLR) V ≠ 0) : H.labelTest ℓ V' ≠ 0 :=
  H.regionTest_ne_zero_of_inner_subset
    (inner_mono (Label.densityTestRegion_subset_densityTestRegion_rLabel hρ hLR))
    (fun _ hc ↦ Label.RChoice.eqOnBondsIn_cubeSupport hVV'
      (hρ.disjoint_cubeSupport_treatedBox hc)) h

/-- **The test function of the new label does not vanish where those of `lem:box-tests` do not**
(Core, `lem:box-tests`, `def:density`(iv) for the terms of `𝐑ϱ`), for a choice which treats small
and old components, at a gauge field `V_n` of `T^{(n)}` and a field `V'_n` which agrees with it off
the bonds with an end in the boxes: if `χ_n(Ω_n)` of the old label and the tests of the cubes of
`𝗌_n` in `X \ W_{n-1}^{∼4}` of every treated component `X` do not vanish at `V'_n`, and
`χ_n(X^{∼-6})` of every component of the first class does not vanish at `V_n`, then the test
function `χ_n(Ω'_n)` of the new label does not vanish at `V_n`.  Every cube of the new test function
is one of these (`Label.inner_densityTestRegion_rLabel_subset`), and the first two kinds read the
field off the boxes (`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox`,
`Label.RChoice.TreatsSmallOld.disjoint_cubeSupport_treatedBox_of_mem_sdiff`). -/
theorem labelTest_rLabel_ne_zero (hρ : ρ.TreatsSmallOld P) (hLR : 27 < C.L * C.R n)
    {V V' : GField G (C.cellNum n)}
    (hVV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V b.1 b.2 = V' b.1 b.2)
    (h : H.labelTest ℓ V' ≠ 0)
    (hbox : ∀ X ∈ ρ.treated, H.regionTest n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4) V' ≠ 0)
    (hfirst : ∀ X ∈ ρ.first, H.regionTest n ℓ.ord_le
      ((C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 6) V ≠ 0) :
    H.labelTest (ℓ.rLabel ρ hLR) V ≠ 0 := by
  have hV' : ∀ b ∉ C.bondsMeeting n ℓ.ord_le (ρ.treated.biUnion (ℓ.treatedBox P)),
      V' b.1 b.2 = V b.1 b.2 := fun b hb ↦ (hVV' b hb).symm
  refine H.regionTest_ne_zero_of_forall fun c hc ↦ ?_
  rcases mem_union.1 (Label.inner_densityTestRegion_rLabel_subset hρ hLR hc) with hc | hc
  · rcases mem_union.1 hc with hc | hc
    · exact ⟨_, V', hc, Label.RChoice.eqOnBondsIn_cubeSupport hV'
        (hρ.disjoint_cubeSupport_treatedBox hc), h⟩
    · obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hc
      exact ⟨_, V', hcX, Label.RChoice.eqOnBondsIn_cubeSupport hV'
        (hρ.disjoint_cubeSupport_treatedBox_of_mem_sdiff (hρ X hX) hcX), hbox X hX⟩
  · obtain ⟨X, hX, hcX⟩ := mem_biUnion.1 hc
    exact ⟨_, V, hcX, fun _ _ ↦ rfl, hfirst X hX⟩

end HistoryTests

end WilsonLoop

end CoreLean
