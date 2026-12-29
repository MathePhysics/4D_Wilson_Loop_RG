module

public import CoreLean.WilsonLoop.Core.OperationFactorLocality
public import CoreLean.WilsonLoop.Core.TreatedMeasure

/-!
# The sets of a treated component for two labels which agree in it

The measure of a small and old component `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:component-measure`) "depends on the label in `X` only".  This file proves the part of this
statement which is about sets: for two labels `ℓ`, `ℓ'` of the order `n` with the same sets and the
same relic regions in `X` (`Label.ExtendsIn`), in both of which `X` is small and old, the sets of
bonds on which the variables of `X` live are the same, and so are the functions of the label in the
measure.  The reindexing of the variables and the statement on the measures are in
`Core/TreatedMeasureLocality.lean`.

## Main statements

* `Label.ExtendsIn.compl_sdiff`: two labels which agree in a set `S` agree off the rest of the two
  regions `Z_n`: elsewhere both have small fields at every scale.
* `Label.ExtendsIn.oldNbhd_eq`, `.reducedRegion_eq`, `.boxTree_eq`, `.stageDomain_eq`: the sets
  `W_j^{∼k}`, `Z''_j`, the tree `T^r_0` and the sets `D_j`.
* `Label.ExtendsIn.mem_supportPlus_congr`, `.boxHalfSites_eq`: the sites of `W⁺` far inside the set,
  and the support `Y_h ∩ W⁺` of `U_{h,1/2}`.
* `Label.IsSmallOld.boxVariableBonds_eq`, `.stageStarBonds_eq`, `.componentOuterBonds_eq`,
  `.oldHaarBonds_eq`: the bonds of the four families of variables.
* `Label.IsSmallOld.compl_cascadeStart_inter_subset`: near `X` the first set `Z^{(0)}` of the
  cascade lies in `Z_{j+1} ∩ X`, the condition under which `lem:region-components` is local.
* `Label.IsSmallOld.pieceIndicator_eq`, `.inter_shrinkSites_sdiff_Λ_eq`, `.stageOuterTest_eq`,
  `Label.ExtendsIn.boxHalfFactorAt_eq`: the functions in the densities.

## Implementation notes

* **The layers about `X`.**  A bond which meets `X`, a cube of `𝗋_{j+1}` next to `X` and the three
  layers of cubes which the cascade reads leave `X`.  Outside `X` they meet no large fields: `X` is
  free (`def:treated-components`(v)), and `2c + 2 ≥ 8` layers of cubes of `𝗋_n` separate it from the
  other components (`Label.IsSmallOld.notMem_Z_sdiff_of_near`).  So the agreement in `X` suffices.

## References

* Core, `def:component-measure`, `def:treated-components`, `def:reduced-regions`,
  `def:box-fluctuation`, `def:preparatory-tests`, `lem:region-components`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ ℓ' : Label C n}

/-! ### Labels of one order which agree in a set -/

namespace ExtendsIn

section Set

variable {S : Finset (Site C.size)} (h : ℓ.ExtendsIn ℓ' S)
include h

/-- The domains of labels of one order which agree in `S` have the same sites in `S`. -/
theorem mem_Ω_congr {x : Site C.size} (hx : x ∈ S) (j : ℕ) : x ∈ ℓ.Ω j ↔ x ∈ ℓ'.Ω j := by
  simpa [hx] using Finset.ext_iff.1 (h.agreeIn j).1 x

/-- The regions of small fields of labels of one order which agree in `S` have the same sites in
`S`. -/
theorem mem_Λ_congr {x : Site C.size} (hx : x ∈ S) (j : ℕ) : x ∈ ℓ.Λ j ↔ x ∈ ℓ'.Λ j := by
  simpa [hx] using Finset.ext_iff.1 (h.agreeIn j).2.1 x

theorem Z_inter_eq (j : ℕ) : ℓ.Z j ∩ S = ℓ'.Z j ∩ S := by
  ext x
  simp only [Z, mem_inter, mem_compl]
  exact and_congr_left fun hx ↦ not_congr (h.mem_Λ_congr hx j)

/-- **Labels which agree in `S` agree off the rest of their regions `Z_n`**: outside `S` such a site
lies in `Λ_n` for both labels, so in every `Ω_j` and `Λ_j`, `j ≤ n`, and in no `S_j` and no relic
region. -/
theorem compl_sdiff : ℓ.ExtendsIn ℓ' ((ℓ.Z n \ S) ∪ (ℓ'.Z n \ S))ᶜ := by
  have key {x : Site C.size} (hx : x ∈ ((ℓ.Z n \ S) ∪ (ℓ'.Z n \ S))ᶜ) (hxS : x ∉ S) :
      x ∈ ℓ.Λ n ∧ x ∈ ℓ'.Λ n := by
    simpa [Z, hxS] using hx
  refine ⟨le_rfl, fun j hj ↦ ⟨?_, ?_, ?_⟩, fun r hr hrS ↦ ?_⟩
  · ext x
    refine (mem_inter.trans (and_congr_left fun hx ↦ ?_)).trans mem_inter.symm
    by_cases hxS : x ∈ S
    · exact h.mem_Ω_congr hxS j
    · exact iff_of_true (ℓ.Λ_subset_Ω j (ℓ.Λ_anti hj (key hx hxS).1))
        (ℓ'.Λ_subset_Ω j (ℓ'.Λ_anti hj (key hx hxS).2))
  · ext x
    refine (mem_inter.trans (and_congr_left fun hx ↦ ?_)).trans mem_inter.symm
    by_cases hxS : x ∈ S
    · exact h.mem_Λ_congr hxS j
    · exact iff_of_true (ℓ.Λ_anti hj (key hx hxS).1) (ℓ'.Λ_anti hj (key hx hxS).2)
  · ext x
    refine (mem_inter.trans (and_congr_left fun hx ↦ ?_)).trans mem_inter.symm
    by_cases hxS : x ∈ S
    · simpa [hxS] using Finset.ext_iff.1 (h.sets j hj).2.2 x
    · exact iff_of_false (fun hx' ↦ disjoint_left.1 (ℓ.disjoint_S_Λ j) hx'
        (ℓ.Λ_anti hj (key hx hxS).1)) fun hx' ↦ disjoint_left.1 (ℓ'.disjoint_S_Λ j) hx'
          (ℓ'.Λ_anti hj (key hx hxS).2)
  · obtain ⟨x, hxr, hx⟩ := not_disjoint_iff.1 hrS
    by_cases hxS : x ∈ S
    · exact h.relics r hr (not_disjoint_iff.2 ⟨x, hxr, hxS⟩)
    · exact iff_of_false (fun h' ↦ disjoint_left.1 (ℓ.relic_disjoint_Λ r h') hxr
        (ℓ.Λ_anti hr (key hx hxS).1)) fun h' ↦ disjoint_left.1 (ℓ'.relic_disjoint_Λ r h') hxr
          (ℓ'.Λ_anti hr (key hx hxS).2)

/-- A bond within `S` meets the domain `Ω_j` of one label if and only if it meets that of the
other. -/
theorem mem_bondsMeeting_Ω_congr {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi S) (j : ℕ) :
    b ∈ C.bondsMeeting i hi (ℓ.Ω j) ↔ b ∈ C.bondsMeeting i hi (ℓ'.Ω j) := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  simp only [Scales.mem_bondsMeeting, h.mem_Ω_congr h₁, h.mem_Ω_congr h₂]

/-- **The sets `W⁺` of labels which agree in `S` have the same sites where `S` contains the sites
within `3 M L`** (Core, `def:density`(i)): `W⁺ = Ω₁^{∼2}` is formed with the cubes of `π₁`, of the
side `M L`, so that it reads `Ω₁` within two cubes of a site only. -/
theorem mem_supportPlus_congr {x : Site C.size}
    (hx : ∀ y, Blocks.dinf x y ≤ 3 * (C.M * C.L) → y ∈ S) :
    x ∈ ℓ.supportPlus ↔ x ∈ ℓ'.supportPlus := by
  suffices H : ∀ {ℓ₁ ℓ₂ : Label C n}, ℓ₁.ExtendsIn ℓ₂ S → x ∈ ℓ₁.supportPlus →
      x ∈ ℓ₂.supportPlus from ⟨H h, H h.symm⟩
  intro ℓ₁ ℓ₂ h₁ hx₁
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ₂.supportPlus_of_ord_eq_zero h0]
    exact mem_univ x
  rw [ℓ₁.supportPlus_of_one_le hn, mem_unionSites, mem_enlargeIter] at hx₁
  obtain ⟨c, hc, hnear⟩ := hx₁
  rw [ℓ₂.supportPlus_of_one_le hn, mem_unionSites, mem_enlargeIter]
  refine ⟨c, mem_inner.2 fun y hy ↦ ?_, hnear⟩
  rw [mem_sites] at hy
  have hd := dinf_le_of_near (hy ▸ hnear)
  rw [C.pi_side, pow_one, Blocks.dinf_comm] at hd
  exact (h₁.mem_Ω_congr (hx y hd) 1).1 (mem_inner.1 hc (mem_sites.2 hy))

end Set

/-! ### The regions of a component -/

variable {X : Finset (C.pi n ℓ.ord_le).Idx} (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
include h

/-- The sets `W_j^{∼k}` are formed with `Z_j ∩ X`. -/
theorem oldNbhd_eq (j k : ℕ) : ℓ.oldNbhd X j k = ℓ'.oldNbhd X j k := by
  by_cases hj : j < n
  · rw [oldNbhd_of_lt hj, oldNbhd_of_lt hj, oldCubes, oldCubes]
    congr 3
    refine unionSites_injective ?_
    rw [unionSites_largeCubes_inter_refine hj.le, unionSites_largeCubes_inter_refine hj.le]
    exact h.Z_inter_eq j
  · simp only [oldNbhd, hj, ↓reduceDIte]

variable (P : OperationParams)

theorem shrunkRegion_eq (t : ℕ) : ℓ.shrunkRegion P X t = ℓ'.shrunkRegion P X t := by
  induction t with
  | zero => exact h.oldNbhd_eq _ _
  | succ t ih => simp only [shrunkRegion, ih]

/-- The reduced regions `Z''_j` are formed with the sets `Z_j ∩ X`. -/
theorem reducedRegion_eq (j : ℕ) : ℓ.reducedRegion P X j = ℓ'.reducedRegion P X j := by
  simp only [reducedRegion, h.Z_inter_eq, h.oldNbhd_eq, h.shrunkRegion_eq]

theorem boxShell_eq (q : ℕ) : ℓ.boxShell P X q = ℓ'.boxShell P X q := by
  simp only [boxShell, treatedBox, h.oldNbhd_eq, h.reducedRegion_eq]

/-- **The tree `T^r_0`** is formed with the sets `P_q` in `X`. -/
theorem boxTree_eq (R : SignedPerm (Fin 4)) (i : ℕ) (hi : i ≤ C.k) :
    ℓ.boxTree P X R i hi = ℓ'.boxTree P X R i hi := by
  simp only [boxTree, boxPointsImage, boxPoints, h.boxShell_eq]

omit h in
/-- The reduced domains `Ω''_j` in a set in which the labels agree. -/
theorem mem_reducedΩ_congr {S : Finset (Site C.size)} (h : ℓ.ExtendsIn ℓ' S)
    (hS : (C.pi n ℓ.ord_le).unionSites X ⊆ S) {x : Site C.size} (hx : x ∈ S) (j : ℕ) :
    x ∈ ℓ.reducedΩ P X j ↔ x ∈ ℓ'.reducedΩ P X j := by
  unfold reducedΩ
  split_ifs
  · exact h.mem_Ω_congr hx j
  · simp only [mem_union, mem_sdiff, h.mem_Ω_congr hx, (h.mono hS).reducedRegion_eq]

/-- **The sets `D_j`** lie in `X`. -/
theorem stageDomain_eq (j : ℕ) : ℓ.stageDomain P X j = ℓ'.stageDomain P X j := by
  ext x
  simp only [stageDomain, mem_inter, mem_sdiff]
  exact and_congr_right fun hx ↦ and_congr (h.mem_reducedΩ_congr P Subset.rfl hx _)
    (not_congr (h.mem_Ω_congr hx _))

/-- The cubes of `𝗋_{j+1}` in `Z_{j+1} ∩ X`. -/
theorem stepLargeCubes_eq (j : ℕ) (hj : j < n) :
    ℓ.stepLargeCubes X j hj = ℓ'.stepLargeCubes X j hj := by
  simp only [stepLargeCubes, h.Z_inter_eq]

end ExtendsIn

/-! ### The layers about a small and old component -/

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

namespace IsSmallOld

/-- **`8` layers of cubes of `𝗋_j`, `j ≤ n`, about a small and old component do not meet the other
components** of `Z_n` (Core, `def:treated-components`(v), with the width `c ≥ 3`). -/
theorem notMem_Z_sdiff_of_near (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : j ≤ n) {x y : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hxy : Near 8 ((C.r j (hj.trans ℓ.ord_le)).cubeOf x) ((C.r j (hj.trans ℓ.ord_le)).cubeOf y)) :
    y ∉ ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X := by
  intro hy
  obtain ⟨hyZ, hyX⟩ := mem_sdiff.1 hy
  have hc : (C.pi n ℓ.ord_le).cubeOf y ∈ ℓ.largeCubes n ℓ.ord_le :=
    ℓ.mem_largeCubes.2 ((ℓ.isUnion_Z le_rfl) y hyZ)
  rw [← biUnion_touchComponents (ℓ.largeCubes n ℓ.ord_le), mem_biUnion] at hc
  obtain ⟨X', hX', hyX'⟩ := hc
  have hne : X' ≠ X := by
    rintro rfl
    exact hyX (mem_unionSites.2 hyX')
  have hxy' := Near.parent (C.r_side_dvd_r_of_le hj ℓ.ord_le) hxy
  rw [parent_cubeOf (C.r_side_dvd_r_of_le hj ℓ.ord_le),
    parent_cubeOf (C.r_side_dvd_r_of_le hj ℓ.ord_le)] at hxy'
  have hcover {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Site C.size}
      (hz : z ∈ (C.pi n ℓ.ord_le).unionSites Y) :
      (C.r n ℓ.ord_le).cubeOf z ∈ cover (C.pi n ℓ.ord_le) (C.r n ℓ.ord_le) Y :=
    mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r ℓ.ord_le) Y hz)
  exact disjoint_left.1 (hX.free X' hX' hne)
    (mem_enlargeIter.2 ⟨_, hcover hx, hxy'.mono (by have := P.three_le_width; omega)⟩)
    (subset_enlargeIter _ _ (hcover (mem_unionSites.2 hyX')))

/-- A bond of `T^{(i)}`, `i ≤ n`, which meets a small and old component does not meet the others. -/
theorem notMem_bondsMeeting_Z_sdiff (hX : ℓ.IsSmallOld P X) {i : ℕ} (hi : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i (hi.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X)) :
    b ∉ C.bondsMeeting i (hi.trans ℓ.ord_le) (ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X) := by
  have hik := hi.trans ℓ.ord_le
  have hd := (C.cells i hik).dinf_centre_add_unit_le b.2 b.1
  have hside : (C.cells i hik).side ≤ 1 * (C.r i hik).side := by
    rw [one_mul]
    exact Nat.le_of_dvd (C.r i hik).side_pos (C.cells_side_dvd_r hik)
  have hnear := (near_of_dinf_le (g := C.r i hik) (hd.trans hside)).mono (by omega : 1 ≤ 8)
  have hself (z : Site C.size) : Near 8 ((C.r i hik).cubeOf z) ((C.r i hik).cubeOf z) :=
    near_refl _ _
  intro hb'
  rcases Scales.mem_bondsMeeting.1 hb with hx | hx <;>
    rcases Scales.mem_bondsMeeting.1 hb' with hy | hy
  · exact hX.notMem_Z_sdiff_of_near hi hx (hself _) hy
  · exact hX.notMem_Z_sdiff_of_near hi hx hnear hy
  · exact hX.notMem_Z_sdiff_of_near hi hx hnear.symm hy
  · exact hX.notMem_Z_sdiff_of_near hi hx (hself _) hy

section Common

variable (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X)
include hX hX'

/-- **Two labels which agree in `X` agree within the `8` layers of cubes of `𝗋_j` about `X`**, for a
common small and old component `X`: these layers do not meet the other components of `Z_n` for
either label (`ExtendsIn.compl_sdiff`, `notMem_Z_sdiff_of_near`). -/
theorem mem_compl_sdiff_of_near {j : ℕ} (hj : j ≤ n) {x y : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X)
    (hxy : Near 8 ((C.r j (hj.trans ℓ.ord_le)).cubeOf x) ((C.r j (hj.trans ℓ.ord_le)).cubeOf y)) :
    y ∈ ((ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X) ∪
      (ℓ'.Z n \ (C.pi n ℓ.ord_le).unionSites X))ᶜ :=
  mem_compl.2 (notMem_union.2 ⟨hX.notMem_Z_sdiff_of_near hj hx hxy,
    hX'.notMem_Z_sdiff_of_near hj hx hxy⟩)

/-- The bonds of `T^{(i)}`, `i ≤ n`, which meet a common small and old component lie where the two
labels agree. -/
theorem mem_bondsWithin_compl_sdiff {i : ℕ} (hi : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsMeeting i (hi.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X)) :
    b ∈ C.bondsWithin i (hi.trans ℓ.ord_le) ((ℓ.Z n \ (C.pi n ℓ.ord_le).unionSites X) ∪
      (ℓ'.Z n \ (C.pi n ℓ.ord_le).unionSites X))ᶜ := by
  rw [Scales.mem_bondsWithin_compl, Scales.bondsMeeting_union, notMem_union]
  exact ⟨hX.notMem_bondsMeeting_Z_sdiff hi hb, hX'.notMem_bondsMeeting_Z_sdiff hi hb⟩

end Common

/-! ### The bonds of the variables -/

variable (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
include h

/-- **The bonds `D*_j`** of the coordinates of the stages (Core, `def:component-measure`) lie within
`X`, where the labels agree. -/
theorem stageStarBonds_eq (hX : ℓ.IsSmallOld P X) (j : ℕ) (hj : j < n) :
    ℓ.stageStarBonds P X j hj = ℓ'.stageStarBonds P X j hj := by
  have hf : ℓ.stageFineBonds P X j hj = ℓ'.stageFineBonds P X j hj := by
    ext b
    simp only [stageFineBonds, mem_sdiff, ← h.stageDomain_eq P]
    exact and_congr_right fun hb ↦ not_congr (h.mem_bondsMeeting_Ω_congr
      (hX.bondsMeeting_stageDomain_subset_bondsWithin _ j.le_succ hb) _)
  have hc : ℓ.stageCoarseBonds P X j hj = ℓ'.stageCoarseBonds P X j hj := by
    ext b
    simp only [stageCoarseBonds, mem_sdiff, ← h.stageDomain_eq P]
    exact and_congr_right fun hb ↦ not_congr (h.mem_bondsMeeting_Ω_congr
      (hX.bondsMeeting_stageDomain_subset_bondsWithin _ le_rfl hb) _)
  rw [stageStarBonds, stageStarBonds, hf, hc]

/-- **The bonds `𝐁₀`** of the box of `X` lie within `X`, where the labels agree. -/
theorem boxBonds_eq (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X) (hL : 28 ≤ C.L) (i : ℕ)
    (hi : i ≤ C.k) : hX.boxBonds hL i hi = hX'.boxBonds hL i hi := by
  have hbox : ℓ.treatedBoxShell P X = ℓ'.treatedBoxShell P X := by
    simp only [treatedBoxShell, treatedBox, h.oldNbhd_eq]
  ext b
  rw [hX.mem_boxBonds, hX'.mem_boxBonds, ← hbox, ← h.oldNbhd_eq]
  refine and_congr_left fun ⟨hb, _⟩ ↦ ?_
  simp only [DomainSeq.mem_layerBonds]
  change (_ ∈ ℓ.stageΩ P X P.depth i ∨ _ ∈ ℓ.stageΩ P X P.depth i) ∧
    _ ∉ ℓ.stageΩ P X P.depth (i + 1) ∧ _ ∉ ℓ.stageΩ P X P.depth (i + 1) ↔
      (_ ∈ ℓ'.stageΩ P X P.depth i ∨ _ ∈ ℓ'.stageΩ P X P.depth i) ∧
        _ ∉ ℓ'.stageΩ P X P.depth (i + 1) ∧ _ ∉ ℓ'.stageΩ P X P.depth (i + 1)
  have hstage {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) (j : ℕ) :
      x ∈ ℓ.stageΩ P X P.depth j ↔ x ∈ ℓ'.stageΩ P X P.depth j := by
    unfold stageΩ
    split_ifs
    exacts [h.mem_reducedΩ_congr P Subset.rfl hx j, h.mem_Ω_congr hx j]
  rcases le_or_gt i n with hin | hin
  · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hX.bondsMeeting_treatedBox_subset_bondsWithin hi
      hin (Scales.bondsMeeting_mono sdiff_subset hb))
    rw [hstage h₁, hstage h₂, hstage h₁, hstage h₂]
  · have hΩ (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx) : ℓ.stageΩ P X P.depth i = ∅ := by
      unfold stageΩ
      split_ifs
      exacts [reducedΩ_of_gt hin, ℓ.Ω_of_lt i hin]
    simp [hΩ]

/-- **The bonds `𝐁₀ \ T^r_0`** of the fluctuation field of the box (Core,
`def:component-measure`). -/
theorem boxVariableBonds_eq (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X) (hL : 28 ≤ C.L)
    (R : SignedPerm (Fin 4)) : hX.boxVariableBonds hL R = hX'.boxVariableBonds hL R := by
  simp only [boxVariableBonds, boxBonds_eq h hX hX', h.boxTree_eq]

/-- **The bonds `𝖡^out_{Z_{j+1} ∩ X}`** of the outer variables (Core, `def:component-measure`). -/
theorem componentOuterBonds_eq (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X) (j : ℕ)
    (hj : j < n) : ℓ.componentOuterBonds X j hj = ℓ'.componentOuterBonds X j hj := by
  have hk := hj.trans_le ℓ.ord_le
  have hcell (ℓ : Label C n) : (C.cells (j + 1) hk).IsUnion (ℓ.Ω (j + 1)) :=
    (ℓ.isUnion_Ω (j + 1) hj).of_dvd (C.cells_side_dvd_pi hk)
  ext b
  simp only [componentOuterBonds, mem_inter, ← h.Z_inter_eq]
  refine and_congr_left fun hb ↦ ?_
  have hbΩ := h.compl_sdiff.mem_bondsMeeting_Ω_congr (mem_bondsWithin_compl_sdiff hX hX' hj.le
    (Scales.bondsMeeting_mono inter_subset_right hb)) (j + 1)
  exact ⟨fun hb' ↦ Scales.mem_stepStarBonds_of_mem_bondsMeeting (hcell ℓ) hb'
      (hbΩ.1 (C.stepStarBonds_subset _ _ _ hb')),
    fun hb' ↦ Scales.mem_stepStarBonds_of_mem_bondsMeeting (hcell ℓ') hb'
      (hbΩ.2 (C.stepStarBonds_subset _ _ _ hb'))⟩

/-- **The Haar distributed bonds of the old region** (Core, `def:component-measure`). -/
theorem oldHaarBonds_eq (hX : ℓ.IsSmallOld P X) : ℓ.oldHaarBonds P X = ℓ'.oldHaarBonds P X := by
  have hW : ∀ {k}, k ≤ 10 → ℓ.oldNbhd X (P.oldOrder n) k ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt
  have hΩ : ℓ.Ω (P.oldOrder n) ∩ ℓ.oldNbhd X (P.oldOrder n) 1 =
      ℓ'.Ω (P.oldOrder n) ∩ ℓ'.oldNbhd X (P.oldOrder n) 1 := by
    ext x
    rw [mem_inter, mem_inter, ← h.oldNbhd_eq]
    exact and_congr_left fun hx ↦ h.mem_Ω_congr (hW (by omega) hx) _
  ext b
  simp only [oldHaarBonds, mem_sdiff, ← hΩ, mem_biUnion, mem_relicsAt]
  refine and_congr_right fun hb ↦ not_congr (exists_congr fun r ↦ and_congr_left fun hbr ↦
    and_congr_left fun hr ↦ h.relics r (hr.trans_le (P.oldOrder_le n)) ?_)
  -- both ends of the bond lie in `W_h^{∼2} ⊆ X`
  have hb₂ := Scales.mem_bondsWithin.1 (bondsMeeting_oldNbhd_subset_bondsWithin
    (ℓ.oldOrder_le_k P) (Nat.le_succ _) 1 (Scales.bondsMeeting_mono inter_subset_right hb))
  rcases Scales.mem_bondsMeeting.1 hbr with hx | hx
  exacts [not_disjoint_iff.2 ⟨_, hx, hW (by omega) hb₂.1⟩,
    not_disjoint_iff.2 ⟨_, hx, hW (by omega) hb₂.2⟩]

/-! ### The functions in the densities -/

variable {j : ℕ} (hjn : j < n)

/-- The sites of `X` in `Ω_{j+1}^{∼-1}` (the operation of `𝗋_{j+1}`): the cubes next to `X` lie
where the labels agree. -/
theorem mem_shrinkSites_Ω_congr (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X)
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
    x ∈ (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1 ↔
      x ∈ (C.r (j + 1) (hjn.trans_le ℓ.ord_le)).shrinkSites (ℓ'.Ω (j + 1)) 1 := by
  simp only [shrinkSites, mem_unionSites, mem_shrink, mem_inner]
  refine forall₂_congr fun c hc ↦ forall₂_congr fun y hy ↦ h.compl_sdiff.mem_Ω_congr
    (mem_compl_sdiff_of_near hX hX' hjn hx ?_) _
  rw [mem_sites.1 hy]
  exact hc.mono (by omega)

omit h in
/-- **Near a small and old component the first set `Z^{(0)}` of the cascade of the step `j + 1` lies
in `Z_{j+1} ∩ X`** (Core, `lem:region-components`, `eq:old-component`), for `𝖱 = ∅`: a cube of
`Z^{(0)}` next to `Z_{j+1} ∩ X` is within two cubes of `𝗋_{j+1}` of a site off `Ω_{j+1}`, which lies
in `X` by the freeness, so in `X \ Ω_{j+1} = W_j^{∼8}`; and `W_j^{∼10} = Z_{j+1} ∩ X`. -/
theorem compl_cascadeStart_inter_subset (hX : ℓ.IsSmallOld P X) (hj : P.oldOrder n ≤ j) :
    (C.cascadeStart (hjn.trans_le ℓ.ord_le)
        ((C.r (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.Ω (j + 1))) ∅)ᶜ ∩
      enlarge (ℓ.stepLargeCubes X j hjn) ⊆ ℓ.stepLargeCubes X j hjn := by
  have hk := hjn.trans_le ℓ.ord_le
  intro c hc
  obtain ⟨hc₀, hcX⟩ := mem_inter.1 hc
  obtain ⟨e, he, hec⟩ := mem_enlarge.1 hcX
  have hc₂ : c ∈ enlargeIter 2 ((C.r (j + 1) hk).inner (ℓ.Ω (j + 1)))ᶜ := by
    simpa [CubeSystem.compl_cascadeStart, meet, enlarge] using hc₀
  obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hc₂
  obtain ⟨y, hyd, hyΩ⟩ := not_subset.1 (mt mem_inner.2 (mem_compl.1 hd))
  -- the site `y` off `Ω_{j+1}` lies in `X`, so in `W_j^{∼8}`
  have heX := (mem_inter.1 (mem_inner.1 he ((C.r (j + 1) hk).centre_mem_sites e))).2
  have hyZ : y ∈ ℓ.Z n := mem_compl.2 fun hyΛ ↦
    hyΩ (ℓ.Λ_subset_Ω _ (ℓ.Λ_anti (Nat.succ_le_of_lt hjn) hyΛ))
  have hyX : y ∈ (C.pi n ℓ.ord_le).unionSites X := by
    by_contra hyX
    refine hX.notMem_Z_sdiff_of_near (Nat.succ_le_of_lt hjn) heX ?_ (mem_sdiff.2 ⟨hyZ, hyX⟩)
    rw [cubeOf_centre, mem_sites.1 hyd]
    exact ((show Near 1 e c from hec).trans hdc.symm).mono (by omega)
  have hyW : y ∈ ℓ.oldNbhd X j 8 := by
    rw [← hX.sdiff_Ω j hj hjn]
    exact mem_sdiff.2 ⟨hyX, hyΩ⟩
  rw [oldNbhd_of_lt hjn, mem_unionSites, mem_sites.1 hyd] at hyW
  rw [stepLargeCubes, hX.Z_inter j hj hjn, oldNbhd_of_lt hjn, inner_unionSites]
  obtain ⟨q, hq, hqd⟩ := mem_enlargeIter.1 hyW
  exact mem_enlargeIter.2 ⟨q, hq, hqd.trans hdc⟩

/-- **The factor of `Z_{j+1} ∩ X` in the indicator `𝟏_{Λ_{j+1}}`** (Core, `def:component-measure`,
the last clause of `lem:region-components`). -/
theorem pieceIndicator_eq (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X)
    (hj : P.oldOrder n ≤ j) (t : ℝ≥0∞) (a : Fin 4 × Site (C.cellNum j) → ℝ≥0∞) :
    C.pieceIndicator (hjn.trans_le ℓ.ord_le)
        ((C.r (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ.Ω (j + 1))) ∅ t
        (ℓ.stepLargeCubes X j hjn) a =
      C.pieceIndicator (hjn.trans_le ℓ.ord_le)
        ((C.r (j + 1) (hjn.trans_le ℓ.ord_le)).inner (ℓ'.Ω (j + 1))) ∅ t
        (ℓ'.stepLargeCubes X j hjn) a := by
  have hk := hjn.trans_le ℓ.ord_le
  have hin' := hX'.compl_cascadeStart_inter_subset hjn hj
  rw [← h.stepLargeCubes_eq] at hin' ⊢
  refine if_congr (CubeSystem.pieceRegion_eq_iff_of_agree (fun c hc ↦ ?_) (fun _ _ ↦ Iff.rfl)
    (fun _ _ _ ↦ Iff.rfl) (hX.compl_cascadeStart_inter_subset hjn hj) hin') rfl rfl
  obtain ⟨e, he, hec⟩ := mem_enlarge.1 hc
  have heX := (mem_inter.1 (mem_inner.1 he ((C.r (j + 1) hk).centre_mem_sites e))).2
  simp only [mem_inner]
  refine forall₂_congr fun y hy ↦ h.compl_sdiff.mem_Ω_congr
    (mem_compl_sdiff_of_near hX hX' hjn heX ?_) _
  rw [cubeOf_centre, mem_sites.1 hy]
  exact (show Near 1 e c from hec).mono (by omega)

/-- The region of the factors of `χ^{(j)}` in `X`. -/
theorem inter_shrinkSites_sdiff_Λ_eq (hX : ℓ.IsSmallOld P X) (hX' : ℓ'.IsSmallOld P X) :
    (C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (j + 1) (hjn.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1 \ ℓ.Λ (j + 1)) =
      (C.pi n ℓ.ord_le).unionSites X ∩
        ((C.r (j + 1) (hjn.trans_le ℓ.ord_le)).shrinkSites (ℓ'.Ω (j + 1)) 1 \ ℓ'.Λ (j + 1)) := by
  ext x
  simp only [mem_inter, mem_sdiff]
  exact and_congr_right fun hx ↦ and_congr (mem_shrinkSites_Ω_congr h hjn hX hX' hx)
    (not_congr (h.mem_Λ_congr hx _))

end IsSmallOld

/-- **The test `χ^{(j)}_cpl`** of the outer variable (Core, `def:preparatory-tests`(iv)): its cubes
lie in `X`, and the bonds of their tests do not meet the other components. -/
theorem IsSmallOld.stageOuterTest_eq {G : GaugeGroup N} [CompactSpace G.carrier]
    {P : ROperationParams} (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hX' : ℓ'.IsSmallOld P.toOperationParams X)
    (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n) (A : Form1 N (C.cellNum j)) :
    ℓ.stageOuterTest X 𝔫 j hj A = ℓ'.stageOuterTest X 𝔫 j hj A := by
  classical
  have hset : (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.Ω (j + 1) \
        (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ.Ω (j + 1)) 1) =
      (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ'.Ω (j + 1) \
        (C.r (j + 1) (hj.trans_le ℓ.ord_le)).shrinkSites (ℓ'.Ω (j + 1)) 1) := by
    ext x
    simp only [mem_inter, mem_sdiff]
    exact and_congr_right fun hx ↦ and_congr (h.mem_Ω_congr hx _)
      (not_congr (mem_shrinkSites_Ω_congr h hj hX hX' hx))
  unfold stageOuterTest
  rw [hset]
  refine prod_congr rfl fun c hc ↦ if_congr (forall_congr' fun b ↦ ?_) rfl rfl
  have hcX := (mem_inter.1 (mem_inner.1 hc (centre_mem_sites c))).1
  simp only [mem_inter]
  refine imp_congr_left (and_congr_right fun hb ↦ h.compl_sdiff.mem_bondsMeeting_Ω_congr ?_ _)
  rw [Scales.mem_bondsWithin_compl, Scales.bondsMeeting_union, notMem_union]
  exact ⟨fun h' ↦ hX.notMem_otherComponentBonds_of_mem_deviationBonds hj hcX hb (mem_coe.2 h'),
    fun h' ↦ hX'.notMem_otherComponentBonds_of_mem_deviationBonds hj hcX hb (mem_coe.2 h')⟩

/-- **The support `Y_h ∩ W⁺` of `U_{h,1/2}`** (Core, `def:box-fluctuation`(v)) is the same for two
labels which agree in `X`: `W⁺` reads `Ω₁` within `3 M L` of `Y_h = W_h^{∼3}`, which lies in
`W_h^{∼5} ⊆ X` (`mem_supportPlus_congr`). -/
theorem ExtendsIn.boxHalfSites_eq {P : ROperationParams}
    (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
    (hX : ℓ.IsSmallOld P.toOperationParams X) : ℓ.boxHalfSites P X = ℓ'.boxHalfSites P X := by
  have hh := hX.oldOrder_lt
  unfold boxHalfSites
  ext x
  rw [mem_inter, mem_inter, ← h.oldNbhd_eq]
  refine and_congr_right fun hx ↦ h.mem_supportPlus_congr fun y hy ↦
    hX.oldNbhd_subset_unionSites le_rfl hh (k := 5) (by norm_num) ?_
  rw [oldNbhd_of_lt hh, mem_unionSites, mem_enlargeIter] at hx ⊢
  obtain ⟨c, hc, hnear⟩ := hx
  refine ⟨c, hc, hnear.trans (r' := 2) (near_of_dinf_le_mul_side (hy.trans ?_))⟩
  have hL := C.one_lt_L
  have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_pow _ _ C.L_pos
  have hLL : C.L ≤ C.L ^ (P.oldOrder n) :=
    Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hX.isActive.one_le_oldOrder) _
  rw [CubeSystem.r_side, pow_succ]
  calc 3 * (C.M * C.L) = C.M * (3 * C.L) := by ring
    _ ≤ C.M * (2 * (C.L * C.L)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = 2 * (C.M * 1 * (C.L * C.L)) := by ring
    _ ≤ 2 * (C.M * C.R (P.oldOrder n + 1) * (C.L ^ P.oldOrder n * C.L)) := by gcongr

/-- **The test function `χ_{h,1/2}`** (Core, `def:box-fluctuation`(v)) is formed with the domains of
the label in `Y_h = W_h^{∼3} ⊆ X`: the sequence localised to `Y_h`, the support `Y_h ∩ W⁺` and the
region of the test are the same for the two labels. -/
theorem ExtendsIn.boxHalfFactorAt_eq {G : GaugeGroup N} [CompactSpace G.carrier]
    {P : ROperationParams} (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
    (hX : ℓ.IsSmallOld P.toOperationParams X) (𝔫 : StageNumbers C G) :
    ℓ.boxHalfFactorAt P X 𝔫 = ℓ'.boxHalfFactorAt P X 𝔫 := by
  classical
  have hY : ℓ.oldNbhd X (P.oldOrder n) 3 ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num)
  have hseq : ℓ.boxHalfSeq P X 𝔫 = ℓ'.boxHalfSeq P X 𝔫 := by
    refine DomainSeq.ext (funext fun i ↦ ?_)
    simp only [boxHalfSeq, DomainSeq.localisedSeq_Ω, ← h.oldNbhd_eq]
    rcases i.eq_zero_or_pos with rfl | hi
    · rw [DomainSeq.Ω_zero, DomainSeq.Ω_zero]
    · ext x
      refine (mem_inter.trans (and_congr_left fun hx ↦ h.mem_Ω_congr (hY ?_) i)).trans
        mem_inter.symm
      rcases le_or_gt i (P.oldOrder n) with hin | hin
      · rw [minimalΩ_of_le hin] at hx
        exact minimalDomain_subset hi hx
      · simp [minimalΩ_of_lt hin] at hx
  -- the test as a function of the sequence, of `W_h^{∼1}`, of the support and of the region
  let f (D : DomainSeq C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.heMc 27) (Y T R : Finset (Site C.size))
      (F : Data G C.toScales) : ℝ≥0∞ :=
    let F₁ := Data.piecewise (fun i hi ↦ C.bondsMeeting i hi Y) F 1
    @ite _ (IsRegularData 𝔫.cubeTest.hr D T F₁ P.aStar ∧
        IsRegularData 𝔫.cubeTest.hr D T F₁ 𝔫.cubeTest.a₁v) (Classical.propDecidable _)
      (C.plaqTestValue (P.oldOrder n) R (measurableAxialMinimiser 𝔫.cubeTest.hr D T
        𝔫.cubeTest.hG 𝔫.𝔱 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v F₁)) ⊤
  have hR : ℓ.boxHalfRegion P X = ℓ'.boxHalfRegion P X := by
    simp only [boxHalfRegion, h.oldNbhd_eq]
  have hf (F : Data G C.toScales) : ℓ.boxHalfTest P X 𝔫 F = ℓ'.boxHalfTest P X 𝔫 F := by
    change f (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 1) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfRegion P X) F =
      f (ℓ'.boxHalfSeq P X 𝔫) (ℓ'.oldNbhd X (P.oldOrder n) 1) (ℓ'.boxHalfSites P X)
        (ℓ'.boxHalfRegion P X) F
    rw [hseq, h.oldNbhd_eq, h.boxHalfSites_eq hX, hR]
  funext F
  rw [boxHalfFactorAt, boxHalfFactorAt, hf]

end Label

end WilsonLoop

end CoreLean
