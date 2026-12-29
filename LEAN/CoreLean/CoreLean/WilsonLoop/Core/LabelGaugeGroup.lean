module

public import CoreLean.WilsonLoop.Core.StageCovariance
public import CoreLean.WilsonLoop.Core.StepField

/-!
# The group of the gauge transformations of a label — `lem:step-term`, `lem:stage-invariance`

Two gauge fixings act on a term of a density of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`): that of the next step (`thm:step-identity`), whose
transformations `ũ` are constant on the blocks of `T^{(n)}` and `id` near `Z_n` (the proof of
`lem:step-term`), and those of the stages of the operation `𝐑` in a small and old component
(`lem:stage-invariance`).  In both cases the Core shows that the density of the term does not change
since `ũ` is constant on the blocks on which the background is determined.  This file defines one
group `𝒢(ℓ)` of gauge transformations of `T^{(0)}` which contains all of them and does not grow in a
step, so that the invariance of the terms can be proved by induction along the construction, for the
whole group at once.

The group `𝒢(ℓ)` of a label of the order `n` consists of the `w : T^{(0)} → G` such that

* (a) for `j < n`, `w` is constant on the blocks `B^{j+1}(y)` of the points `y` of `T^{(j+1)}` in
  `𝕋 \ Z'^{∼5}_j`, the points where the step `j + 1` can fix the gauge (`def:step-regions`(ii));
* (b) `w = id` within `a_m` of a relic region `(Y, m)`: the measure of a relic region is that of
  fields in the gauge of its box (`def:box-weight`(ii)), which other transformations do not keep.

## Main definitions

* `CoreLean.WilsonLoop.Label.ZpAt`, `CoreLean.WilsonLoop.Label.gaugeRegion`: `Z'_j` and
  `𝕋 \ Z'^{∼5}_j`, for every scale `j`.
* `CoreLean.WilsonLoop.Label.gaugeGroup`: the group `𝒢(ℓ)`, a subgroup of `T^{(0)} → G`.

## Main statements

* `Label.mem_gaugeGroup`: the two conditions; `Label.apply_centre_cubeOf_of_mem_gaugeGroup` and
  `Label.apply_eq_one_of_mem_gaugeGroup` are its two halves.
* `Label.gaugeGroup_of_ord_zero`: at the order `0` it is the group of all transformations.
* `Label.mem_gaugeGroup_step_iff`, `Label.gaugeGroup_step_le`: a step adds the condition (a) at
  the order `n`, so that `𝒢(ℓ') ⊆ 𝒢(ℓ)`.
* `Label.Separated.Ω_succ_subset_gaugeRegion`: `Ω_{j+1} ⊆ 𝕋 \ Z'^{∼5}_j` for a separated label, so
  that `w ∈ 𝒢(ℓ)` is constant on the blocks of the determining set (`gaugeGroup_apply_centre_of_Ω`).
* `Label.blockConst_mem_gaugeGroup`, `Label.blockConst_eq_one_of_notMem_gaugeRegion`: the
  transformations `ũ` of a step lie in `𝒢(ℓ)` and are `id` on `Z'^{∼5}_n ⊇ Z_n`.
* `Label.IsSmallOld.stageBlockGauge_mem_gaugeGroup`: so do the transformations `ũ` of the stages.
* `Label.IsSmallOld.relic_subset_unionSites_of_mem_siteNbhd`,
  `Label.IsSmallOld.siteNbhd_relic_subset_oldNbhd`: a relic region near a small and old component
  lies in it, and lies in `W_h^{∼1}` with its neighbourhood if its scale is at most `h`.

## Implementation notes

* **Not in the Core.**  The Core reads the invariance off the closed formula of the integrand, for
  one transformation at a time, and has no name for `𝒢(ℓ)`.
* **The relic regions in a treated component.**  That the groups `𝒢_j` lie in `𝒢(ℓ)` needs that
  the relic regions in a small and old component have scales at most `h`.  They have scales below
  `h` by `def:treated-components`(iv): a relic region of the scale `j` is formed by the operation of
  the order `j` only, and that of an order `h ≤ j < n` "has made none of them a component of the
  second class".  This is a condition on the formation of the label and not part of
  `Label.IsSmallOld`, so the bound of the scales is a hypothesis of
  `Label.IsSmallOld.stageBlockGauge_mem_gaugeGroup`.  It holds for a label with isolated relic
  regions, and the labels of the construction have them:
  `Label.IsSmallOld.stageBlockGauge_mem_gaugeGroup_of_isolatedRelics` (`Core/SeparatedLabels.lean`)
  has no such hypothesis.

## References

* Core `def:label`, `def:step-regions`, `lem:step-term`, `lem:stage-invariance`,
  `def:treated-components`(iv), `def:box-weight`(ii), `lem:preparatory-geometry`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- A relic region lies in the region of large fields of its scale. -/
theorem relic_subset_Z {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics) : r.2 ⊆ ℓ.Z r.1 :=
  fun _ hx ↦ mem_compl.2 (disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) hx)

/-! ### The points where a step can fix the gauge -/

/-- **`Z'_j`** at a scale `j < k` (Core, `def:step-regions`): the cubes of `𝗋_{j+1}` which meet the
region `Z_j` of large fields.  At the order of the label it is `Label.Zp`. -/
def ZpAt (j : ℕ) (hj : j < C.k) : Finset (C.r (j + 1) hj).Idx :=
  meet (C.pi j hj.le) (C.r (j + 1) hj) (ℓ.largeCubes j hj.le)

/-- **The region `𝕋 \ Z'^{∼5}_j`** (Core, `def:step-regions`(ii)), whose points of `T^{(j+1)}` are
those where the step `j + 1` can fix the gauge (`mem_gaugePoints_empty_iff`). -/
def gaugeRegion (j : ℕ) (hj : j < C.k) : Finset (Site C.size) :=
  (C.r (j + 1) hj).unionSites (enlargeIter 5 (ℓ.ZpAt j hj))ᶜ

variable {ℓ}

theorem ZpAt_self (hk : n < C.k) : ℓ.ZpAt n hk = ℓ.Zp hk :=
  rfl

theorem mem_gaugeRegion {j : ℕ} {hj : j < C.k} {x : Site C.size} :
    x ∈ ℓ.gaugeRegion j hj ↔ (C.r (j + 1) hj).cubeOf x ∉ enlargeIter 5 (ℓ.ZpAt j hj) := by
  rw [gaugeRegion, mem_unionSites, mem_compl]

/-- The points `𝖯¹` at `𝖯 = ∅` are the points of `T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n`. -/
theorem mem_gaugePoints_empty_iff {hk : n < C.k} {y : (C.cells (n + 1) hk).Idx} :
    y ∈ ℓ.gaugePoints hk ∅ ↔ (C.cells (n + 1) hk).centre y ∈ ℓ.gaugeRegion n hk := by
  rw [mem_gaugePoints_empty, gaugeRegion, ZpAt_self]

/-- The region `𝕋 \ Z'^{∼5}_j` is a union of cells of `T^{(j+1)}`. -/
theorem isUnion_gaugeRegion (j : ℕ) (hj : j < C.k) :
    (C.cells (j + 1) hj).IsUnion (ℓ.gaugeRegion j hj) :=
  (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hj)

/-- The region `𝕋 \ Z'^{∼5}_j` depends on `Λ_j` only. -/
theorem gaugeRegion_congr {n' : ℕ} {ℓ' : Label C n'} {j : ℕ} (hj : j < C.k)
    (h : ℓ.Λ j = ℓ'.Λ j) : ℓ.gaugeRegion j hj = ℓ'.gaugeRegion j hj := by
  simp only [gaugeRegion, ZpAt, largeCubes, Z, h]

/-- `Z_j` lies in `Z'_j`. -/
theorem Z_subset_unionSites_ZpAt {j : ℕ} (hjn : j ≤ n) (hj : j < C.k) :
    ℓ.Z j ⊆ (C.r (j + 1) hj).unionSites (ℓ.ZpAt j hj) := by
  rw [← (ℓ.isUnion_Z hjn).unionSites_inner]
  exact unionSites_subset_meet (C.pi_side_dvd_r_succ hj) _

/-- The neighbourhood of `Z_j` of radius `a_j` does not meet `𝕋 \ Z'^{∼5}_j`. -/
theorem notMem_gaugeRegion_of_mem_siteNbhd {j : ℕ} (hjn : j ≤ n) (hj : j < C.k)
    {x : Site C.size} (hx : x ∈ siteNbhd (ℓ.Z j) (C.L ^ j)) : x ∉ ℓ.gaugeRegion j hj := by
  rw [mem_gaugeRegion, not_not]
  refine enlargeIter_mono_left (by omega) _ (cubeOf_mem_enlargeIter_of_mem_siteNbhd (r := 1) ?_
    (siteNbhd_mono (ℓ.Z_subset_unionSites_ZpAt hjn hj) le_rfl hx))
  rw [mul_one]
  exact C.pow_le_r_side j.le_succ hj

/-- **`Ω_{j+1} ⊆ 𝕋 \ Z'^{∼5}_j` for a separated label** (Core, the paragraphs after `def:label`):
`Ω_{j+1}` lies at the distance `8 M R_{j+1} a_{j+1}` from `Z_j`. -/
theorem Separated.Ω_succ_subset_gaugeRegion (h : ℓ.Separated) {j : ℕ} (hjn : j < n) :
    ℓ.Ω (j + 1) ⊆ ℓ.gaugeRegion j (hjn.trans_le ℓ.ord_le) := by
  have hj := hjn.trans_le ℓ.ord_le
  intro x hx
  rw [mem_gaugeRegion]
  intro hmem
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 hmem
  obtain ⟨q, rfl, d, hd, hdq⟩ := mem_meet.1 hc
  have hz : (C.pi j hj.le).centre d ∈ ℓ.Z j :=
    ℓ.mem_largeCubes.1 hd (CubeGrid.centre_mem_sites d)
  rcases j.eq_zero_or_pos with rfl | hj1
  · simp at hz
  have hdvd := C.pi_side_dvd_r_succ hj
  have hnear : Near 6 ((C.r (j + 1) hj).cubeOf x)
      ((C.r (j + 1) hj).cubeOf ((C.pi j hj.le).centre d)) := by
    rw [CubeGrid.cubeOf_centre_eq_parent hdvd]
    exact ((Near.parent hdvd hdq).trans hcx).symm.mono (by omega)
  have h₁ := near_cubeOf_iff_dinf_centre_le.1 hnear
  have h₂ := mem_siteBox.1 (sites_subset_siteBox _
    (mem_sites_cubeOf (g := C.r (j + 1) hj) ((C.pi j hj.le).centre d)))
  have h₃ := dinf_triangle x ((C.r (j + 1) hj).centre
    ((C.r (j + 1) hj).cubeOf ((C.pi j hj.le).centre d))) ((C.pi j hj.le).centre d)
  rw [dinf_comm] at h₂
  have h₄ := h j hj1 hjn x hx _ hz
  have hs := (C.r (j + 1) hj).side_pos
  have e : 8 * C.M * C.R (j + 1) * C.L ^ (j + 1) = 8 * (C.r (j + 1) hj).side := by
    rw [C.r_side hj, ← mul_assoc, ← mul_assoc]
  omega

/-! ### The group of a label -/

variable (ℓ) in
/-- **The group `𝒢(ℓ)` of the gauge transformations of a label** (see the module docstring): the
`w : T^{(0)} → G` which (a) for `j < n` are constant on the blocks of the points of `T^{(j+1)}` in
`𝕋 \ Z'^{∼5}_j`, and (b) are `id` within `a_m` of the relic regions `(Y, m)`.  It contains the
transformations `ũ` of the proof of `lem:step-term` (`blockConst_mem_gaugeGroup`) and those of
`lem:stage-invariance` (`IsSmallOld.stageBlockGauge_mem_gaugeGroup`). -/
def gaugeGroup (G : GaugeGroup N) : Subgroup (Site C.size → G.carrier) where
  carrier := {w | (∀ (j : ℕ) (hj : j < n), ∀ x ∈ ℓ.gaugeRegion j (hj.trans_le ℓ.ord_le),
      w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
        ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = w x) ∧
    ∀ r ∈ ℓ.relics, ∀ x ∈ siteNbhd r.2 (C.L ^ r.1), w x = 1}
  mul_mem' {v w} hv hw := ⟨fun j hj x hx ↦ by simp only [Pi.mul_apply, hv.1 j hj x hx,
    hw.1 j hj x hx], fun r hr x hx ↦ by simp only [Pi.mul_apply, hv.2 r hr x hx, hw.2 r hr x hx,
    mul_one]⟩
  one_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  inv_mem' {w} hw := ⟨fun j hj x hx ↦ by simp only [Pi.inv_apply, hw.1 j hj x hx],
    fun r hr x hx ↦ by simp only [Pi.inv_apply, hw.2 r hr x hx, inv_one]⟩

variable {G : GaugeGroup N} {w : Site C.size → G.carrier}

/-- **The two conditions of the group `𝒢(ℓ)`**: (a) `w` is constant on the blocks of the points of
`T^{(j+1)}` in `𝕋 \ Z'^{∼5}_j`, `j < n`, and (b) `w = id` within `a_m` of the relic regions
`(Y, m)`. -/
theorem mem_gaugeGroup : w ∈ ℓ.gaugeGroup G ↔
    (∀ (j : ℕ) (hj : j < n), ∀ x ∈ ℓ.gaugeRegion j (hj.trans_le ℓ.ord_le),
      w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
        ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = w x) ∧
    ∀ r ∈ ℓ.relics, ∀ x ∈ siteNbhd r.2 (C.L ^ r.1), w x = 1 :=
  Iff.rfl

/-- (a) `w ∈ 𝒢(ℓ)` is constant on the blocks of the points of `T^{(j+1)}` in `𝕋 \ Z'^{∼5}_j`. -/
theorem apply_centre_cubeOf_of_mem_gaugeGroup (hw : w ∈ ℓ.gaugeGroup G) {j : ℕ} (hj : j < n)
    {x : Site C.size} (hx : x ∈ ℓ.gaugeRegion j (hj.trans_le ℓ.ord_le)) :
    w ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
      ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = w x :=
  (mem_gaugeGroup.1 hw).1 j hj x hx

/-- (b) `w ∈ 𝒢(ℓ)` is `id` within `a_m` of a relic region `(Y, m)`. -/
theorem apply_eq_one_of_mem_gaugeGroup (hw : w ∈ ℓ.gaugeGroup G) {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.relics) {x : Site C.size} (hx : x ∈ siteNbhd r.2 (C.L ^ r.1)) : w x = 1 :=
  (mem_gaugeGroup.1 hw).2 r hr x hx

/-- **At the order `0` every gauge transformation belongs to the group.** -/
@[simp]
theorem gaugeGroup_of_ord_zero (ℓ : Label C 0) (G : GaugeGroup N) : ℓ.gaugeGroup G = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_gaugeGroup.2 ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), by simp⟩

/-- **`w ∈ 𝒢(ℓ)` is constant on the blocks of the points of `T^{(j)}`, `1 ≤ j ≤ n`, in `Ω_j`**, for
a separated label: on every block on which the background is determined (Core, the proof of
`lem:step-term`: "it is constant on the blocks of the points of the determining set"). -/
theorem gaugeGroup_apply_centre_of_Ω (h : ℓ.Separated) (hw : w ∈ ℓ.gaugeGroup G) {j : ℕ}
    (hjn : j < n) {x : Site C.size} (hx : x ∈ ℓ.Ω (j + 1)) :
    w ((C.cells (j + 1) (hjn.trans_le ℓ.ord_le)).centre
      ((C.cells (j + 1) (hjn.trans_le ℓ.ord_le)).cubeOf x)) = w x :=
  apply_centre_cubeOf_of_mem_gaugeGroup hw hjn (h.Ω_succ_subset_gaugeRegion hjn hx)

/-! ### The group of the label of a step -/

section Step

variable {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **The group of the label of a step** (Core, `def:step-regions`): a step keeps the regions `Λ_j`,
`j ≤ n`, and the relic regions, and adds the condition at the points of `T^{(n+1)}` where it can fix
the gauge. -/
theorem mem_gaugeGroup_step_iff : w ∈ (ℓ.step σ hLR).gaugeGroup G ↔ w ∈ ℓ.gaugeGroup G ∧
    ∀ x ∈ ℓ.gaugeRegion n hk,
      w ((C.cells (n + 1) hk).centre ((C.cells (n + 1) hk).cubeOf x)) = w x := by
  have hreg (j : ℕ) (hj : j < n + 1) (hjk : j < C.k) :
      (ℓ.step σ hLR).gaugeRegion j hjk = ℓ.gaugeRegion j hjk :=
    gaugeRegion_congr hjk (step_Λ_of_ne σ hLR (by omega))
  simp only [mem_gaugeGroup]
  refine ⟨fun h ↦ ⟨⟨fun j hj x hx ↦ ?_, h.2⟩, fun x hx ↦ ?_⟩, fun h ↦ ⟨fun j hj x hx ↦ ?_, h.1.2⟩⟩
  · exact h.1 j (hj.trans n.lt_succ_self) x (by rwa [hreg j (by omega)])
  · exact h.1 n n.lt_succ_self x (by rwa [hreg n n.lt_succ_self])
  · rw [hreg j hj] at hx
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
    exacts [h.1.1 j hj' x hx, h.2 x hx]

/-- **The group does not grow in a step**: `𝒢(ℓ') ⊆ 𝒢(ℓ)`. -/
theorem gaugeGroup_step_le : (ℓ.step σ hLR).gaugeGroup G ≤ ℓ.gaugeGroup G :=
  fun _ hw ↦ ((mem_gaugeGroup_step_iff σ hLR).1 hw).1

end Step

/-! ### The transformations of the gauge fixing of a step -/

section StepGauge

variable {hk : n < C.k} {u : Site (C.cellNum n) → G.carrier}

/-- **`ũ` is `id` on `Z'^{∼5}_n`** (Core, the proof of `lem:step-term`), for a gauge transformation
`u` of `T^{(n)}` which is `id` outside the blocks of the points of `T^{(n+1)}` in
`𝕋 \ Z'^{∼5}_n`. -/
theorem blockConst_eq_one_of_notMem_gaugeRegion
    (hu : ∀ z ∉ C.offCentrePoints n hk (ℓ.gaugePoints hk ∅), u z = 1) {x : Site C.size}
    (hx : x ∉ ℓ.gaugeRegion n hk) : (C.cells n hk.le).blockConst u x = 1 := by
  refine hu _ fun hz ↦ hx ?_
  have hy := (Scales.mem_offCentrePoints.1 hz).1
  rw [CubeGrid.parent_cubeOf (Scales.cells_side_dvd_cells (by omega) hk n.le_succ),
    mem_gaugePoints_empty_iff] at hy
  exact ((isUnion_gaugeRegion n hk).mem_iff_centre x).2 hy

/-- **The transformations `ũ` of the gauge fixing of a step belong to `𝒢(ℓ)`** (Core, the proof of
`lem:step-term`): `ũ`, equal to `u(z)` on the block `B^n(z)`, is constant on the blocks of all the
scales `j ≤ n`, and `id` near `Z_n`, which contains the relic regions. -/
theorem blockConst_mem_gaugeGroup
    (hu : ∀ z ∉ C.offCentrePoints n hk (ℓ.gaugePoints hk ∅), u z = 1) :
    (C.cells n hk.le).blockConst u ∈ ℓ.gaugeGroup G := by
  refine mem_gaugeGroup.2 ⟨fun j hj x _ ↦ ?_, fun r hr x hx ↦ ?_⟩
  · simp only [CubeGrid.blockConst]
    rw [Scales.cubeOf_centre_cubeOf (hj.trans_le ℓ.ord_le) hk.le hj]
  · refine blockConst_eq_one_of_notMem_gaugeRegion hu
      (notMem_gaugeRegion_of_mem_siteNbhd le_rfl hk (siteNbhd_mono (fun y hy ↦ ?_)
        (Nat.pow_le_pow_right C.L_pos (ℓ.relic_scale r hr).2) hx))
    exact ℓ.Z_mono (ℓ.relic_scale r hr).2 (ℓ.relic_subset_Z hr hy)

end StepGauge

/-! ### The transformations of the stages of the operation -/

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
include hX

/-- `W_j^{∼5}`, `h ≤ j ≤ i`, does not meet `𝕋 \ Z'^{∼5}_i` (Core, `lem:preparatory-geometry`(iii)):
it is part of `Z'^{∼5}_j`, and of `Z_{j+1} ⊆ Z_i` for `i > j`. -/
theorem notMem_gaugeRegion_of_mem_oldNbhd {i j : ℕ} (hhj : P.oldOrder n ≤ j) (hji : j ≤ i)
    (hi : i < n) {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X j 5) :
    x ∉ ℓ.gaugeRegion i (hi.trans_le ℓ.ord_le) := by
  rcases hji.eq_or_lt with rfl | hlt
  · rw [oldNbhd_of_lt hi, mem_unionSites] at hx
    rw [mem_gaugeRegion, not_not]
    exact enlargeIter_mono (meet_mono inter_subset_left) _ hx
  · have hZ : x ∈ ℓ.Z (j + 1) := by
      have h := oldNbhd_mono (show 5 ≤ 10 by norm_num) hx
      rw [← hX.Z_inter j hhj (hlt.trans hi)] at h
      exact (mem_inter.1 h).1
    exact notMem_gaugeRegion_of_mem_siteNbhd hi.le _ (subset_siteNbhd _ _ (ℓ.Z_mono hlt hZ))

/-- **A relic region within `a_m` of a point of a small and old component `X` lies in `X`**: it is
connected and lies in `Z_n`, and `X` is farther than `a_n` from the rest of `Z_n`. -/
theorem relic_subset_unionSites_of_mem_siteNbhd {r : ℕ × Finset (Site C.size)}
    (hr : r ∈ ℓ.relics) {x : Site C.size} (hx : x ∈ siteNbhd r.2 (C.L ^ r.1))
    (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) : r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have hrn := (ℓ.relic_scale r hr).2
  have hrZ : r.2 ⊆ ℓ.Z n := (ℓ.relic_subset_Z hr).trans (ℓ.Z_mono hrn)
  have hsep := hX.distGE_Z_sdiff
  have h1 := (C.pow_le_r_side le_rfl ℓ.ord_le).trans_eq (CubeSystem.r_side _)
  have hL := Nat.pow_le_pow_right C.L_pos hrn
  have h0 : 0 < C.L ^ n := pow_pos C.L_pos n
  refine ((ℓ.relic_box r hr).isDinfPreconnected.subset_or_disjoint_of_distGE hrZ
    (hsep.mono (by omega) Subset.rfl Subset.rfl)).resolve_right fun hdis ↦ ?_
  have := hsep x hxX y (mem_sdiff.2 ⟨hrZ hy, disjoint_left.1 hdis hy⟩)
  omega

/-- **The points within `a_m` of a relic region `(Y, m)`, `m ≤ h`, in a small and old component lie
in `W_h^{∼1}`** (`lem:preparatory-geometry`): `Y ⊆ Z_h ∩ X ⊆ W_h`, and the layer of cubes of
`𝗋_{h+1}` about `W_h` is wider than `a_h`. -/
theorem siteNbhd_relic_subset_oldNbhd {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
    (hrX : r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X) (hrh : r.1 ≤ P.oldOrder n) :
    siteNbhd r.2 (C.L ^ r.1) ⊆ ℓ.oldNbhd X (P.oldOrder n) 1 := fun x hx ↦ by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
  have hhn := hX.oldOrder_lt
  have hyW : y ∈ ℓ.oldNbhd X (P.oldOrder n) 0 :=
    inter_Z_subset_oldNbhd hhn 0 (mem_inter.2 ⟨ℓ.Z_mono hrh (ℓ.relic_subset_Z hr hy), hrX hy⟩)
  by_contra h
  have h1 := distGE_oldNbhd (ℓ := ℓ) (X := X) hhn 0 1 y hyW x (mem_compl.2 (by simpa using h))
  have h2 : C.L ^ (P.oldOrder n + 1) ≤
      C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) :=
    (C.pow_le_r_side le_rfl (hhn.trans_le ℓ.ord_le)).trans_eq (CubeSystem.r_side _)
  have hL := Nat.pow_le_pow_right C.L_pos (hrh.trans (Nat.le_add_right _ 1))
  have h0 : 0 < C.L ^ (P.oldOrder n + 1) := pow_pos C.L_pos _
  rw [dinf_comm] at hxy
  omega

/-- **The transformations `ũ` of the stages of a small and old component belong to `𝒢(ℓ)`** (Core,
the proof of `lem:stage-invariance`), if the relic regions in the component have scales at most `h`
(`def:treated-components`(iv)): `ũ` is constant on the blocks of the scales `i ≤ j`; the blocks
where it is not `id` lie in `W_j^{∼5}`, which the steps `i + 1 > j` do not reach
(`lem:preparatory-geometry`(iii)), and in `D_j`, away from the relic regions. -/
theorem stageBlockGauge_mem_gaugeGroup
    (hr : ∀ r ∈ ℓ.relics, r.2 ⊆ (C.pi n ℓ.ord_le).unionSites X → r.1 ≤ P.oldOrder n)
    {j : ℕ} {hj : j < n} (u : ℓ.stageGaugeSites P X j hj → G.carrier) :
    ℓ.stageBlockGauge P X j hj u ∈ ℓ.gaugeGroup G := by
  rcases lt_or_ge j (P.oldOrder n) with hjh | hjh
  · rw [show ℓ.stageBlockGauge P X j hj u = 1 from
      funext (stageBlockGauge_eq_one_of_lt_oldOrder hjh u)]
    exact one_mem _
  refine mem_gaugeGroup.2 ⟨fun i hi x hx ↦ ?_, fun r hrel x hx ↦ ?_⟩
  · rcases lt_or_ge i j with hij | hij
    · exact stageBlockGauge_centre_cubeOf _ hij u x
    · have h1 (y) (hy : y ∈ ℓ.gaugeRegion i (hi.trans_le ℓ.ord_le)) :
          ℓ.stageBlockGauge P X j hj u y = 1 :=
        stageBlockGauge_eq_one_of_notMem_oldNbhd u fun h ↦
          hX.notMem_gaugeRegion_of_mem_oldNbhd hjh hij hi h hy
      rw [h1 x hx, h1 _ (((isUnion_gaugeRegion i _).mem_iff_centre x).1 hx)]
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  swap
  · exact hX.stageBlockGauge_eq_one_of_notMem_unionSites u hxX
  have hrX := hX.relic_subset_unionSites_of_mem_siteNbhd hrel hx hxX
  have hhn := hX.oldOrder_lt
  have hxW := hX.siteNbhd_relic_subset_oldNbhd hrel hrX (hr r hrel hrX) hx
  refine stageBlockGauge_eq_one_of_notMem_of_isUnion
    (((hX.isUnion_reducedΩ (hj.trans_le ℓ.ord_le)).of_dvd (C.cells_side_dvd_pi _)).inter
      (hX.isUnion_r.of_dvd ((Scales.cells_side_dvd_cells (hj.trans_le ℓ.ord_le) ℓ.ord_le hj).trans
        (C.cells_side_dvd_r _))))
    (fun z hz ↦ ?_) u fun h ↦ ?_
  · obtain ⟨h1, h2⟩ := mem_inter.1 (mem_inter.1 hz).1
    exact mem_inter.2 ⟨(mem_sdiff.1 h2).1, h1⟩
  · refine (mem_reducedΩ_iff_of_mem_unionSites (by omega) hxX).1 (mem_inter.1 h).1 ?_
    exact hX.reducedRegion_mono (by omega) (by omega)
      (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl
        hX.isActive.oldOrder_lt_baseOrder.le hxW)

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
