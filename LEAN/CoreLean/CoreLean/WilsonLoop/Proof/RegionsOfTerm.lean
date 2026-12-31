module

public import CoreLean.WilsonLoop.Core.StepRegionDistance
public import CoreLean.WilsonLoop.Proof.DeviationQuantity

/-!
# The regions of a term and the collar — [WL] `lem:regions`

A labelled term has the domains `Ω₁ ⊃ Λ₁ ⊃ Ω₂ ⊃ ⋯` of its steps and the large-field regions
`Z_j = Λ_jᶜ`.  The step `m → m + 1` integrates a field on the bonds of `Ω_{m+1}`.  This file
collects the distances ([WL] `sec:regions`) which keep that field away from the large-field regions
of the earlier steps, and from the insertions made in a neighbourhood of them, the *collar*.

## Main definitions

* `CoreLean.WilsonLoop.collarWidth`: the number `𝗇 = max{6, 2𝗊}` of a step of the range `𝗊`.
* `CoreLean.WilsonLoop.Label.collar`: the cubes of `π_j` of the collar `Coll_j`, those at the
  distance at most `𝗇_j M` from `Λ_jᶜ` in the units of the scale `j`.

## Main statements

For a separated label (`Label.Separated`) of the order `n`:

* `CoreLean.WilsonLoop.Label.Λ_succ_subset_Ω_succ_subset_Λ`: `lem:regions`(i), for every label.
* `CoreLean.WilsonLoop.Label.Separated.mem_compl_Ω_succ_of_dinf_le`: `lem:regions`(ii).
* `CoreLean.WilsonLoop.Label.Separated.distGE_collar_Ω_succ`,
  `CoreLean.WilsonLoop.Label.Separated.collar_subset_compl_Ω_succ`: `lem:regions`(iii), the collar
  `Coll_j` lies outside `Ω_{m+1}`, at the distance `7 L M R_{m+1}` in the units of the scale `m`,
  for `j ≤ m < n`.

## Implementation notes

* **The order.**  The term of `ϱ_{k+1}` of [WL] has a label of the order `n = k + 1`; the step
  called `n` in `lem:regions`(iii), `j ≤ n ≤ k`, is `m` here, `j ≤ m < n`.
* **The hypothesis.**  [WL] reads (ii) from Core `def:step-regions`.  Here it is the property
  `Label.Separated`, which the steps and the operations keep (Core, `lem:labels-separated`) and
  which every label of a run has
  (`ParameterConstants.TubeSetting.isSpaced_label_historyDensity`,
  `ParameterConstants.TubeSetting.isSpaced_label_numeratorDensity`).
* **Distances** are in units of the fine spacing: a distance `D` in the units of the scale `j` is
  `D L^j`, so that `8 L M R_{j+1}` is `8 M R_{j+1} L^{j+1}`.  Two different fine sites `x`, `y`
  stand for closed cells at the distance `dinf x y - 1` (`DistGE`).  So a distance less than `D` is
  `dinf x y ≤ D`, and a distance at most `D` is `dinf x y ≤ D + 1`.
* **The collars.**  `Label.collar` measures distances of closed cubes, so it contains the cubes
  separated from `Λ_jᶜ` by at most `𝗇_j` cubes.  It contains the `2𝗊_j` layers of cubes about
  `Λ_jᶜ` (`collarCubes`) of the marks `eq:marks` and of the set `𝒩_j` of `sec:new-region`.
* **The range** enters as a number `𝗊 ≤ ⌊R_j/8⌋ + 1` (`cubeRange`); `stepRange_le_cubeRange` gives
  this for `𝗊_j = ⌈(r_m + R_K + 1)/M⌉` (`stepRange`).
* **The size of `L R_{m+1}`.**  (iii) takes `10 ≤ L R_{m+1}`, which [WL] uses in its proof, as a
  hypothesis; `28 ≤ L`, which a run carries, implies it (`CubeSystem.lt_L_mul_R_of_le_L`).

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:regions`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:label`, `def:step-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks CubeGrid

/-- **The width of the collar** `𝗇 = max{6, 2𝗊}` of a step of the range `𝗊`, in cubes
([WL] `lem:regions`(iii)). -/
def collarWidth (q : ℕ) : ℕ := max 6 (2 * q)

/-- The collar has at least the `2𝗊` layers of the marks ([WL] `eq:marks`): `2𝗊 ≤ 𝗇`. -/
theorem two_mul_le_collarWidth (q : ℕ) : 2 * q ≤ collarWidth q := le_max_right _ _

/-- `4 (𝗇 + 1) ≤ R + 28` for a range `𝗊 ≤ ⌊R/8⌋ + 1` ([WL], the proof of `lem:regions`(iii):
`𝗇_j + 1 ≤ R_j/4 + 7`). -/
theorem four_mul_collarWidth_succ_le {q R : ℕ} (hq : q ≤ cubeRange R) :
    4 * (collarWidth q + 1) ≤ R + 28 := by
  unfold cubeRange at hq
  unfold collarWidth
  omega

namespace CubeGrid

/-- **The reach of the cubes which meet a neighbourhood**: the cubes of side `s` which meet the
`r`-neighbourhood of a set `Z` lie within the distance `r + (s - 1)` of `Z`.  Its home is next to
`CubeGrid.meeting` (`Core/SiteNeighbourhood.lean`); it is here to spare the dependents of that
file a rebuild. -/
theorem unionSites_meeting_siteNbhd_subset {n : ℕ} [NeZero n] (g : CubeGrid n)
    (Z : Finset (Site n)) (r : ℕ) :
    g.unionSites (g.meeting (siteNbhd Z r)) ⊆ siteNbhd Z (r + (g.side - 1)) := fun x hx ↦ by
  obtain ⟨y, hy, hyx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
  have hxy := dinf_le_side_sub_one hyx.symm
  exact mem_siteNbhd.2 ⟨z, hz, (dinf_triangle x y z).trans (by omega)⟩

end CubeGrid

namespace CubeSystem

variable {C : CubeSystem} {j m q : ℕ}

/-- **The width of the collar in the units of a later step** ([WL], the proof of
`lem:regions`(iii)): `(𝗇_j + 1) L^{-(m-j)} ≤ L R_{m+1}` for `j ≤ m`, by `R_j L^{-(m-j)} ≤ L R_{m+1}`
and `10 ≤ L R_{m+1}`. -/
theorem collarWidth_succ_mul_le (hjm : j ≤ m)
    (hm : m + 1 ≤ C.k) (hq : q ≤ cubeRange (C.R j)) (hLR : 10 ≤ C.L * C.R (m + 1)) :
    (collarWidth q + 1) * (C.M * C.L ^ j) ≤ C.M * C.R (m + 1) * C.L ^ (m + 1) := by
  have h₁ : C.M * C.R j * C.L ^ j ≤ C.M * C.R (m + 1) * C.L ^ (m + 1) :=
    C.M_mul_R_mul_pow_le (hjm.trans m.le_succ) hm
  have h₂ : 10 * (C.M * C.L ^ j) ≤ C.M * C.R (m + 1) * C.L ^ (m + 1) :=
    calc 10 * (C.M * C.L ^ j) ≤ C.L * C.R (m + 1) * (C.M * C.L ^ m) :=
          Nat.mul_le_mul hLR (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hjm))
      _ = C.M * C.R (m + 1) * C.L ^ (m + 1) := by ring
  have h₃ := Nat.mul_le_mul_right (C.M * C.L ^ j) (four_mul_collarWidth_succ_le hq)
  linarith [Nat.zero_le (C.M * C.L ^ j)]

end CubeSystem

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {j m q : ℕ}

/-! ### The regions of the steps -/

variable (ℓ) in
/-- **[WL] `lem:regions`(i)**: `Λ_{j+1} ⊂ Ω_{j+1} ⊂ Λ_j`. -/
theorem Λ_succ_subset_Ω_succ_subset_Λ (j : ℕ) : ℓ.Λ (j + 1) ⊆ ℓ.Ω (j + 1) ∧ ℓ.Ω (j + 1) ⊆ ℓ.Λ j :=
  ⟨ℓ.Λ_subset_Ω _, ℓ.Ω_succ_subset_Λ j⟩

/-- **The domain `Ω_{m+1}` is far from the large-field regions of all the earlier steps** `j ≤ m`:
at the distance `8 L M R_{m+1}` in the units of the scale `m`, since these regions increase.  The
scale `j = 0`, where the region is empty, is allowed. -/
theorem Separated.distGE_Ω_succ_Z (h : ℓ.Separated) (hjm : j ≤ m) (hm : m < n) :
    DistGE (8 * (C.M * C.R (m + 1) * C.L ^ (m + 1))) (ℓ.Ω (m + 1)) (ℓ.Z j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [Nat.le_zero.1 hjm, Z_zero]
    exact distGE_empty_right _ _
  · exact (h m hm1 hm).mono (by simp only [mul_assoc, le_refl]) Subset.rfl (ℓ.Z_mono hjm)

/-- **[WL] `lem:regions`(ii)**: a site at a distance less than `8 L M R_{j+1}` from `Λ_jᶜ`, in the
units of the scale `j`, lies outside `Ω_{j+1}`. -/
theorem Separated.mem_compl_Ω_succ_of_dinf_le (h : ℓ.Separated) (hj : j < n) {x z : Site C.size}
    (hz : z ∈ (ℓ.Λ j)ᶜ) (hxz : dinf x z ≤ 8 * (C.M * C.R (j + 1) * C.L ^ (j + 1))) :
    x ∈ (ℓ.Ω (j + 1))ᶜ :=
  mem_compl.2 <| (h.distGE_Ω_succ_Z le_rfl hj).notMem_of_dinf_le hz
    (fun hzΩ ↦ mem_compl.1 hz (ℓ.Ω_succ_subset_Λ j hzΩ)) hxz

/-! ### The collar -/

variable (ℓ) in
/-- **The collar `Coll_j`** ([WL] `lem:regions`(iii)) of the step to `j` with the range `𝗊`: the
cubes of `π_j` whose distance from `Λ_jᶜ` is at most `𝗇 M` in the units of the scale `j`, with
`𝗇 = max{6, 2𝗊}`, the cubes of `Λ_jᶜ` included.  The collar of the marks, `collarCubes`,
has the radius `w · side`; the `+ 1` here is that of the distance of closed cubes
(`collarCubes_subset_collar`). -/
def collar (j : ℕ) (hj : j ≤ n) (q : ℕ) : Finset (C.pi j (hj.trans ℓ.ord_le)).Idx :=
  (C.pi j (hj.trans ℓ.ord_le)).meeting
    (siteNbhd (ℓ.Z j) (collarWidth q * (C.pi j (hj.trans ℓ.ord_le)).side + 1))

theorem mem_collar {hj : j ≤ n} {c : (C.pi j (hj.trans ℓ.ord_le)).Idx} :
    c ∈ ℓ.collar j hj q ↔ ∃ x ∈ (C.pi j (hj.trans ℓ.ord_le)).sites c, ∃ z ∈ (ℓ.Λ j)ᶜ,
      dinf x z ≤ collarWidth q * (C.pi j (hj.trans ℓ.ord_le)).side + 1 := by
  simp only [collar, mem_meeting, not_disjoint_iff, mem_siteNbhd, Z]

/-- The collar contains the `2𝗊` layers of cubes about `Λ_jᶜ` of the marks ([WL] `eq:marks`). -/
theorem collarCubes_subset_collar (hj : j ≤ n) :
    collarCubes (C.pi j (hj.trans ℓ.ord_le)) (ℓ.Z j) (2 * q) ⊆ ℓ.collar j hj q :=
  meeting_mono (siteNbhd_mono Subset.rfl
    ((Nat.mul_le_mul_right _ (two_mul_le_collarWidth q)).trans (Nat.le_succ _)))

/-- The collar contains the large-field region `Λ_jᶜ`. -/
theorem compl_Λ_subset_collar (hj : j ≤ n) :
    (ℓ.Λ j)ᶜ ⊆ (C.pi j (hj.trans ℓ.ord_le)).unionSites (ℓ.collar j hj q) :=
  (subset_siteNbhd _ _).trans (subset_unionSites_meeting _)

/-- **The sites of the collar are at a distance of at most `(𝗇 + 1) M` from `Λ_jᶜ`**, in the units
of the scale `j` ([WL], the proof of `lem:regions`(iii)). -/
theorem collar_subset_siteNbhd (hj : j ≤ n) :
    (C.pi j (hj.trans ℓ.ord_le)).unionSites (ℓ.collar j hj q) ⊆
      siteNbhd (ℓ.Z j) ((collarWidth q + 1) * (C.M * C.L ^ j)) := by
  refine (unionSites_meeting_siteNbhd_subset _ _ _).trans (siteNbhd_mono Subset.rfl ?_)
  have hpos := (C.pi j (hj.trans ℓ.ord_le)).side_pos
  rw [← C.pi_side (hj.trans ℓ.ord_le), add_one_mul]
  omega

/-- **[WL] `lem:regions`(iii), the distance**: for `j ≤ m < n` the collar `Coll_j` is at a distance
of at least `7 L M R_{m+1}` from `Ω_{m+1}`, in the units of the scale `m`, for every range
`𝗊 ≤ ⌊R_j/8⌋ + 1` (`stepRange_le_cubeRange`). -/
theorem Separated.distGE_collar_Ω_succ (h : ℓ.Separated) (hjm : j ≤ m) (hm : m < n)
    (hq : q ≤ cubeRange (C.R j)) (hLR : 10 ≤ C.L * C.R (m + 1)) :
    DistGE (7 * (C.M * C.R (m + 1) * C.L ^ (m + 1)))
      ((C.pi j ((hjm.trans hm.le).trans ℓ.ord_le)).unionSites (ℓ.collar j (hjm.trans hm.le) q))
      (ℓ.Ω (m + 1)) := by
  have hw := C.collarWidth_succ_mul_le hjm (hm.trans_le ℓ.ord_le) hq hLR
  have hZ : DistGE (7 * (C.M * C.R (m + 1) * C.L ^ (m + 1)) +
      (collarWidth q + 1) * (C.M * C.L ^ j)) (ℓ.Z j) (ℓ.Ω (m + 1)) :=
    (h.distGE_Ω_succ_Z hjm hm).symm.mono (by omega) Subset.rfl Subset.rfl
  exact hZ.siteNbhd.mono le_rfl (collar_subset_siteNbhd _) Subset.rfl

/-- **[WL] `lem:regions`(iii), the inclusion**: for `j ≤ m < n` the collar `Coll_j` lies in
`Ω_{m+1}ᶜ`. -/
theorem Separated.collar_subset_compl_Ω_succ (h : ℓ.Separated) (hjm : j ≤ m) (hm : m < n)
    (hq : q ≤ cubeRange (C.R j)) (hLR : 10 ≤ C.L * C.R (m + 1)) :
    (C.pi j ((hjm.trans hm.le).trans ℓ.ord_le)).unionSites (ℓ.collar j (hjm.trans hm.le) q) ⊆
      (ℓ.Ω (m + 1))ᶜ :=
  subset_compl_iff_disjoint_right.2 <| (h.distGE_collar_Ω_succ hjm hm hq hLR).disjoint
    (by have := C.one_le_M_mul_R_mul_pow (m + 1); omega)

end Label

end WilsonLoop

end CoreLean
