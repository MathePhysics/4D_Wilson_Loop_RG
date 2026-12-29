module

public import CoreLean.WilsonLoop.Core.EnlargeSites
public import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The region of the boundary field of a step — `def:boundary-field`(i), `prop:boundary-change`(i)

The boundary field of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`(i)) is formed with the minimal configuration on the region
`𝖸 = cl(Λ_n \ Λ_{n+1})`, between the new region `Λ_{n+1}` of small fluctuation fields and the
region `Z_n = Λ_nᶜ` of large fields.  At the orders `n ≥ 1` this region lies in `Ω₁`, where the data
are regular.  At the order `n = 0` it is `𝕋 \ Λ₁`, and the field `V₀` need not be regular there: the
tests of the first step run over the cubes of `Ω₁^{∼2}`, and `lem:old-tests`(i) gives from them the
regularity of `V₀` on `Ω₁^∼`.  This file forms the region with the
part of `Λ_n` in `Ω₁^∼`, for the cubes of `𝗋₁`:

`𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}`.

For `n ≥ 1` this is the region of the Core, as `Λ_n ⊆ Ω₁` (`Label.boundaryRegion_of_one_le`).  For
`n = 0` it is `Ω₁^∼ \ Λ₁`, which lies in every set that contains `Ω₁^∼`.  The proofs of
`lem:boundary-covariance`(i) and of `prop:boundary-change`(i), (iii) read two facts on the
complement of `𝖸`: `Λ_{n+1}` is two cubes of `𝗋_{n+1}` from `Ω_{n+1}ᶜ`, and the rest of the
complement is far from `Ω_{n+1}`.  The rest is `Z_n`, at eight cubes, and the complement of
`Ω₁^∼`, which for `n = 0` is at the distance of one cube
(`Label.distGE_step_Ω_succ_compl_boundaryHull`); one cube is enough for all the uses.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.enlargeROne`: `X^∼` with the cubes of `𝗋₁`, for a set of sites.
* `CoreLean.WilsonLoop.Label.boundaryRegion`: `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}`.
* `CoreLean.WilsonLoop.Label.boundaryHull`: `Λ_n ∩ Ω₁^∼` for a region `Ω_{n+1}` of a step from the
  order `n`: the set in which `𝖸` lies for every choice of the step with this region.

## Main statements

* `CoreLean.WilsonLoop.Label.boundaryRegion_of_one_le`: `𝖸 = Λ_n \ Λ_{n+1}` for `n ≥ 1`.
* `CoreLean.WilsonLoop.Label.boundaryHull_of_one_le`, `Label.boundaryHull_zero`: `Λ_n ∩ Ω₁^∼` is
  `Λ_n` for `n ≥ 1` and `Ω₁^∼` for `n = 0`.
* `CoreLean.WilsonLoop.Label.boundaryRegion_step`: for the label formed by a step, `𝖸` is
  `boundaryHull` without `Λ_{n+1}`.
* `CoreLean.WilsonLoop.Label.boundaryHull_subset_iff`: a set which contains `Ω^∼_{n+1}` contains
  `boundaryHull` iff it contains `Λ_n` or `n = 0`; `Label.boundaryRegion_step_subset_iff`: it is
  the same to contain `𝖸`.
* `CoreLean.WilsonLoop.Label.distGE_step_Ω_succ_compl_boundaryHull`,
  `Label.distGE_step_Ω_succ_compl_boundaryRegion_sdiff`: `Ω_{n+1}` is a cube of `𝗋_{n+1}` from the
  complement of `Λ_n ∩ Ω₁^∼`, and so from the complement of `𝖸` outside `Λ_{n+1}`.
* `CoreLean.WilsonLoop.Label.distGE_compl_boundaryRegion_step`: a set near `Ω_{n+1}` and far from
  `Λ_{n+1}` lies deep in `𝖸`.

## Implementation notes

* `Ω₁^∼` is formed with the cubes of `𝗋₁` which meet `Ω₁` (`CubeGrid.enlargeSites`).  The domain
  `Ω₁` of a step is a union of cubes of `𝗋₁`, and there it is the enlargement of this union
  (`CubeSystem.enlargeROne_unionSites`); a general `Label` records `Ω₁` as a union of cubes of `π₁`
  only.
* The clause "the support contains `𝖸`" of `prop:boundary-change` is stated for the region
  `Ω_{n+1}` of a step alone through `boundaryHull`, since the support is chosen before `Λ_{n+1}`.

## References

* Core, `def:step-regions` and the remark after it, `def:boundary-field`(i),
  `lem:boundary-covariance`, `prop:boundary-change`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes CubeGrid

/-! ### The enlargement with the cubes of `𝗋₁` -/

namespace CubeSystem

variable (C : CubeSystem)

/-- **`X^∼` with the cubes of `𝗋₁`** (Core, `def:localisation`(ii)): the union of the cubes of `𝗋₁`
which meet the set `X` and of the cubes which touch these (`CubeGrid.enlargeSites`); the torus if
there is no scale `1`. -/
noncomputable def enlargeROne (X : Finset (Site C.size)) : Finset (Site C.size) :=
  if h : 1 ≤ C.k then (C.r 1 h).enlargeSites 1 X else univ

variable {C}

theorem enlargeROne_of_one_le (h : 1 ≤ C.k) (X : Finset (Site C.size)) :
    C.enlargeROne X = (C.r 1 h).enlargeSites 1 X :=
  dite_eq_left h

theorem subset_enlargeROne (X : Finset (Site C.size)) : X ⊆ C.enlargeROne X := by
  unfold enlargeROne
  split_ifs
  · exact subset_enlargeSites _ 1 X
  · exact subset_univ _

/-- `X^∼` is a union of cubes of `𝗋₁`. -/
theorem isUnion_enlargeROne (h : 1 ≤ C.k) (X : Finset (Site C.size)) :
    (C.r 1 h).IsUnion (C.enlargeROne X) := by
  rw [enlargeROne_of_one_le h]
  exact isUnion_enlargeSites _ 1 X

/-- For a union of cubes of `𝗋₁`, `X^∼` is the enlargement of this union. -/
theorem enlargeROne_unionSites (h : 1 ≤ C.k) (Y : Finset (C.r 1 h).Idx) :
    C.enlargeROne ((C.r 1 h).unionSites Y) = (C.r 1 h).unionSites (enlarge Y) := by
  rw [enlargeROne_of_one_le h, enlargeSites_unionSites, enlargeIter_one]

end CubeSystem

/-! ### The region -/

namespace Label

section Region

variable {C : CubeSystem} {ord : ℕ}

/-- `Λ_n ⊆ Ω₁` for `n ≥ 1`: the regions of a label decrease (Core, `def:label`(i)). -/
theorem Λ_subset_Ω_one (ℓ : Label C ord) {n : ℕ} (hn : 1 ≤ n) : ℓ.Λ n ⊆ ℓ.Ω 1 :=
  (ℓ.Λ_subset_Ω n).trans (ℓ.toDomainSeq.Ω_anti hn)

/-- **The region `𝖸 = (Λ_n ∩ Ω₁^∼) \ Λ_{n+1}` of the boundary field** (Core,
`def:boundary-field`(i)) of a label, as a set of fine sites, with the cubes of `𝗋₁` (a closed union
of cells, so that the closure in the Core is the set itself).

For `n ≥ 1` this is `cl(Λ_n \ Λ_{n+1})` as in the Core (`boundaryRegion_of_one_le`).  For `n = 0`
it is a tentative correction of the Core, whose region is `𝕋 \ Λ₁`: there `prop:boundary-change`
would ask that the field `V₀` be regular on the torus, while the tests of the first step, on the
cubes of `Ω₁^{∼2}`, give its regularity on `Ω₁^∼` (`lem:old-tests`(i)).  With the part of `Λ₀ = 𝕋`
in `Ω₁^∼` the proposition reads `V₀` only there.  The Core itself takes the support `W = Ω₁^∼` at
`n = 0`, "formed with the cubes of `𝗋₁`" (the third remark after `lem:old-tests`), which disagrees
with the hypothesis `Λ₀ = 𝕋 ⊆ W` of `prop:boundary-change`. -/
noncomputable def boundaryRegion (ℓ : Label C ord) (n : ℕ) : Finset (Site C.size) :=
  (ℓ.Λ n ∩ C.enlargeROne (ℓ.Ω 1)) \ ℓ.Λ (n + 1)

@[simp]
theorem mem_boundaryRegion {ℓ : Label C ord} {n : ℕ} {x : Site C.size} :
    x ∈ ℓ.boundaryRegion n ↔
      (x ∈ ℓ.Λ n ∧ x ∈ C.enlargeROne (ℓ.Ω 1)) ∧ x ∉ ℓ.Λ (n + 1) := by
  rw [boundaryRegion, mem_sdiff, mem_inter]

/-- **At the orders `n ≥ 1` the region is `𝖸 = cl(Λ_n \ Λ_{n+1})`** (Core,
`def:boundary-field`(i)): `Λ_n ⊆ Ω₁ ⊆ Ω₁^∼`. -/
theorem boundaryRegion_of_one_le (ℓ : Label C ord) {n : ℕ} (hn : 1 ≤ n) :
    ℓ.boundaryRegion n = ℓ.Λ n \ ℓ.Λ (n + 1) := by
  rw [boundaryRegion,
    inter_eq_left.2 ((ℓ.Λ_subset_Ω_one hn).trans (CubeSystem.subset_enlargeROne _))]

/-- At the order `0` the region is `𝖸 = Ω₁^∼ \ Λ₁`. -/
theorem boundaryRegion_zero (ℓ : Label C ord) :
    ℓ.boundaryRegion 0 = C.enlargeROne (ℓ.Ω 1) \ ℓ.Λ 1 := by
  rw [boundaryRegion, ℓ.Λ_zero, univ_inter]

/-- `𝖸 = Z_{n+1} \ Z_n` for `n ≥ 1`, with the regions of large fields `Z_j = Λ_jᶜ` (`Label.Z`). -/
theorem boundaryRegion_eq_Z_sdiff (ℓ : Label C ord) {n : ℕ} (hn : 1 ≤ n) :
    ℓ.boundaryRegion n = ℓ.Z (n + 1) \ ℓ.Z n := by
  rw [ℓ.boundaryRegion_of_one_le hn]
  ext x
  simp [Z, and_comm]

theorem boundaryRegion_subset (ℓ : Label C ord) (n : ℕ) : ℓ.boundaryRegion n ⊆ ℓ.Λ n :=
  sdiff_subset.trans inter_subset_left

theorem disjoint_boundaryRegion (ℓ : Label C ord) (n : ℕ) :
    Disjoint (ℓ.boundaryRegion n) (ℓ.Λ (n + 1)) :=
  sdiff_disjoint

/-- **`𝖸` is a union of cubes** of every grid finer than `π_n` (Core, `def:boundary-field`(i)):
`Λ_n` is a union of cubes of `π_n`, `Λ_{n+1}` of `π_{n+1}`, and `Ω₁^∼`, which plays a role at the
order `0` only, of cubes of `𝗋₁`. -/
theorem isUnion_grid_boundaryRegion (ℓ : Label C ord) {n : ℕ} (hn : n + 1 ≤ ord) {e : ℕ}
    (he : e ≤ C.mT + C.k) (hle : e ≤ C.eM + n) :
    (C.grid e he).IsUnion (ℓ.boundaryRegion n) := by
  have hΛ : (C.grid e he).IsUnion (ℓ.Λ (n + 1)) :=
    (ℓ.isUnion_Λ (n + 1) hn).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h1 : 1 ≤ C.k := hn.trans ℓ.ord_le
    rw [boundaryRegion_zero]
    exact ((CubeSystem.isUnion_enlargeROne h1 _).of_dvd
      ((Scales.grid_side_dvd _ _ (by omega)).trans (CubeSystem.pi_side_dvd_r h1))).sdiff hΛ
  · rw [ℓ.boundaryRegion_of_one_le hpos]
    exact ((ℓ.isUnion_Λ n (by omega)).of_dvd (Scales.grid_side_dvd _ _ hle)).sdiff hΛ

end Region

/-! ### The region of a step -/

section Step

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}

variable (ℓ) in
/-- **`Λ_n ∩ Ω₁^∼` for a region `Ω_{n+1}` of a step from the order `n`**, with the first domain
`Ω₁` of the new sequence (`Label.stepSeq`) and the cubes of `𝗋₁`.  The region `𝖸` of every choice of
the step with the region `Ω_{n+1}` lies in it (`boundaryRegion_step`).  It is `Λ_n` for `n ≥ 1`
(`boundaryHull_of_one_le`) and `Ω₁^∼` for `n = 0` (`boundaryHull_zero`).  A support `W(Ω_{n+1})` of
the new sequence, which is chosen before `Λ_{n+1}`, serves `prop:boundary-change` if it contains
this set. -/
noncomputable def boundaryHull (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) :
    Finset (Site C.size) :=
  ℓ.Λ n ∩ C.enlargeROne ((ℓ.stepSeq hLR Ω).Ω 1)

variable {hLR : 27 < 8 * C.L * C.R (n + 1)}

theorem boundaryHull_subset (Ω : ℓ.newRegions hk) : ℓ.boundaryHull hLR Ω ⊆ ℓ.Λ n :=
  inter_subset_left

/-- For `n ≥ 1`, `Λ_n ∩ Ω₁^∼ = Λ_n`. -/
theorem boundaryHull_of_one_le (hn : 1 ≤ n) (Ω : ℓ.newRegions hk) :
    ℓ.boundaryHull hLR Ω = ℓ.Λ n := by
  rw [boundaryHull, stepSeq_Ω_of_ne Ω (by omega)]
  exact inter_eq_left.2 ((ℓ.Λ_subset_Ω_one hn).trans (CubeSystem.subset_enlargeROne _))

/-- For `n = 0`, `Λ₀ ∩ Ω₁^∼ = Ω₁^∼`, the enlargement of the region `Ω₁` of the step. -/
theorem boundaryHull_zero {ℓ : Label C 0} {hk : 0 < C.k} {hLR : 27 < 8 * C.L * C.R (0 + 1)}
    (Ω : ℓ.newRegions hk) :
    ℓ.boundaryHull hLR Ω =
      (C.r (0 + 1) hk).unionSites (enlarge (Ω : Finset (C.r (0 + 1) hk).Idx)) := by
  rw [boundaryHull, ℓ.Λ_zero, univ_inter]
  exact (congrArg C.enlargeROne (stepSeq_Ω_succ Ω)).trans (CubeSystem.enlargeROne_unionSites hk _)

/-- **For a set `W ⊇ Ω^∼_{n+1}` the clause `Λ_n ∩ Ω₁^∼ ⊆ W` is the clause `Λ_n ⊆ W`** of
`prop:boundary-change` (Core) at the orders `n ≥ 1`, and has no content at the order `0`, where
`Λ₀ ∩ Ω₁^∼ = Ω₁^∼`. -/
theorem boundaryHull_subset_iff {Ω : ℓ.newRegions hk} {W : Finset (Site C.size)}
    (hW : (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset (C.r (n + 1) hk).Idx)) ⊆ W) :
    ℓ.boundaryHull hLR Ω ⊆ W ↔ (1 ≤ n → ℓ.Λ n ⊆ W) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true ((boundaryHull_zero Ω).trans_subset hW) fun h ↦ absurd h (by omega)
  · rw [boundaryHull_of_one_le hn]
    exact ⟨fun h _ ↦ h, fun h ↦ h hn⟩

variable {σ : ℓ.StepChoice hk}

/-- **The region `𝖸` of a step** is `Λ_n ∩ Ω₁^∼` without the new region `Λ_{n+1}`. -/
theorem boundaryRegion_step :
    (ℓ.step σ hLR).boundaryRegion n =
      ℓ.boundaryHull hLR σ.region \ (ℓ.step σ hLR).Λ (n + 1) := by
  rw [boundaryRegion, step_Λ_of_ne σ hLR (j := n) (by omega)]
  rfl

theorem boundaryRegion_step_subset :
    (ℓ.step σ hLR).boundaryRegion n ⊆ ℓ.boundaryHull hLR σ.region :=
  boundaryRegion_step.trans_subset sdiff_subset

/-- **A set `W ⊇ Ω^∼_{n+1}` contains `𝖸` iff it contains `Λ_n ∩ Ω₁^∼`**: the two sets differ by
`Λ_{n+1} ⊆ Ω_{n+1}`.  So the clause `𝖸 ⊆ W` depends on the region `Ω_{n+1}` of the step only. -/
theorem boundaryRegion_step_subset_iff {W : Finset (Site C.size)}
    (hW : (C.r (n + 1) hk).unionSites (enlarge (σ.region : Finset (C.r (n + 1) hk).Idx)) ⊆ W) :
    (ℓ.step σ hLR).boundaryRegion n ⊆ W ↔ ℓ.boundaryHull hLR σ.region ⊆ W := by
  refine ⟨fun h ↦ ?_, boundaryRegion_step_subset.trans⟩
  rw [boundaryRegion_step] at h
  refine (sdiff_le_iff.1 h).trans (union_subset ?_ Subset.rfl)
  refine ((ℓ.step σ hLR).Λ_subset_Ω _).trans ?_
  rw [step_Ω_succ]
  exact (unionSites_mono (subset_enlarge _)).trans hW

/-! ### The distance from the new domain -/

/-- **`Ω_{n+1}` is a cube of `𝗋_{n+1}` from the complement of `Λ_n ∩ Ω₁^∼`**, for the label formed
by a step: for `n ≥ 1` the complement is `Z_n`, at eight cubes (`distGE_step_Ω_succ_compl_Λ`; Core,
the remark after `def:step-regions`), and for `n = 0` it is the complement of `Ω₁^∼`, at one. -/
theorem distGE_step_Ω_succ_compl_boundaryHull :
    DistGE (C.r (n + 1) hk).side ((ℓ.step σ hLR).Ω (n + 1))
      (ℓ.boundaryHull hLR σ.region)ᶜ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [boundaryHull_zero, step_Ω_succ, ← enlargeIter_one, ← enlargeSites_unionSites]
    exact (distGE_enlargeSites_compl _ 1 _).mono (one_mul _).ge Subset.rfl Subset.rfl
  · have h := distGE_step_Ω_succ_compl_Λ (σ := σ) (hLR := hLR)
    rw [step_Λ_of_ne σ hLR (j := n) (by omega)] at h
    rw [boundaryHull_of_one_le hn]
    exact h.mono (by omega) Subset.rfl Subset.rfl

/-- **The complement of `𝖸` is `Λ_{n+1}` and a set at a cube of `𝗋_{n+1}` from `Ω_{n+1}`** (Core,
the proof of `prop:boundary-change`(i), "The hypotheses of the lemma": "the complement of `𝖸`
consists of the interior of `Λ_{n+1}` and of the complement of `Λ_n`"), for the label formed by a
step. -/
theorem distGE_step_Ω_succ_compl_boundaryRegion_sdiff :
    DistGE (C.r (n + 1) hk).side ((ℓ.step σ hLR).Ω (n + 1))
      (((ℓ.step σ hLR).boundaryRegion n)ᶜ \ (ℓ.step σ hLR).Λ (n + 1)) := by
  refine distGE_step_Ω_succ_compl_boundaryHull.mono le_rfl Subset.rfl fun x hx ↦ ?_
  rw [boundaryRegion_step, mem_sdiff, mem_compl, mem_sdiff, not_and_not_right] at hx
  exact mem_compl.2 fun h ↦ hx.2 (hx.1 h)

/-- **The sites near `Ω_{n+1}` and outside `Λ_{n+1}` lie in `𝖸`**: for the label formed by a step,
the sites within the `ℓ^∞`-distance `M R_{n+1} a_{n+1}` of a site of `Ω_{n+1}`. -/
theorem mem_boundaryRegion_step_of_dinf_le {x z : Site C.size}
    (hx : x ∈ (ℓ.step σ hLR).Ω (n + 1)) (hd : dinf z x ≤ (C.r (n + 1) hk).side)
    (hz : z ∉ (ℓ.step σ hLR).Λ (n + 1)) : z ∈ (ℓ.step σ hLR).boundaryRegion n := by
  rw [boundaryRegion_step, mem_sdiff]
  exact ⟨distGE_step_Ω_succ_compl_boundaryHull.symm.mem_of_dinf_le (C.r (n + 1) hk).side_pos hx hd,
    hz⟩

/-- **A set near `Ω_{n+1}` and far from `Λ_{n+1}` lies deep in `𝖸`**: for the label formed by a
step, a set within `d` of `Ω_{n+1}` and at the distance `D` from `Λ_{n+1}` is at the distance `D`
from the complement of `𝖸`, if `D + d ≤ M R_{n+1} a_{n+1}`. -/
theorem distGE_compl_boundaryRegion_step {D d : ℕ} (hd : D + d ≤ (C.r (n + 1) hk).side)
    {A : Finset (Site C.size)} (hA : A ⊆ siteNbhd ((ℓ.step σ hLR).Ω (n + 1)) d)
    (hΛ : DistGE D A ((ℓ.step σ hLR).Λ (n + 1))) :
    DistGE D ((ℓ.step σ hLR).boundaryRegion n)ᶜ A := by
  have h : DistGE D A (((ℓ.step σ hLR).boundaryRegion n)ᶜ \ (ℓ.step σ hLR).Λ (n + 1)) :=
    (distGE_step_Ω_succ_compl_boundaryRegion_sdiff.mono hd Subset.rfl Subset.rfl).siteNbhd.mono
      le_rfl hA Subset.rfl
  refine (distGE_union_left.2 ⟨h.symm, hΛ.symm⟩).mono le_rfl ?_ Subset.rfl
  rw [sdiff_union_self_eq_union]
  exact subset_union_left

end Step

end Label

end WilsonLoop

end CoreLean
