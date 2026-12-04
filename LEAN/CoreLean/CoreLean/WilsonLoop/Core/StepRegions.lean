import CoreLean.WilsonLoop.Core.CubeUnion
import CoreLean.WilsonLoop.Core.Label

/-!
# The regions of a step

This file formalises the regions into which the step `n + 1` divides the torus, Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:step-regions` (l.12810-12829), proves the
geometric statements about them which the Core makes in the remark after the definition
(l.12831) and in `lem:region-cascade` (l.12836-12847), as far as they are combinatorial, and
shows that a step maps labels of the order `n` to labels of the order `n + 1`.

## The definitions of the Core

Fix `0 ≤ n < k` and a label of the order `n` with the region `Z_n` of large fields.  For a union
`X` of cubes of `𝗌_{n+1}`, `X'` is the union of the cubes of `𝗋_{n+1}` which meet `X`; likewise
`Z'_n` is the union of the cubes of `𝗋_{n+1}` which meet `Z_n`.

* (i) `D₁ = 𝕋 \ Z'^{∼4}_n`; `𝖯` ranges over the unions of cubes of `𝗌_{n+1}` in `D₁`.
* (ii) `D₂ = 𝕋 \ (𝖯'^∼ ∪ Z'^{∼5}_n)` and `𝖯¹ = D₂^{(n+1)}`.
* (iii) `D₃ = D₂^{∼-1}`; `𝖰` ranges over the unions of cubes of `𝗌_{n+1}` in `D₃`.
* (iv) `Ω_{n+1} = 𝕋 \ (𝖰'^{∼2} ∪ (𝕋 \ D₂)^{∼3})` (`eq:new-omega`).
* (v) `𝖱` ranges over the unions of cubes of `𝗌_{n+1}` in `Ω_{n+1}^{∼-1}`.
* (vi) `Λ^{(0)} = Ω_{n+1}^{∼-2} \ 𝖱'^∼`, `Λ^{(i+1)}` the filling of the cubes of `Λ^{(i)}` which
  touch no cube containing an end of a failing bond of `𝖻^∂(Λ^{(i)})`, `Λ_{n+1}` the final value,
  and `S_{n+1} = (Ω_{n+1} \ Ω_{n+1}^{∼-1}) ∪ 𝖱` (`eq:new-s`).

All the sets `D₁, D₂, D₃, Ω_{n+1}, Λ^{(i)}` are unions of cubes of `𝗋_{n+1}`, and their
operations `∼`, `∼-i` are those of `𝗋_{n+1}` (`def:parameters`(ii), l.12596); we describe them by
`Finset`s of cubes of `𝗋_{n+1}`.  `Z_n` is a union of cubes of `π_n`, a grid finer than
`𝗋_{n+1}`, so `Z'_n` is `CoreLean.WilsonLoop.CubeGrid.meet` from `π_n` to `𝗋_{n+1}`.

## How the tests enter

The functions of the tests, `f_{□'}(V_{n+1})` in (i), `f'_{□'}(V_n)` in (iii) and `f''_{□'}(A)`
in (v), enter the step only through the factors `χ(D \ 𝖯; f, t) χ^c(𝖯; f, t)` of the
decompositions of unity (`def:soft-test`, l.12796), that is, through the measure; the regions
are functions of the label and of the sets `𝖯`, `𝖰`, `𝖱` over which these decompositions sum.
The one exception is the cascade of (vi), which reads the fluctuation field `A` through the
bonds which fail the second test; this is the function `bad` of a `StepChoice`
(`CoreLean.WilsonLoop.Cubes.cascadeStep`).

## Main definitions

* `CoreLean.WilsonLoop.Label.Zp`, `.D₁`, `.D₂`, `.D₃`, `.gaugePoints`, `.newΩ`, `.Λ0`: the sets
  `Z'_n`, `D₁`, `D₂`, `D₃`, `𝖯¹`, `Ω_{n+1}`, `Λ^{(0)}`.
* `CoreLean.WilsonLoop.Label.StepChoice`: the sets `𝖯`, `𝖰`, `𝖱` of a term of the step and the
  failing bonds of its fluctuation field; `StepChoice.newΛ` and `StepChoice.newS` are `Λ_{n+1}`
  and `S_{n+1}`.
* `CoreLean.WilsonLoop.Label.step`: the label of the order `n + 1` formed by the step.

## Main results

* `CoreLean.WilsonLoop.Label.newΩ_subset_D₃`, `.D₃_subset_D₂`, `.D₂_subset_D₁`:
  `Ω_{n+1} ⊂ D₃ ⊂ D₂ ⊂ D₁`.
* `CoreLean.WilsonLoop.Label.distGE_newΩ_Z`, `.distGE_newΩ_Q`, `.distGE_newΩ_P`,
  `.distGE_newΩ_compl_D₂`: the remark after `def:step-regions` (l.12831): `Ω_{n+1}` has an
  `ℓ^∞`-distance of at least `8 M R_{n+1} a_{n+1}` from `Z_n`, of `2`, resp. `4`, cubes of
  `𝗋_{n+1}` from the cubes where a test of (iii), resp. (i), failed, and of `3` cubes from the
  region where the gauge is not fixed.
* `CoreLean.WilsonLoop.Label.enlarge_subset_shrink_one`: the combinatorial part of
  `lem:region-cascade`(ii).
* `CoreLean.WilsonLoop.Label.StepChoice.newΛ_subset_Λ0`, `.disjoint_newΛ_enlarge_bad`,
  `.fill_newΛ`, `.distGE_bad_newΛ`: `lem:region-cascade`(i) and (v).
* `CoreLean.WilsonLoop.Label.step`, `CoreLean.WilsonLoop.Label.step_separated`,
  `CoreLean.WilsonLoop.Label.step_confinedRelics`: with `27 < 8 L R_{n+1}` (the Core assumes
  `R_{n+1} ≥ L`, l.12831), `Ω_{n+1}`, `Λ_{n+1}`, `S_{n+1}` extend the label to a label of the
  order `n + 1`; the step keeps separated labels separated and confined relic regions confined
  (the step part of `lem:relic-reach`(i), l.16216).

## Not formalised

`lem:region-cascade`(iii), (iv) and (vi) concern the dependence of `Λ_{n+1}` on the field `A`
and the bonds `𝖻^∂(Λ')` of the fine lattice, which are not modelled here: the function `bad` is
arbitrary, and (iii)/(iv) are the statements that it depends on `A` only through the bonds
outside `Λ'` and the bonds of the sets `(□'^{∼2})^*`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) (hk : ord < C.k)

/-! ### The regions -/

/-- `Z'_n`: the cubes of `𝗋_{n+1}` which meet the region `Z_n` of large fields (a union of cubes
of `π_n`). -/
def Zp : Finset (C.r (ord + 1) hk).Idx :=
  meet (C.pi ord hk.le) (C.r (ord + 1) hk) ((C.pi ord hk.le).inner (ℓ.Z ord))

/-- `D₁ = 𝕋 \ Z'^{∼4}_n` (Core, `def:step-regions`(i)). -/
def D₁ : Finset (C.r (ord + 1) hk).Idx := (enlargeIter 4 (ℓ.Zp hk))ᶜ

section Regions

variable (P Q R : Finset (C.s (ord + 1) hk).Idx)

/-- `D₂ = 𝕋 \ (𝖯'^∼ ∪ Z'^{∼5}_n)` (Core, `def:step-regions`(ii)). -/
def D₂ : Finset (C.r (ord + 1) hk).Idx :=
  (enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) P) ∪ enlargeIter 5 (ℓ.Zp hk))ᶜ

/-- `𝖯¹ = D₂^{(n+1)}`: the points of `T^{(n+1)}` in `D₂` (Core, `def:step-regions`(ii)). -/
def gaugePoints : Finset (C.cells (ord + 1) hk).Idx :=
  univ.filter fun y => (C.cells (ord + 1) hk).centre y ∈ (C.r (ord + 1) hk).unionSites (ℓ.D₂ hk P)

/-- `D₃ = D₂^{∼-1}` (Core, `def:step-regions`(iii)). -/
def D₃ : Finset (C.r (ord + 1) hk).Idx := shrink 1 (ℓ.D₂ hk P)

/-- `Ω_{n+1} = 𝕋 \ (𝖰'^{∼2} ∪ (𝕋 \ D₂)^{∼3})` (Core, `eq:new-omega`). -/
def newΩ : Finset (C.r (ord + 1) hk).Idx :=
  (enlargeIter 2 (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) Q) ∪ enlargeIter 3 (ℓ.D₂ hk P)ᶜ)ᶜ

/-- `Λ^{(0)} = Ω_{n+1}^{∼-2} \ 𝖱'^∼` (Core, `def:step-regions`(vi)). -/
def Λ0 : Finset (C.r (ord + 1) hk).Idx :=
  shrink 2 (ℓ.newΩ hk P Q) \ enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) R)

/-! ### The inclusions -/

variable {P Q R}

theorem D₂_subset_D₁ : ℓ.D₂ hk P ⊆ ℓ.D₁ hk :=
  compl_subset_compl.2 ((enlargeIter_mono_left (by omega) _).trans subset_union_right)

theorem D₃_subset_D₂ : ℓ.D₃ hk P ⊆ ℓ.D₂ hk P := shrink_subset 1 _

theorem newΩ_subset_shrink_three : ℓ.newΩ hk P Q ⊆ shrink 3 (ℓ.D₂ hk P) :=
  compl_subset_compl.2 subset_union_right

theorem newΩ_subset_D₃ : ℓ.newΩ hk P Q ⊆ ℓ.D₃ hk P :=
  (ℓ.newΩ_subset_shrink_three hk).trans (shrink_anti_left (by omega) _)

theorem newΩ_subset_D₂ : ℓ.newΩ hk P Q ⊆ ℓ.D₂ hk P :=
  (ℓ.newΩ_subset_D₃ hk).trans (ℓ.D₃_subset_D₂ hk)

theorem newΩ_subset_D₁ : ℓ.newΩ hk P Q ⊆ ℓ.D₁ hk :=
  (ℓ.newΩ_subset_D₂ hk).trans (ℓ.D₂_subset_D₁ hk)

theorem Λ0_subset_shrink_two : ℓ.Λ0 hk P Q R ⊆ shrink 2 (ℓ.newΩ hk P Q) := sdiff_subset

theorem Λ0_subset_newΩ : ℓ.Λ0 hk P Q R ⊆ ℓ.newΩ hk P Q :=
  (ℓ.Λ0_subset_shrink_two hk).trans (shrink_subset 2 _)

theorem disjoint_Λ0_enlarge_meet :
    Disjoint (ℓ.Λ0 hk P Q R) (enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) R)) :=
  sdiff_disjoint

/-- The combinatorial part of `lem:region-cascade`(ii): a cube of `𝗋_{n+1}` which touches a
cube of a union `Λ'` of cubes in `Ω_{n+1}^{∼-2}` lies in `Ω_{n+1}^{∼-1}`. -/
theorem enlarge_subset_shrink_one {Λ' X : Finset (C.r (ord + 1) hk).Idx}
    (h : Λ' ⊆ shrink 2 X) : enlarge Λ' ⊆ shrink 1 X := by
  rw [← enlargeIter_one, enlargeIter_subset_iff, shrink_shrink]
  exact h

/-! ### The distances -/

/-- `Z_n` lies in `Z'_n`. -/
theorem Z_subset_unionSites_Zp : ℓ.Z ord ⊆ (C.r (ord + 1) hk).unionSites (ℓ.Zp hk) := by
  intro x hx
  have hZ : (C.pi ord hk.le).IsUnion (ℓ.Z ord) := (ℓ.isUnion_Λ ord le_rfl).compl
  rw [mem_unionSites, Zp, ← parent_cubeOf (C.pi_side_dvd_r_succ hk)]
  exact cover_subset_meet _ (mem_image_of_mem _ (mem_inner.2 (hZ x hx)))

theorem enlargeIter_eight_Zp_subset : enlargeIter 8 (ℓ.Zp hk) ⊆ enlargeIter 3 (ℓ.D₂ hk P)ᶜ := by
  rw [← enlargeIter_enlargeIter 5 3]
  refine enlargeIter_mono ?_ 3
  rw [D₂, compl_compl]
  exact subset_union_right

/-- The cubes of `Ω_{n+1}` are not within eight cubes of `Z'_n`. -/
theorem not_near_eight {c c' : (C.r (ord + 1) hk).Idx} (hc : c ∈ ℓ.newΩ hk P Q)
    (hc' : c' ∈ ℓ.Zp hk) : ¬ Near 8 c c' := fun h => by
  have := ℓ.enlargeIter_eight_Zp_subset hk (P := P) (mem_enlargeIter.2 ⟨c', hc', h.symm⟩)
  exact (mem_compl.1 hc) (mem_union_right _ this)

/-- Every point of `Ω_{n+1}` has an `ℓ^∞`-distance of at least `8 M R_{n+1} a_{n+1}` from `Z_n`
(Core, the remark after `def:step-regions`, l.12831). -/
theorem distGE_newΩ_Z :
    DistGE (8 * C.M * C.R (ord + 1) * C.L ^ (ord + 1))
      ((C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q)) (ℓ.Z ord) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 8) (X := ℓ.newΩ hk P Q) fun c hc c' hc' =>
    ℓ.not_near_eight hk hc hc'
  rw [C.r_side hk, ← mul_assoc, ← mul_assoc] at h
  exact h.mono le_rfl Subset.rfl (ℓ.Z_subset_unionSites_Zp hk)

/-- `Ω_{n+1}` lies in `Λ_n`. -/
theorem unionSites_newΩ_subset_Λ :
    (C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q) ⊆ ℓ.Λ ord := by
  have hpos : 0 < 8 * C.M * C.R (ord + 1) * C.L ^ (ord + 1) := by
    have := C.L_pos
    simp only [CubeSystem.M, CubeSystem.R]
    positivity
  have := (ℓ.distGE_newΩ_Z hk (P := P) (Q := Q)).disjoint hpos
  exact fun x hx => by_contra fun h => Finset.disjoint_left.1 this hx (mem_compl.2 h)

/-- `Ω_{n+1}` is at a distance of at least two cubes of `𝗋_{n+1}` from the cubes of `𝗌_{n+1}`
where the test of (iii) failed. -/
theorem distGE_newΩ_Q :
    DistGE (2 * (C.r (ord + 1) hk).side)
      ((C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q)) ((C.s (ord + 1) hk).unionSites Q) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 2)
    (X := ℓ.newΩ hk P Q) (Y := meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) Q)
    fun c hc c' hc' hn => (mem_compl.1 hc) (mem_union_left _ (mem_enlargeIter.2 ⟨c', hc', hn.symm⟩))
  refine h.mono le_rfl Subset.rfl ((unionSites_mono (subset_enlarge Q)).trans ?_)
  exact unionSites_enlarge_subset_meet (C.s_side_dvd_r hk) Q

/-- `Ω_{n+1}` is at a distance of at least three cubes of `𝗋_{n+1}` from the complement of `D₂`,
where the gauge is not fixed. -/
theorem distGE_newΩ_compl_D₂ :
    DistGE (3 * (C.r (ord + 1) hk).side)
      ((C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q))
      ((C.r (ord + 1) hk).unionSites (ℓ.D₂ hk P)ᶜ) :=
  (C.r (ord + 1) hk).distGE_unionSites fun _ hc c' hc' hn =>
    (mem_compl.1 hc) (mem_union_right _ (mem_enlargeIter.2 ⟨c', hc', hn.symm⟩))

/-- `Ω_{n+1}` is at a distance of at least four cubes of `𝗋_{n+1}` from the cubes of `𝗌_{n+1}`
where the test of (i) failed. -/
theorem distGE_newΩ_P :
    DistGE (4 * (C.r (ord + 1) hk).side)
      ((C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q)) ((C.s (ord + 1) hk).unionSites P) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 4)
    (X := ℓ.newΩ hk P Q) (Y := meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) P)
    fun c hc c' hc' hn => by
      obtain ⟨d, hd1, hd3⟩ := (show Near (1 + 3) c' c from hn.symm).exists_mid
      have hd : d ∈ (ℓ.D₂ hk P)ᶜ := by
        rw [D₂, compl_compl]
        exact mem_union_left _ (mem_enlarge.2 ⟨c', hc', hd1⟩)
      exact (mem_compl.1 hc) (mem_union_right _ (mem_enlargeIter.2 ⟨d, hd, hd3⟩))
  refine h.mono le_rfl Subset.rfl ((unionSites_mono (subset_enlarge P)).trans ?_)
  exact unionSites_enlarge_subset_meet (C.s_side_dvd_r hk) P

end Regions

/-! ### The choices of a term of the step -/

/-- The data which determine the regions of a term of the step `n + 1`: the unions `𝖯`, `𝖰`,
`𝖱` of cubes of `𝗌_{n+1}` in `D₁`, `D₃` and `Ω_{n+1}^{∼-1}` over which the decompositions of
(i), (iii) and (v) sum, and, for the cascade of (vi), the cubes `bad Λ'` of `𝗋_{n+1}` which
contain an end of a bond of `𝖻^∂(Λ')` at which the fluctuation field fails the second test
`g_n ‖A(b)‖ < ϑ_n / K_m`. -/
structure StepChoice where
  /-- The cubes where the plaquette test (i) fails. -/
  P : Finset (C.s (ord + 1) hk).Idx
  /-- The cubes where the test (iii) of the deviation fails. -/
  Q : Finset (C.s (ord + 1) hk).Idx
  /-- The cubes where the test (v) of the fluctuation field fails. -/
  R : Finset (C.s (ord + 1) hk).Idx
  /-- The cubes containing an end of a failing bond of `𝖻^∂(Λ')`, a function of `Λ'` and of the
  fluctuation field. -/
  bad : Finset (C.r (ord + 1) hk).Idx → Finset (C.r (ord + 1) hk).Idx
  P_subset : P ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₁ hk)
  Q_subset : Q ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₃ hk P)
  R_subset : R ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (shrink 1 (ℓ.newΩ hk P Q))

namespace StepChoice

variable {ℓ hk} (σ : ℓ.StepChoice hk)

/-- `Λ_{n+1}`: the final value of the cascade started at `Λ^{(0)}`, with the filling of the cubes
of complements in cubes of side `100 M R_{n+1} a_{n+1}` (Core, `def:step-regions`(vi)). -/
noncomputable def newΛ : Finset (C.r (ord + 1) hk).Idx :=
  cascadeLimit 100 σ.bad (ℓ.Λ0 hk σ.P σ.Q σ.R)

/-- `S_{n+1} = (Ω_{n+1} \ Ω_{n+1}^{∼-1}) ∪ 𝖱` (Core, `eq:new-s`), as a set of sites. -/
def newS : Finset (Site C.size) :=
  (C.r (ord + 1) hk).unionSites (ℓ.newΩ hk σ.P σ.Q \ shrink 1 (ℓ.newΩ hk σ.P σ.Q)) ∪
    (C.s (ord + 1) hk).unionSites σ.R

theorem newΛ_subset_Λ0 : σ.newΛ ⊆ ℓ.Λ0 hk σ.P σ.Q σ.R := cascadeLimit_subset

theorem newΛ_subset_newΩ : σ.newΛ ⊆ ℓ.newΩ hk σ.P σ.Q :=
  σ.newΛ_subset_Λ0.trans (ℓ.Λ0_subset_newΩ hk)

/-- `Λ_{n+1}` equals its filling (`lem:region-cascade`(i)). -/
theorem fill_newΛ : fill 100 σ.newΛ = σ.newΛ := fill_cascadeLimit

/-- No cube of `Λ_{n+1}` touches a cube containing an end of a failing bond of `𝖻^∂(Λ_{n+1})`
(`lem:region-cascade`(i)). -/
theorem disjoint_newΛ_enlarge_bad : Disjoint σ.newΛ (enlarge (σ.bad σ.newΛ)) :=
  disjoint_cascadeLimit_enlarge_bad

/-- The cubes containing an end of a failing bond, at any stage of the cascade, have an
`ℓ^∞`-distance of at least `M R_{n+1} a_{n+1}` from `Λ_{n+1}` (`lem:region-cascade`(v)). -/
theorem distGE_bad_newΛ (i : ℕ) :
    DistGE (C.r (ord + 1) hk).side
      ((C.r (ord + 1) hk).unionSites (σ.bad (cascade 100 σ.bad (ℓ.Λ0 hk σ.P σ.Q σ.R) i)))
      ((C.r (ord + 1) hk).unionSites σ.newΛ) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 1)
    (X := σ.bad (cascade 100 σ.bad (ℓ.Λ0 hk σ.P σ.Q σ.R) i)) (Y := σ.newΛ)
    fun c hc c' hc' hn =>
    Finset.disjoint_left.1 (disjoint_enlarge_cascadeLimit_bad (w := 100) (bad := σ.bad) i)
      (mem_enlarge.2 ⟨c', hc', hn.symm⟩) hc
  rwa [one_mul] at h

theorem isUnion_newS : (C.s (ord + 1) hk).IsUnion σ.newS :=
  ((isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)).union (isUnion_unionSites _)

theorem unionSites_R_subset :
    (C.s (ord + 1) hk).unionSites σ.R ⊆
      (C.r (ord + 1) hk).unionSites (shrink 1 (ℓ.newΩ hk σ.P σ.Q)) := by
  rw [← unionSites_refine (C.s_side_dvd_r hk)]
  exact unionSites_mono σ.R_subset

theorem newS_subset_newΩ :
    σ.newS ⊆ (C.r (ord + 1) hk).unionSites (ℓ.newΩ hk σ.P σ.Q) :=
  union_subset (unionSites_mono sdiff_subset)
    (σ.unionSites_R_subset.trans (unionSites_mono (shrink_subset 1 _)))

theorem disjoint_newS_newΛ :
    Disjoint σ.newS ((C.r (ord + 1) hk).unionSites σ.newΛ) := by
  have hΛ : σ.newΛ ⊆ shrink 1 (ℓ.newΩ hk σ.P σ.Q) :=
    σ.newΛ_subset_Λ0.trans ((ℓ.Λ0_subset_shrink_two hk).trans (shrink_anti_left (by omega) _))
  rw [newS, disjoint_union_left]
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.1 (mem_unionSites.1 hx)).2 (hΛ (mem_unionSites.1 hx'))
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 : (C.s (ord + 1) hk).unionSites σ.R ⊆ (C.r (ord + 1) hk).unionSites
        (enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) σ.R)) :=
      ((unionSites_mono (subset_enlarge σ.R)).trans
        (unionSites_enlarge_subset_meet (C.s_side_dvd_r hk) σ.R)).trans
        (unionSites_mono (subset_enlarge _))
    exact Finset.disjoint_left.1 (ℓ.disjoint_Λ0_enlarge_meet hk)
      (σ.newΛ_subset_Λ0 (mem_unionSites.1 hx')) (mem_unionSites.1 (h1 hx))

end StepChoice

/-! ### The new label -/

variable {ℓ hk}

theorem arith_sep (hLR : 27 < 8 * C.L * C.R (ord + 1)) :
    27 * C.M * C.L ^ ord + 1 ≤ 8 * C.M * C.R (ord + 1) * C.L ^ (ord + 1) := by
  have hpos : 1 ≤ C.M * C.L ^ ord := by
    have := C.L_pos
    simp only [CubeSystem.M]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : 8 * C.M * C.R (ord + 1) * C.L ^ (ord + 1) = (8 * C.L * C.R (ord + 1)) *
      (C.M * C.L ^ ord) := by ring
  rw [e]
  nlinarith

/-- The label of the order `n + 1` which the step forms from a label of the order `n` and the
choices `σ` of a term (Core, the remark after `def:step-regions`, l.12831): it extends the label
by `Ω_{n+1}`, `Λ_{n+1}`, `S_{n+1}` and keeps its relic regions.  The condition
`27 < 8 L R_{n+1}` gives the separation `27` (the Core assumes `R_{n+1} ≥ L`). -/
noncomputable def step (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (ord + 1)) :
    Label C (ord + 1) where
  ord_le := hk
  Ω := Function.update ℓ.Ω (ord + 1) ((C.r (ord + 1) hk).unionSites (ℓ.newΩ hk σ.P σ.Q))
  Λ := Function.update ℓ.Λ (ord + 1) ((C.r (ord + 1) hk).unionSites σ.newΛ)
  S := Function.update ℓ.S (ord + 1) σ.newS
  Ω_zero := by rw [Function.update_of_ne (by omega), ℓ.Ω_zero]
  Λ_zero := by rw [Function.update_of_ne (by omega), ℓ.Λ_zero]
  S_zero := by rw [Function.update_of_ne (by omega), ℓ.S_zero]
  Ω_of_lt j hj := by rw [Function.update_of_ne (by omega), ℓ.Ω_of_lt j (by omega)]
  Λ_of_lt j hj := by rw [Function.update_of_ne (by omega), ℓ.Λ_of_lt j (by omega)]
  S_of_lt j hj := by rw [Function.update_of_ne (by omega), ℓ.S_of_lt j (by omega)]
  isUnion_Ω j hj := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · rw [Function.update_self]
      exact (isUnion_unionSites _).of_dvd (C.pi_side_dvd_r hk)
    · rw [Function.update_of_ne h]; exact ℓ.isUnion_Ω j (by omega)
  isUnion_Λ j hj := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · rw [Function.update_self]
      exact (isUnion_unionSites _).of_dvd (C.pi_side_dvd_r hk)
    · rw [Function.update_of_ne h]; exact ℓ.isUnion_Λ j (by omega)
  Λ_subset_Ω j := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · simp only [Function.update_self]
      exact unionSites_mono σ.newΛ_subset_newΩ
    · simp only [Function.update_of_ne h]; exact ℓ.Λ_subset_Ω j
  Ω_succ_subset_Λ j := by
    rcases eq_or_ne j ord with rfl | h
    · rw [Function.update_self, Function.update_of_ne (by omega)]
      exact ℓ.unionSites_newΩ_subset_Λ hk
    · rcases eq_or_ne j (ord + 1) with rfl | h'
      · rw [Function.update_of_ne (by omega), ℓ.Ω_of_lt _ (by omega)]
        exact empty_subset _
      · rw [Function.update_of_ne (by omega), Function.update_of_ne h']
        exact ℓ.Ω_succ_subset_Λ j
  sep j hj hjo := by
    rcases eq_or_ne j ord with rfl | h
    · rw [Function.update_self, Function.update_of_ne (by omega)]
      exact (ℓ.distGE_newΩ_Z hk).symm.mono (arith_sep hLR) (ℓ.compl_Ω_subset_Z j) Subset.rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ℓ.sep j hj (by omega)
  isUnion_S j hj := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · rw [Function.update_self]; exact σ.isUnion_newS
    · rw [Function.update_of_ne h]; exact ℓ.isUnion_S j (by omega)
  S_subset_Ω j := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · simp only [Function.update_self]; exact σ.newS_subset_newΩ
    · simp only [Function.update_of_ne h]; exact ℓ.S_subset_Ω j
  disjoint_S_Λ j := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · simp only [Function.update_self]; exact σ.disjoint_newS_newΛ
    · simp only [Function.update_of_ne h]; exact ℓ.disjoint_S_Λ j
  relics := ℓ.relics
  relic_scale p hp := ⟨(ℓ.relic_scale p hp).1, by have := (ℓ.relic_scale p hp).2; omega⟩
  relic_subset_Ω p hp := by
    rw [Function.update_of_ne (by have := (ℓ.relic_scale p hp).2; omega)]
    exact ℓ.relic_subset_Ω p hp
  relic_disjoint_Λ p hp := by
    rw [Function.update_of_ne (by have := (ℓ.relic_scale p hp).2; omega)]
    exact ℓ.relic_disjoint_Λ p hp
  relic_box := ℓ.relic_box
  relic_disjoint := ℓ.relic_disjoint

variable (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (ord + 1))

theorem step_Ω_succ :
    (ℓ.step σ hLR).Ω (ord + 1) = (C.r (ord + 1) hk).unionSites (ℓ.newΩ hk σ.P σ.Q) :=
  Function.update_self ..

theorem step_Λ_succ : (ℓ.step σ hLR).Λ (ord + 1) = (C.r (ord + 1) hk).unionSites σ.newΛ :=
  Function.update_self ..

theorem step_S_succ : (ℓ.step σ hLR).S (ord + 1) = σ.newS := Function.update_self ..

theorem step_Ω_of_ne {j : ℕ} (hj : j ≠ ord + 1) : (ℓ.step σ hLR).Ω j = ℓ.Ω j :=
  Function.update_of_ne hj ..

theorem step_Λ_of_ne {j : ℕ} (hj : j ≠ ord + 1) : (ℓ.step σ hLR).Λ j = ℓ.Λ j :=
  Function.update_of_ne hj ..

/-- A step maps separated labels to separated labels (Core, l.12629: "a step places its new
domain at this distance from the region of large fields of its label"). -/
theorem step_separated (h : ℓ.Separated) : (ℓ.step σ hLR).Separated := by
  intro j hj hjo
  rcases eq_or_ne j ord with rfl | hne
  · rw [Z, step_Ω_succ, step_Λ_of_ne _ _ (by omega)]
    exact ℓ.distGE_newΩ_Z hk
  · rw [Z, step_Ω_of_ne _ _ (by omega), step_Λ_of_ne _ _ (by omega)]
    exact h j hj (by omega)

/-- A step keeps confined relic regions confined (Core, `lem:relic-reach`(i), l.16216, for the
step): `Λ_{n+1}` is a union of cubes of `𝗋_{n+1}`, and `Ω_{n+1}` has the distance
`8 M R_{n+1} a_{n+1} ≥ M R_{n+1} a_{n+1}` from `Z_n ⊃ Z_m ⊃ X` for every relic region `(X, m)`. -/
theorem step_confinedRelics (h : ℓ.ConfinedRelics) : (ℓ.step σ hLR).ConfinedRelics := by
  refine ⟨fun j hj hj1 => ?_, fun p hp i hpi hi => ?_⟩
  · rcases eq_or_ne j (ord + 1) with rfl | hne
    · rw [step_Λ_succ]; exact isUnion_unionSites _
    · rw [step_Λ_of_ne _ _ hne]; exact h.1 j (by omega) hj1
  · have hp' : p ∈ ℓ.relics := hp
    rcases eq_or_ne i (ord + 1) with rfl | hne
    · rw [step_Ω_succ]
      have hX : p.2 ⊆ ℓ.Z ord := by
        refine Subset.trans ?_ (ℓ.Z_mono (ℓ.relic_scale p hp').2)
        exact fun x hx => mem_compl.2 fun h =>
          Finset.disjoint_left.1 (ℓ.relic_disjoint_Λ p hp') hx h
      refine (ℓ.distGE_newΩ_Z hk).mono ?_ Subset.rfl hX
      have : C.M * C.R (ord + 1) * C.L ^ (ord + 1) ≤
          8 * (C.M * C.R (ord + 1) * C.L ^ (ord + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      simpa only [mul_assoc] using this
    · rw [step_Ω_of_ne _ _ hne]
      exact h.2 p hp' i hpi (by omega)

end Label

end WilsonLoop

end CoreLean
