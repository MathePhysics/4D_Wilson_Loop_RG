module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.StepSetting

/-!
# The regions of a step

This file formalises the regions into which the step `n + 1` divides the torus, Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:step-regions`, proves the
geometric statements about them which the Core makes in the remark after the definition
and in `lem:region-cascade`, as far as they are combinatorial, and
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
operations `∼`, `∼-i` are those of `𝗋_{n+1}` (`def:parameters`(ii)); we describe them by
`Finset`s of cubes of `𝗋_{n+1}`.  `Z_n` is a union of cubes of `π_n`, a grid finer than
`𝗋_{n+1}`, so `Z'_n` is `CoreLean.WilsonLoop.CubeGrid.meet` from `π_n` to `𝗋_{n+1}`.

## How the tests enter

The functions of the tests, `f_{□'}(V_{n+1})` in (i), `f'_{□'}(V_n)` in (iii) and `f''_{□'}(A)`
in (v), enter the step only through the factors `χ(D \ 𝖯; f, t) χ^c(𝖯; f, t)` of the
decompositions of unity (`def:soft-test`), that is, through the measure; the regions
are functions of the label and of the sets `𝖯`, `𝖰`, `𝖱` over which these decompositions sum.
The one exception is the cascade of (vi), which reads the fluctuation field `A` through the
set of the bonds `b` of `T^{(n)}` at which it fails the second test `g_n ‖A(b)‖ ≥ ϑ_n / K_m`: at
the stage `i` the cubes touching a cube which contains an end of a failing bond of
`𝖻^∂(Λ^{(i)})` are removed (`CubeSystem.badOf`, `CoreLean.WilsonLoop.Cubes.cascadeStep`).  The
region `Λ_{n+1}` is therefore a function `CubeSystem.cascadeRegion` of `Ω_{n+1}`, `𝖱` and the set
of the failing bonds, which is the field `fail` of a `StepChoice`; the set formed from a field is
`CoreLean.WilsonLoop.failingBonds` (`Core/StepCascade.lean`).

## Main definitions

* `CoreLean.WilsonLoop.Label.Zp`, `.D₁`, `.D₂`, `.D₃`, `.gaugePoints`, `.newΩ`: the sets `Z'_n`,
  `D₁`, `D₂`, `D₃`, `𝖯¹`, `Ω_{n+1}`; `.gaugePointsOff`: `𝖯¹ \ Ω_{n+1}`.
* `CoreLean.WilsonLoop.Scales.endCubes`: the cubes of a grid which contain an end of a bond of a
  set of bonds of `T^{(j)}`.
* `CoreLean.WilsonLoop.CubeSystem.innerCubes`: the cubes of `𝗌_{n+1}` in `Ω_{n+1}^{∼-1}`
  (`CubeSystem.shrinkCubes` at the depth `1`), over whose subsets `𝖱` the terms of the step run
  (v).
* `CoreLean.WilsonLoop.CubeSystem.cascadeStart`: `Λ^{(0)}` for a region `Ω_{n+1}` and `𝖱`;
  `CubeSystem.bondsAtBoundary`: the bonds `𝖻^∂(Λ')` of `𝖻^*(Ω_{n+1})` with an end in `Λ'^∼` and not
  both ends in `Λ'`; `CubeSystem.badOf`: the cubes of `𝗋_{n+1}` containing an end of a failing bond
  of `𝖻^∂(Λ')`; `CubeSystem.cascadeRegion`: the final value `Λ_{n+1}` of the cascade.  They depend
  on the label only through `Ω_{n+1}`, as in the Core ("let `Ω_{n+1}` and `𝖱` be given").
* `CoreLean.WilsonLoop.Label.newRegions`: the regions `Ω_{n+1} = Ω(𝖯, 𝖰)` of a step.
* `CoreLean.WilsonLoop.Label.StepChoice`: the region `Ω_{n+1}`, the set `𝖱` of a term of the step
  and the failing bonds of its fluctuation field, in the order of the Core;
  `StepChoice.newΛ` and `StepChoice.newS` are `Λ_{n+1}` and `S_{n+1}`.
* `CoreLean.WilsonLoop.Label.step`: the label of the order `n + 1` formed by the step.
* `CoreLean.WilsonLoop.Label.StepChoice.setR`: a choice with another set `𝖱`.
* `CoreLean.WilsonLoop.Label.stepSeq`: the sequence of domains of a step to a region, which is that
  of the label of every choice with the region (`Label.toDomainSeq_step`).

## Main results

* `CoreLean.WilsonLoop.Scales.mem_endCubes_singleton`,
  `CoreLean.WilsonLoop.Scales.touch_of_mem_endCubes_singleton`: the cubes which contain an end of a
  bond are the cubes of its two ends (`Scales.pointCube`), and they touch.
* `Label.gaugePoints_eq_pointsIn` identifies the gauge fixing points with the points in `D₂`.
* `CoreLean.WilsonLoop.Label.newΩ_subset_D₃`, `.D₃_subset_D₂`, `.D₂_subset_D₁`:
  `Ω_{n+1} ⊂ D₃ ⊂ D₂ ⊂ D₁`.
* `CoreLean.WilsonLoop.Label.distGE_newΩ_Z`, `.distGE_newΩ_Q`, `.distGE_newΩ_P`,
  `.distGE_newΩ_compl_D₂`: the remark after `def:step-regions`: `Ω_{n+1}` has an
  `ℓ^∞`-distance of at least `8 M R_{n+1} a_{n+1}` from `Z_n`, of `2`, resp. `4`, cubes of
  `𝗋_{n+1}` from the cubes where a test of (iii), resp. (i), failed, and of `3` cubes from the
  region where the gauge is not fixed.
* `CoreLean.WilsonLoop.Label.enlarge_subset_shrink_one`: the combinatorial part of
  `lem:region-cascade`(ii).
* `CoreLean.WilsonLoop.Label.densityTestRegion_inter_unionSites_enlarge_newΩ`: the sets `Y^{∼-6}`
  of the relic regions `(Y, n)`, whose cubes the test function `χ_n(Ω_n)` omits (`def:density`),
  lie in `Ω_n \ Ω^∼_{n+1}` (the proof of `thm:step-identity`).
* `CoreLean.WilsonLoop.Label.unionSites_enlarge_newΩ_subset_densityTestRegion`: `Ω^∼_{n+1}` lies
  in the region `Ω_n \ ⋃ Y^{∼-6}` of the test function of the label.
* `CoreLean.WilsonLoop.CubeSystem.notMem_of_mem_bondsAtBoundary_cascadeRegion`: the last clause of
  `lem:region-cascade`(i).
* `CoreLean.WilsonLoop.Label.StepChoice.newΛ_subset_cascadeStart`, `.disjoint_newΛ_enlarge_bad`,
  `.fill_newΛ`, `.distGE_bad_newΛ`: `lem:region-cascade`(i) and (v).
* `CoreLean.WilsonLoop.Label.step`, `CoreLean.WilsonLoop.Label.step_separated`,
  `CoreLean.WilsonLoop.Label.step_confinedRelics`: with `27 < 8 L R_{n+1}` (the Core assumes
  `R_{n+1} ≥ L`, the remark after `def:step-regions`), `Ω_{n+1}`, `Λ_{n+1}`, `S_{n+1}` extend the
  label to a label of the order `n + 1`; the step keeps separated labels separated and confined
  relic regions confined (the step part of `lem:relic-reach`(i)).

## Implementation notes

* The cascade reads the field only through the set `F` of its failing bonds, a `Finset` of bonds
  of `T^{(n)}`; only its bonds in the sets `𝖻^∂(Λ^{(i)}) ⊆ 𝖻^*(Ω_{n+1})` matter.  The statements of
  `lem:region-cascade`(ii)–(iv), (vi) about the dependence of `Λ_{n+1}` on the field are in
  `Core/StepCascade.lean`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The cubes containing the ends of bonds -/

namespace Scales

variable (S : Scales) (j : ℕ) (hj : j ≤ S.k) (g : CubeGrid S.size)

/-- **The cubes of a grid `g` of the fine lattice which contain an end of a bond of `B`** (Core,
`def:step-regions`(vi): "the cubes of `𝗋_{n+1}` containing an end of a bond"), a set of positive
bonds `(μ, y)` of `T^{(j)}` from `y` to `y + e_μ`, whose ends are the centres of their cells. -/
def endCubes (B : Finset (Fin 4 × Site (S.cellNum j))) : Finset g.Idx :=
  B.image (fun b ↦ g.cubeOf ((S.cells j hj).centre b.2)) ∪
    B.image fun b ↦ g.cubeOf ((S.cells j hj).centre (b.2 + unit _ b.1))

variable {S j hj g}

theorem mem_endCubes {B : Finset (Fin 4 × Site (S.cellNum j))} {c : g.Idx} :
    c ∈ S.endCubes j hj g B ↔ ∃ b ∈ B, g.cubeOf ((S.cells j hj).centre b.2) = c ∨
      g.cubeOf ((S.cells j hj).centre (b.2 + unit _ b.1)) = c := by
  simp only [endCubes, mem_union, mem_image, ← exists_or, ← and_or_left]

theorem endCubes_mono {B B' : Finset (Fin 4 × Site (S.cellNum j))} (h : B ⊆ B') :
    S.endCubes j hj g B ⊆ S.endCubes j hj g B' :=
  union_subset_union (image_subset_image h) (image_subset_image h)

/-- The cubes which contain an end of a bond of `T^{(j)}` are the cubes of its two ends. -/
theorem mem_endCubes_singleton {b : Fin 4 × Site (S.cellNum j)} {c : g.Idx} :
    c ∈ S.endCubes j hj g {b} ↔
      S.pointCube j hj g b.2 = c ∨ S.pointCube j hj g (b.2 + unit _ b.1) = c := by
  rw [mem_endCubes]
  simp only [mem_singleton, exists_eq_left]
  rfl

/-- **The cubes of the ends of a bond of `T^{(j)}` touch each other**, in a grid whose side is a
multiple of that of the cells: the ends lie in one cube or in two which touch. -/
theorem touch_of_mem_endCubes_singleton (hg : (S.cells j hj).side ∣ g.side)
    {b : Fin 4 × Site (S.cellNum j)} {c c' : g.Idx} (hc : c ∈ S.endCubes j hj g {b})
    (hc' : c' ∈ S.endCubes j hj g {b}) : Touch c c' := by
  have h := touch_pointCube_add_unit hg b.2 b.1
  rcases mem_endCubes_singleton.1 hc with rfl | rfl <;>
    rcases mem_endCubes_singleton.1 hc' with rfl | rfl
  exacts [near_refl _ _, h, h.symm, near_refl _ _]

end Scales

/-! ### The cascade of the fluctuation field -/

namespace CubeSystem

variable (C : CubeSystem) {ord : ℕ} (hk : ord < C.k) (Ω : Finset (C.r (ord + 1) hk).Idx)
  (R : Finset (C.s (ord + 1) hk).Idx) (F : Finset (Fin 4 × Site (C.cellNum ord)))

/-- **The start `Λ^{(0)} = Ω_{n+1}^{∼-2} \ 𝖱'^∼` of the cascade** (Core, `def:step-regions`(vi)),
for a region `Ω = Ω_{n+1}` and a union `𝖱` of cubes of `𝗌_{n+1}`. -/
def cascadeStart : Finset (C.r (ord + 1) hk).Idx :=
  shrink 2 Ω \ enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) R)

/-- **The bonds `𝖻^∂(Λ')`** (Core, `def:step-regions`(vi)) of a union `Λ'` of cubes of `𝗋_{n+1}`:
the bonds of `𝖻^*(Ω_{n+1})` which have an end in `Λ'^∼` and do not have both ends in `Λ'`, bonds of
`T^{(n)}` whose ends are the centres of their cells. -/
def bondsAtBoundary (Λ' : Finset (C.r (ord + 1) hk).Idx) : Finset (Fin 4 × Site (C.cellNum ord)) :=
  (C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) ∩
      C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites (enlarge Λ'))) \
    C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ')

/-- **The cubes removed by a stage of the cascade** (Core, `def:step-regions`(vi)): the cubes of
`𝗋_{n+1}` which contain an end of a bond of `𝖻^∂(Λ')` in the set `F` of the failing bonds, the
bonds `b` with `g_n ‖A(b)‖ ≥ ϑ_n / K_m`.  A stage keeps the cubes of `Λ'` which touch none of them
(`CoreLean.WilsonLoop.Cubes.cascadeStep`). -/
def badOf (Λ' : Finset (C.r (ord + 1) hk).Idx) : Finset (C.r (ord + 1) hk).Idx :=
  C.endCubes ord hk.le (C.r (ord + 1) hk) (C.bondsAtBoundary hk Ω Λ' ∩ F)

/-- **The region `Λ_{n+1}`** (Core, `def:step-regions`(vi), for given `Ω_{n+1}` and `𝖱`, as in
`lem:region-cascade`): the final value of the cascade started at `Λ^{(0)}` (`cascadeStart`), whose
stages remove the cubes touching a cube which contains an end of a failing bond of `𝖻^∂(Λ^{(i)})`
(`badOf`) and fill the complements in cubes of side `100 M R_{n+1} a_{n+1}`, for the set `F` of the
failing bonds. -/
noncomputable def cascadeRegion : Finset (C.r (ord + 1) hk).Idx :=
  cascadeLimit 100 (C.badOf hk Ω F) (C.cascadeStart hk Ω R)

/-- **The cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`** (Core, `def:step-regions`(v)) for a union `Ω`
of cubes of `𝗋_{n+1}`: the cubes of `𝗌_{n+1}` whose cube of `𝗋_{n+1}` lies in `Ω^{∼-1}`
(`shrink 1`), `shrinkCubes` at the scale `n + 1` and the depth `1`.  They are the cubes of the tests
of the fluctuation, over whose subsets `𝖱` the terms of `eq:step-identity` run. -/
def innerCubes : Finset (C.s (ord + 1) hk).Idx :=
  C.shrinkCubes (ord + 1) hk 1 Ω

variable {C hk Ω R F}

@[simp]
theorem mem_innerCubes {c : (C.s (ord + 1) hk).Idx} :
    c ∈ C.innerCubes hk Ω ↔ parent (C.s (ord + 1) hk) (C.r (ord + 1) hk) c ∈ shrink 1 Ω :=
  mem_shrinkCubes

theorem innerCubes_eq_shrinkCubes : C.innerCubes hk Ω = C.shrinkCubes (ord + 1) hk 1 Ω :=
  rfl

/-- The sites of the cubes of `𝗌_{n+1}` in `Ω^{∼-1}` are the sites of `Ω^{∼-1}`. -/
@[simp]
theorem unionSites_innerCubes :
    (C.s (ord + 1) hk).unionSites (C.innerCubes hk Ω) =
      (C.r (ord + 1) hk).unionSites (shrink 1 Ω) :=
  unionSites_shrinkCubes Ω

theorem innerCubes_mono {Ω' : Finset (C.r (ord + 1) hk).Idx} (h : Ω ⊆ Ω') :
    C.innerCubes hk Ω ⊆ C.innerCubes hk Ω' :=
  shrinkCubes_mono h

theorem cascadeStart_subset_shrink_two : C.cascadeStart hk Ω R ⊆ shrink 2 Ω := sdiff_subset

theorem disjoint_cascadeStart_enlarge_meet :
    Disjoint (C.cascadeStart hk Ω R) (enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) R)) :=
  sdiff_disjoint

/-- **Every value of the cascade lies in its start** `Ω_{n+1}^{∼-2} \ 𝖱'^∼`, whatever the failing
bonds. -/
theorem cascadeRegion_subset_cascadeStart : C.cascadeRegion hk Ω R F ⊆ C.cascadeStart hk Ω R :=
  cascadeLimit_subset

theorem mem_bondsAtBoundary {Λ' : Finset (C.r (ord + 1) hk).Idx}
    {b : Fin 4 × Site (C.cellNum ord)} :
    b ∈ C.bondsAtBoundary hk Ω Λ' ↔
      b ∈ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) ∧
        b ∈ C.bondsMeeting ord hk.le ((C.r (ord + 1) hk).unionSites (enlarge Λ')) ∧
          b ∉ C.bondsWithin ord hk.le ((C.r (ord + 1) hk).unionSites Λ') := by
  simp only [bondsAtBoundary, mem_sdiff, mem_inter, and_assoc]

/-- The bonds of `𝖻^∂(Λ')` are bonds of `𝖻^*(Ω_{n+1})`. -/
theorem bondsAtBoundary_subset_stepStarBonds (Λ' : Finset (C.r (ord + 1) hk).Idx) :
    C.bondsAtBoundary hk Ω Λ' ⊆ C.stepStarBonds ord hk ((C.r (ord + 1) hk).unionSites Ω) :=
  fun _ hb ↦ (mem_bondsAtBoundary.1 hb).1

/-- **A stage of the cascade reads the failing bonds only on `𝖻^∂(Λ')`.** -/
theorem badOf_congr {F' : Finset (Fin 4 × Site (C.cellNum ord))}
    {Λ' : Finset (C.r (ord + 1) hk).Idx}
    (h : ∀ b ∈ C.bondsAtBoundary hk Ω Λ', b ∈ F ↔ b ∈ F') :
    C.badOf hk Ω F Λ' = C.badOf hk Ω F' Λ' := by
  have : C.bondsAtBoundary hk Ω Λ' ∩ F = C.bondsAtBoundary hk Ω Λ' ∩ F' := by
    ext b
    simp only [mem_inter]
    exact ⟨fun hb ↦ ⟨hb.1, (h b hb.1).1 hb.2⟩, fun hb ↦ ⟨hb.1, (h b hb.1).2 hb.2⟩⟩
  rw [badOf, badOf, this]

/-- **`lem:region-cascade`(i), the last clause**: no bond of `𝖻^∂(Λ_{n+1})` fails the second
test. -/
theorem notMem_of_mem_bondsAtBoundary_cascadeRegion {b : Fin 4 × Site (C.cellNum ord)}
    (hb : b ∈ C.bondsAtBoundary hk Ω (C.cascadeRegion hk Ω R F)) : b ∉ F := by
  intro hbF
  obtain ⟨-, hb₂, -⟩ := mem_bondsAtBoundary.1 hb
  have key : ∀ x ∈ (C.r (ord + 1) hk).unionSites (enlarge (C.cascadeRegion hk Ω R F)),
      (C.r (ord + 1) hk).cubeOf x ∈ C.badOf hk Ω F (C.cascadeRegion hk Ω R F) →
        False := fun x hx hbad ↦ by
    obtain ⟨P, hP, hPx⟩ := mem_enlarge.1 (mem_unionSites.1 hx)
    exact Finset.disjoint_left.1 disjoint_cascadeLimit_enlarge_bad hP
      (mem_enlarge.2 ⟨_, hbad, hPx.symm⟩)
  rcases Scales.mem_bondsMeeting.1 hb₂ with h | h
  · exact key _ h (Scales.mem_endCubes.2 ⟨b, mem_inter.2 ⟨hb, hbF⟩, Or.inl rfl⟩)
  · exact key _ h (Scales.mem_endCubes.2 ⟨b, mem_inter.2 ⟨hb, hbF⟩, Or.inr rfl⟩)

end CubeSystem

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) (hk : ord < C.k)

/-! ### The regions -/

/-- `Z'_n`: the cubes of `𝗋_{n+1}` which meet the region `Z_n` of large fields (a union of cubes
of `π_n`). -/
def Zp : Finset (C.r (ord + 1) hk).Idx :=
  meet (C.pi ord hk.le) (C.r (ord + 1) hk) (ℓ.largeCubes ord hk.le)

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

variable {P} in
/-- The points `𝖯¹` of the gauge fixing are the points of `T^{(n+1)}` in `D₂`
(`def:step-regions`(ii)). -/
theorem gaugePoints_eq_pointsIn :
    ℓ.gaugePoints hk P =
      (C.cells (ord + 1) hk).pointsIn ((C.r (ord + 1) hk).unionSites (ℓ.D₂ hk P)) :=
  rfl

/-- **The points `𝖯¹ \ Ω_{n+1}`** (Core, `def:step-weights`(i)): the points of `T^{(n+1)}` in `D₂`
whose cells do not lie in a region `Ω` (for `Ω = Ω_{n+1}`). -/
def gaugePointsOff (Ω : Finset (C.r (ord + 1) hk).Idx) : Finset (C.cells (ord + 1) hk).Idx :=
  (ℓ.gaugePoints hk P).filter fun y ↦
    (C.cells (ord + 1) hk).centre y ∉ (C.r (ord + 1) hk).unionSites Ω

/-- `D₃ = D₂^{∼-1}` (Core, `def:step-regions`(iii)). -/
def D₃ : Finset (C.r (ord + 1) hk).Idx := shrink 1 (ℓ.D₂ hk P)

/-- `Ω_{n+1} = 𝕋 \ (𝖰'^{∼2} ∪ (𝕋 \ D₂)^{∼3})` (Core, `eq:new-omega`). -/
def newΩ : Finset (C.r (ord + 1) hk).Idx :=
  (enlargeIter 2 (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) Q) ∪ enlargeIter 3 (ℓ.D₂ hk P)ᶜ)ᶜ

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
(Core, the remark after `def:step-regions`). -/
theorem distGE_newΩ_Z :
    DistGE (8 * C.M * C.R (ord + 1) * C.L ^ (ord + 1))
      ((C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q)) (ℓ.Z ord) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 8) (X := ℓ.newΩ hk P Q) fun c hc c' hc' =>
    ℓ.not_near_eight hk hc hc'
  rw [C.r_side hk, ← mul_assoc, ← mul_assoc] at h
  exact h.mono le_rfl Subset.rfl (ℓ.Z_subset_unionSites_Zp hk)

/-- `Ω^∼_{n+1}` lies in `Λ_n`: the cubes of `Ω_{n+1}` are not within eight cubes of `Z'_n`. -/
theorem unionSites_enlarge_newΩ_subset_Λ :
    (C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q)) ⊆ ℓ.Λ ord := fun x hx ↦
  by_contra fun hxΛ ↦ by
    obtain ⟨c, hc, hcx⟩ := mem_enlarge.1 (mem_unionSites.1 hx)
    exact ℓ.not_near_eight hk hc
      (mem_unionSites.1 (ℓ.Z_subset_unionSites_Zp hk (mem_compl.2 hxΛ))) (hcx.mono (by omega))

/-- `Ω_{n+1}` lies in `Λ_n`. -/
theorem unionSites_newΩ_subset_Λ :
    (C.r (ord + 1) hk).unionSites (ℓ.newΩ hk P Q) ⊆ ℓ.Λ ord :=
  (unionSites_mono (subset_enlarge _)).trans (ℓ.unionSites_enlarge_newΩ_subset_Λ hk)

/-- `Ω^∼_{n+1}` misses the sets `Y^{∼-6}` of the relic regions `(Y, n)`, which lie in `Z_n` (Core,
the proof of `thm:step-identity`: a relic region `(Y, n)` lies in `Z_n`, from which `Ω_{n+1}`
keeps the distance of the remark after `def:step-regions`). -/
theorem disjoint_relicCores_unionSites_enlarge_newΩ :
    Disjoint ℓ.relicCores ((C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q))) :=
  disjoint_left.2 fun _ hx hx' ↦
    mem_compl.1 (ℓ.relicCores_subset_Z hx) (ℓ.unionSites_enlarge_newΩ_subset_Λ hk hx')

/-- **The region of the test function of a label in `Ω^∼_{n+1}` is `Ω_n ∩ Ω^∼_{n+1}`** (Core, the
proof of `thm:step-identity`): the cubes of the sets `Y^{∼-6}` which `χ_n(Ω_n)` omits lie in
`Ω_n \ Ω^∼_{n+1}`.  With the nesting of `𝗌_n` in `𝗋_{n+1}` this makes `χ_n(Ω_n)` the product of
the factor `χ_n(Ω_n \ Ω^∼_{n+1})` of `eq:step-identity`, on the region
`ℓ.densityTestRegion \ Ω^∼_{n+1}`, and of the test function `χ_n(Ω^∼_{n+1})` of the cubes of `𝗌_n`
in `Ω^∼_{n+1}`, whose factors the step removes by `lem:old-tests`(i)
(`HistoryTests.labelTest_eq_regionTest_sdiff_mul_regionTest`). -/
theorem densityTestRegion_inter_unionSites_enlarge_newΩ :
    ℓ.densityTestRegion ∩ (C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q)) =
      ℓ.Ω ord ∩ (C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q)) := by
  rw [densityTestRegion, sdiff_inter_right_comm, sdiff_eq_left]
  exact (ℓ.disjoint_relicCores_unionSites_enlarge_newΩ hk).symm.mono_left inter_subset_right

/-- **`Ω^∼_{n+1}` lies in the region of the test function of a label** (Core, the proof of
`thm:step-identity`): it lies in `Λ_n ⊆ Ω_n` and misses the sets `Y^{∼-6}` of the relic regions
`(Y, n)`, so that the test function `χ_n(Ω_n)` of `def:density` has all the cubes of `𝗌_n` in
`Ω^∼_{n+1}` among its cubes. -/
theorem unionSites_enlarge_newΩ_subset_densityTestRegion :
    (C.r (ord + 1) hk).unionSites (enlarge (ℓ.newΩ hk P Q)) ⊆ ℓ.densityTestRegion :=
  subset_sdiff.2 ⟨(ℓ.unionSites_enlarge_newΩ_subset_Λ hk).trans (ℓ.Λ_subset_Ω ord),
    (ℓ.disjoint_relicCores_unionSites_enlarge_newΩ hk).symm⟩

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

/-! ### The regions of a step -/

section NewRegions

/-- **The regions `Ω_{n+1}` of a step** (Core, `eq:new-omega`, `thm:step-identity`): the regions
`Label.newΩ 𝖯 𝖰` of the unions `𝖯` of cubes of `𝗌_{n+1}` in `D₁` and `𝖰` in `D₃`, as sets of
cubes of `𝗋_{n+1}`.  The first sum of `eq:step-identity` runs over them. -/
def newRegions : Finset (Finset (C.r (ord + 1) hk).Idx) :=
  (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₁ hk)).powerset.biUnion fun P ↦
    (refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₃ hk P)).powerset.image fun Q ↦
      ℓ.newΩ hk P Q

variable {ℓ hk}

theorem mem_newRegions {Ω : Finset (C.r (ord + 1) hk).Idx} :
    Ω ∈ ℓ.newRegions hk ↔ ∃ P ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₁ hk),
      ∃ Q ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₃ hk P), ℓ.newΩ hk P Q = Ω := by
  simp [newRegions]

variable (ℓ hk) in
theorem newΩ_mem_newRegions {P Q : Finset (C.s (ord + 1) hk).Idx}
    (hP : P ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₁ hk))
    (hQ : Q ⊆ refine (C.s (ord + 1) hk) (C.r (ord + 1) hk) (ℓ.D₃ hk P)) :
    ℓ.newΩ hk P Q ∈ ℓ.newRegions hk :=
  mem_newRegions.2 ⟨P, hP, Q, hQ, rfl⟩

/-- Every point of a region `Ω_{n+1}` of a step has an `ℓ^∞`-distance of at least
`8 M R_{n+1} a_{n+1}` from `Z_n` (Core, the remark after `def:step-regions`; `distGE_newΩ_Z`). -/
theorem distGE_Z_of_mem_newRegions {Ω : Finset (C.r (ord + 1) hk).Idx}
    (hΩ : Ω ∈ ℓ.newRegions hk) :
    DistGE (8 * C.M * C.R (ord + 1) * C.L ^ (ord + 1)) ((C.r (ord + 1) hk).unionSites Ω)
      (ℓ.Z ord) := by
  obtain ⟨P, -, Q, -, rfl⟩ := mem_newRegions.1 hΩ
  exact ℓ.distGE_newΩ_Z hk

/-- A region `Ω_{n+1}` of a step lies in `Λ_n` (`unionSites_newΩ_subset_Λ`). -/
theorem unionSites_subset_Λ_of_mem_newRegions {Ω : Finset (C.r (ord + 1) hk).Idx}
    (hΩ : Ω ∈ ℓ.newRegions hk) : (C.r (ord + 1) hk).unionSites Ω ⊆ ℓ.Λ ord := by
  obtain ⟨P, -, Q, -, rfl⟩ := mem_newRegions.1 hΩ
  exact ℓ.unionSites_newΩ_subset_Λ hk

end NewRegions

/-! ### The choices of a term of the step -/

/-- The data which determine the regions of a term of the step `n + 1`: the region `Ω_{n+1}`, the
union `𝖱` of cubes of `𝗌_{n+1}` in `Ω_{n+1}^{∼-1}` over which the decomposition of (v) sums, and,
for the cascade of (vi), the set of the bonds of `T^{(n)}` at which the fluctuation field fails
the second test, `g_n ‖A(b)‖ ≥ ϑ_n / K_m` (`CoreLean.WilsonLoop.failingBonds`).

The sets `𝖯`, `𝖰` of the decompositions of (i) and (iii) enter the regions of the term only
through `Ω_{n+1} = Ω(𝖯, 𝖰)` (`eq:new-omega`), and the region is a field: every object of the term
(the label of the step, `Ψ_{n+1}`, `𝒜'`, the terms of `eq:step-term`) is a function of
`(Ω_{n+1}, 𝖱, Λ_{n+1})`, as in the Core (`def:step-operation`: "fix `Ω_{n+1}` and `𝖱`").  The
sum over the pairs `(𝖯, 𝖰)` with a given region is the factor `ζ(Ω^c_{n+1})`
(`HistoryTests.stepZeta`), which reads no choice.

The cascade reads `fail` only on the sets `𝖻^∂(Λ^{(i)})` of its stages, so that distinct choices
give the same label (`CubeSystem.badOf_congr`): the map from choices to labels is many-to-one.  A
sum over the terms of a step runs over the regions `Λ_{n+1}` (`CubeSystem.regionIndicator`,
`1 = Σ_Λ 𝟏_Λ`), never over `StepChoice`. -/
@[ext]
structure StepChoice where
  /-- The region `Ω_{n+1}` of the term. -/
  region : ℓ.newRegions hk
  /-- The cubes where the test (v) of the fluctuation field fails. -/
  R : Finset (C.s (ord + 1) hk).Idx
  /-- The cubes of `𝖱` are cubes of `Ω_{n+1}^{∼-1}` (Core, `def:step-regions`(v)). -/
  R_subset : R ⊆ C.innerCubes hk region
  /-- The bonds of `T^{(n)}` at which the fluctuation field fails the second test of (vi).  The
  cascade reads them on the sets `𝖻^∂(Λ^{(i)})` only: the bonds of `fail` off these sets are not
  read, and choices which differ there form the same label. -/
  fail : Finset (Fin 4 × Site (C.cellNum ord))

namespace StepChoice

variable {ℓ hk} (σ : ℓ.StepChoice hk)

/-- The set `𝖱` of a choice consists of cubes of `Ω^{∼-1}_{n+1}`. -/
@[simp]
theorem R_inter_innerCubes : σ.R ∩ C.innerCubes hk σ.region = σ.R :=
  inter_eq_left.2 σ.R_subset

/-- The cubes removed by a stage of the cascade of the term (`CubeSystem.badOf`). -/
def bad : Finset (C.r (ord + 1) hk).Idx → Finset (C.r (ord + 1) hk).Idx :=
  C.badOf hk σ.region σ.fail

/-- `Λ_{n+1}`: the final value of the cascade started at `Λ^{(0)}`, with the filling of the cubes
of complements in cubes of side `100 M R_{n+1} a_{n+1}` (Core, `def:step-regions`(vi);
`CubeSystem.cascadeRegion`). -/
noncomputable def newΛ : Finset (C.r (ord + 1) hk).Idx :=
  C.cascadeRegion hk σ.region σ.R σ.fail

/-- `Λ_{n+1}` is the final value of the cascade of the term, started at `Λ^{(0)}`. -/
theorem newΛ_eq_cascadeLimit :
    σ.newΛ = cascadeLimit 100 σ.bad (C.cascadeStart hk σ.region σ.R) :=
  rfl

/-- `S_{n+1} = (Ω_{n+1} \ Ω_{n+1}^{∼-1}) ∪ 𝖱` (Core, `eq:new-s`), as a set of sites. -/
def newS : Finset (Site C.size) :=
  (C.r (ord + 1) hk).unionSites (↑σ.region \ shrink 1 ↑σ.region) ∪
    (C.s (ord + 1) hk).unionSites σ.R

theorem newΛ_subset_cascadeStart : σ.newΛ ⊆ C.cascadeStart hk σ.region σ.R :=
  CubeSystem.cascadeRegion_subset_cascadeStart

theorem newΛ_subset_shrink_two : σ.newΛ ⊆ shrink 2 ↑σ.region :=
  σ.newΛ_subset_cascadeStart.trans C.cascadeStart_subset_shrink_two

theorem newΛ_subset_region : σ.newΛ ⊆ σ.region :=
  σ.newΛ_subset_shrink_two.trans (shrink_subset 2 _)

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
      ((C.r (ord + 1) hk).unionSites
        (σ.bad (cascade 100 σ.bad (C.cascadeStart hk σ.region σ.R) i)))
      ((C.r (ord + 1) hk).unionSites σ.newΛ) := by
  have h := (C.r (ord + 1) hk).distGE_unionSites (r := 1)
    (X := σ.bad (cascade 100 σ.bad (C.cascadeStart hk σ.region σ.R) i)) (Y := σ.newΛ)
    fun c hc c' hc' hn =>
    Finset.disjoint_left.1 (disjoint_enlarge_cascadeLimit_bad (w := 100) (bad := σ.bad) i)
      (mem_enlarge.2 ⟨c', hc', hn.symm⟩) hc
  rwa [one_mul] at h

theorem isUnion_newS : (C.s (ord + 1) hk).IsUnion σ.newS :=
  ((isUnion_unionSites _).of_dvd (C.s_side_dvd_r hk)).union (isUnion_unionSites _)

theorem unionSites_R_subset :
    (C.s (ord + 1) hk).unionSites σ.R ⊆
      (C.r (ord + 1) hk).unionSites (shrink 1 ↑σ.region) := by
  rw [← unionSites_refine (C.s_side_dvd_r hk)]
  exact unionSites_mono σ.R_subset

theorem newS_subset_region : σ.newS ⊆ (C.r (ord + 1) hk).unionSites σ.region :=
  union_subset (unionSites_mono sdiff_subset)
    (σ.unionSites_R_subset.trans (unionSites_mono (shrink_subset 1 _)))

theorem disjoint_newS_newΛ :
    Disjoint σ.newS ((C.r (ord + 1) hk).unionSites σ.newΛ) := by
  have hΛ : σ.newΛ ⊆ shrink 1 ↑σ.region :=
    σ.newΛ_subset_shrink_two.trans (shrink_anti_left (by omega) _)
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
    exact Finset.disjoint_left.1 C.disjoint_cascadeStart_enlarge_meet
      (σ.newΛ_subset_cascadeStart (mem_unionSites.1 hx')) (mem_unionSites.1 (h1 hx))

/-- The choice of a step with the region `Ω(∅, ∅)`, `𝖱 = ∅` and no failing bonds. -/
instance : Inhabited (ℓ.StepChoice hk) :=
  ⟨⟨⟨_, ℓ.newΩ_mem_newRegions hk (empty_subset _) (empty_subset _)⟩, ∅, empty_subset _, ∅⟩⟩

section setR

variable (R : Finset (C.s (ord + 1) hk).Idx)

/-- **A choice of a step with another set `𝖱`**: the cubes of `R` in `Ω^{∼-1}_{n+1}` in the place
of the set `𝖱` of the choice `σ`; the region `Ω_{n+1}` is that of `σ` (`StepChoice.region_setR`). -/
def setR : ℓ.StepChoice hk :=
  ⟨σ.region, R ∩ C.innerCubes hk σ.region, inter_subset_right, σ.fail⟩

@[simp] theorem region_setR : (σ.setR R).region = σ.region := rfl

@[simp] theorem setR_fail : (σ.setR R).fail = σ.fail := rfl

variable {R} in
/-- For a set `R` of cubes of `Ω^{∼-1}_{n+1}` the set `𝖱` of `σ.setR R` is `R`. -/
theorem setR_R (hR : R ⊆ C.innerCubes hk σ.region) : (σ.setR R).R = R :=
  inter_eq_left.2 hR

variable {R} in
/-- For a set `R` of cubes of `Ω^{∼-1}_{n+1}`, `S_{n+1}` of `σ.setR R` is
`(Ω_{n+1} \ Ω^{∼-1}_{n+1}) ∪ R` (`eq:new-s`). -/
theorem newS_setR (hR : R ⊆ C.innerCubes hk σ.region) :
    (σ.setR R).newS = (C.r (ord + 1) hk).unionSites
      (↑σ.region \ shrink 1 ↑σ.region) ∪
        (C.s (ord + 1) hk).unionSites R := by
  rw [newS, σ.setR_R hR, region_setR]

end setR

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
choices `σ` of a term (Core, the remark after `def:step-regions`): it extends the label
by `Ω_{n+1}`, `Λ_{n+1}`, `S_{n+1}` and keeps its relic regions.  The condition
`27 < 8 L R_{n+1}` gives the separation `27` (the Core assumes `R_{n+1} ≥ L`). -/
noncomputable def step (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (ord + 1)) :
    Label C (ord + 1) where
  ord_le := hk
  Ω := Function.update ℓ.Ω (ord + 1) ((C.r (ord + 1) hk).unionSites σ.region)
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
      exact unionSites_mono σ.newΛ_subset_region
    · simp only [Function.update_of_ne h]; exact ℓ.Λ_subset_Ω j
  Ω_succ_subset_Λ j := by
    rcases eq_or_ne j ord with rfl | h
    · rw [Function.update_self, Function.update_of_ne (by omega)]
      exact ℓ.unionSites_subset_Λ_of_mem_newRegions σ.region.2
    · rcases eq_or_ne j (ord + 1) with rfl | h'
      · rw [Function.update_of_ne (by omega), ℓ.Ω_of_lt _ (by omega)]
        exact empty_subset _
      · rw [Function.update_of_ne (by omega), Function.update_of_ne h']
        exact ℓ.Ω_succ_subset_Λ j
  sep j hj hjo := by
    rcases eq_or_ne j ord with rfl | h
    · rw [Function.update_self, Function.update_of_ne (by omega)]
      exact (ℓ.distGE_Z_of_mem_newRegions σ.region.2).symm.mono (arith_sep hLR)
        (ℓ.compl_Ω_subset_Z j) Subset.rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ℓ.sep j hj (by omega)
  isUnion_S j hj := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · rw [Function.update_self]; exact σ.isUnion_newS
    · rw [Function.update_of_ne h]; exact ℓ.isUnion_S j (by omega)
  S_subset_Ω j := by
    rcases eq_or_ne j (ord + 1) with rfl | h
    · simp only [Function.update_self]; exact σ.newS_subset_region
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
    (ℓ.step σ hLR).Ω (ord + 1) = (C.r (ord + 1) hk).unionSites σ.region :=
  Function.update_self ..

theorem step_Λ_succ : (ℓ.step σ hLR).Λ (ord + 1) = (C.r (ord + 1) hk).unionSites σ.newΛ :=
  Function.update_self ..

theorem step_S_succ : (ℓ.step σ hLR).S (ord + 1) = σ.newS := Function.update_self ..

theorem step_Ω_of_ne {j : ℕ} (hj : j ≠ ord + 1) : (ℓ.step σ hLR).Ω j = ℓ.Ω j :=
  Function.update_of_ne hj ..

theorem step_Λ_of_ne {j : ℕ} (hj : j ≠ ord + 1) : (ℓ.step σ hLR).Λ j = ℓ.Λ j :=
  Function.update_of_ne hj ..

/-- A step maps separated labels to separated labels (Core, the paragraph on separated labels
after `def:label`: "a step places its new domain at this distance from the region of large fields
of its label"). -/
theorem step_separated (h : ℓ.Separated) : (ℓ.step σ hLR).Separated := by
  intro j hj hjo
  rcases eq_or_ne j ord with rfl | hne
  · rw [Z, step_Ω_succ, step_Λ_of_ne _ _ (by omega)]
    exact ℓ.distGE_Z_of_mem_newRegions σ.region.2
  · rw [Z, step_Ω_of_ne _ _ (by omega), step_Λ_of_ne _ _ (by omega)]
    exact h j hj (by omega)

/-- A step keeps confined relic regions confined (Core, `lem:relic-reach`(i), for the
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
      refine (ℓ.distGE_Z_of_mem_newRegions σ.region.2).mono ?_ Subset.rfl hX
      have : C.M * C.R (ord + 1) * C.L ^ (ord + 1) ≤
          8 * (C.M * C.R (ord + 1) * C.L ^ (ord + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      simpa only [mul_assoc] using this
    · rw [step_Ω_of_ne _ _ hne]
      exact h.2 p hp' i hpi (by omega)

/-! ### The regions of a step and the sequences of its new labels -/

section StepSeq

/-- The points `𝖯¹` at `𝖯 = ∅` are the points of `T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n`. -/
theorem mem_gaugePoints_empty {y : (C.cells (ord + 1) hk).Idx} :
    y ∈ ℓ.gaugePoints hk ∅ ↔ (C.cells (ord + 1) hk).centre y ∈
      (C.r (ord + 1) hk).unionSites (enlargeIter 5 (ℓ.Zp hk))ᶜ := by
  simp [gaugePoints, D₂, meet_empty, enlarge_empty]

/-- The points `𝖯¹` of a set `𝖯` are points of `T^{(n+1)}` in `𝕋 \ Z'^{∼5}_n`. -/
theorem gaugePoints_subset_gaugePoints_empty (P : Finset (C.s (ord + 1) hk).Idx) :
    ℓ.gaugePoints hk P ⊆ ℓ.gaugePoints hk ∅ := fun y hy ↦ by
  rw [mem_gaugePoints_empty]
  refine unionSites_mono (compl_subset_compl.2 (subset_union_right
    (s₁ := enlarge (meet (C.s (ord + 1) hk) (C.r (ord + 1) hk) P)))) ?_
  simpa [gaugePoints, D₂] using hy

variable (ℓ) (hLR : 27 < 8 * C.L * C.R (ord + 1))

/-- The domains of the label of a step are those of the label with the region of the choice as
the domain of the order `n + 1`. -/
theorem toDomainSeq_step_Ω (σ : ℓ.StepChoice hk) :
    (ℓ.step σ hLR).toDomainSeq.Ω =
      Function.update ℓ.Ω (ord + 1) ((C.r (ord + 1) hk).unionSites σ.region) :=
  rfl

/-- **The sequence of domains of a step to the region `Ω_{n+1}`** (Core, `def:step-setting`): the
domains `Ω_j` of the label for `j ≠ n + 1` and `Ω_{n+1}`, with the block size `M` and the separation
`27`.  It is the sequence of the label formed by every choice with the region `Ω_{n+1}`
(`Label.toDomainSeq_step`), and depends on the region only, while the labels of two such choices
differ in `Λ_{n+1}` and `S_{n+1}`: the objects of a step which read its sequence only are indexed
by the region through it. -/
noncomputable def stepSeq (Ω : ℓ.newRegions hk) : DomainSeq C.toScales C.eM C.eM_le_mT 27 :=
  (ℓ.step ⟨Ω, ∅, empty_subset _, ∅⟩ hLR).toDomainSeq.copy
    (Function.update ℓ.Ω (ord + 1) ((C.r (ord + 1) hk).unionSites Ω)) rfl

variable {ℓ hLR}

theorem stepSeq_Ω (Ω : ℓ.newRegions hk) :
    (ℓ.stepSeq hLR Ω).Ω = Function.update ℓ.Ω (ord + 1) ((C.r (ord + 1) hk).unionSites Ω) :=
  rfl

@[simp]
theorem stepSeq_Ω_succ (Ω : ℓ.newRegions hk) :
    (ℓ.stepSeq hLR Ω).Ω (ord + 1) = (C.r (ord + 1) hk).unionSites Ω :=
  Function.update_self ..

theorem stepSeq_Ω_of_ne (Ω : ℓ.newRegions hk) {j : ℕ} (hj : j ≠ ord + 1) :
    (ℓ.stepSeq hLR Ω).Ω j = ℓ.Ω j :=
  Function.update_of_ne hj ..

/-- The sequence of a step has no domain of the order `ord + 2`. -/
@[simp]
theorem stepSeq_Ω_add_two (Ω : ℓ.newRegions hk) : (ℓ.stepSeq hLR Ω).Ω (ord + 2) = ∅ := by
  rw [stepSeq_Ω_of_ne Ω (by omega), ℓ.Ω_of_lt _ (by omega)]

/-- **The sequence of the label of a step is the sequence of its region.** -/
theorem toDomainSeq_step (σ : ℓ.StepChoice hk) :
    (ℓ.step σ hLR).toDomainSeq = ℓ.stepSeq hLR σ.region :=
  DomainSeq.ext (toDomainSeq_step_Ω ℓ hLR σ)

/-- Two choices with the same region have the same sequence. -/
theorem toDomainSeq_step_eq_of_region_eq {σ τ : ℓ.StepChoice hk} (h : σ.region = τ.region) :
    (ℓ.step σ hLR).toDomainSeq = (ℓ.step τ hLR).toDomainSeq := by
  rw [toDomainSeq_step, toDomainSeq_step, h]

/-- A choice with another set `𝖱` has the same sequence. -/
theorem toDomainSeq_step_setR (σ : ℓ.StepChoice hk) (R : Finset (C.s (ord + 1) hk).Idx) :
    (ℓ.step (σ.setR R) hLR).toDomainSeq = (ℓ.step σ hLR).toDomainSeq :=
  toDomainSeq_step_eq_of_region_eq (σ.region_setR R)

end StepSeq

end Label

end WilsonLoop

end CoreLean
