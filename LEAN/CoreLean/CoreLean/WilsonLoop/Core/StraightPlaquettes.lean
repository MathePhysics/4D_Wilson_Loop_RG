module

public import CoreLean.WilsonLoop.Core.AveragesRegularData
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.FreeData

/-!
# The plaquettes of a straight extension

The data of the minimisers `U_{j,□}(V)` and `U_{n,Z}(V)` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:cube-minimiser`, `sec:free-data`) consist of the
averages of the straight extension of a field `V` of `T^{(n)}`.  The Core uses several times that
"its plaquettes are trivial or plaquettes of `V`" (the remark after `def:cube-minimiser`; the
proofs of `lem:old-tests`, `prop:free-data`, `prop:box-general`(i) and `lem:localised-background`),
so that the data are regular with the constant which bounds the plaquettes of `V`.  This file
proves it.

## Main statements

* `CoreLean.WilsonLoop.plaq_gridExt`: a plaquette of the straight extension of `V` relative to a
  grid of cubes is trivial, or its four corners lie in four cubes, the corners of a plaquette of
  `V`, and it is that plaquette of `V`.
* `CoreLean.WilsonLoop.plaqDev_gridExt_le_of_plaquettesIn`: so its plaquettes are bounded by those of `V`.
* `CoreLean.WilsonLoop.Scales.PlaqSmallOn.isRegularData_averages_straightExt`,
  `CoreLean.WilsonLoop.Scales.PlaqSmallOn.isRegularData_cubeData`: if the plaquettes of `V` in a
  union `W` of cells of `T^{(n)}` are at most `ε`, the averages of the straight extension of `V`
  are data regular on `W` with the constant `ε`, for every sequence of domains of the order `n`.

## References

* Core, `def:cube-minimiser` and the remark after it, `def:regular-data`, `prop:free-data`,
  `prop:box-general`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The plaquettes of a straight extension relative to a grid -/

section GridExt

variable {G : GaugeGroup N} {n : ℕ} [NeZero n] (g : CubeGrid n)

omit [NeZero n] in
/-- On a bond inside a cube the straight extension is `1`. -/
theorem gridExt_of_eq (V : GField G g.num) {μ : Fin 4} {x : Site n}
    (h : g.cubeOf x = g.cubeOf (x + unit n μ)) : gridExt g V μ x = 1 := by
  simp [gridExt, h]

omit [NeZero n] in
/-- On a bond between two cubes the straight extension is the value of the field at the bond from
the cube of the first end. -/
theorem gridExt_of_ne (V : GField G g.num) {μ : Fin 4} {x : Site n}
    (h : g.cubeOf x ≠ g.cubeOf (x + unit n μ)) : gridExt g V μ x = V μ (g.cubeOf x) := by
  simp [gridExt, h]

omit [NeZero n] in
/-- A step in a direction `μ` does not change the coordinates `σ ≠ μ` of the cube of a site. -/
theorem CubeGrid.cubeOf_add_unit_apply_of_ne (x : Site n) {μ σ : Fin 4} (h : σ ≠ μ) :
    g.cubeOf (x + unit n μ) σ = g.cubeOf x σ := by
  simp [CubeGrid.cubeOf, unit, Pi.single_eq_of_ne h]

omit [NeZero n] in
/-- **Whether a bond leaves its cube depends on the coordinate of its direction only**: a step
in another direction `ν ≠ μ` does not change it. -/
theorem CubeGrid.cubeOf_add_unit_add_unit_eq_iff (x : Site n) {μ ν : Fin 4} (h : μ ≠ ν) :
    g.cubeOf (x + unit n ν) = g.cubeOf (x + unit n ν + unit n μ) ↔
      g.cubeOf x = g.cubeOf (x + unit n μ) := by
  have key : ∀ y : Site n, g.cubeOf y = g.cubeOf (y + unit n μ) ↔
      blockIdx g.side g.num (y μ) = blockIdx g.side g.num (y μ + 1) := fun y ↦ by
    refine ⟨fun hy ↦ by simpa [CubeGrid.cubeOf, unit] using congrFun hy μ,
      fun hy ↦ funext fun σ ↦ ?_⟩
    rcases eq_or_ne σ μ with rfl | hσ
    · simpa [CubeGrid.cubeOf, unit] using hy
    · exact (g.cubeOf_add_unit_apply_of_ne y hσ).symm
  rw [key, key]
  simp [unit, Pi.single_eq_of_ne h]

/-- **The plaquettes of a straight extension are trivial or plaquettes of the field** (Core, the
remark after `def:cube-minimiser`, and the proofs of `prop:free-data` and `prop:box-general`(i):
"its plaquettes are trivial or plaquettes of `V`").  For the straight extension of `V` relative to
a grid of cubes, the plaquette `p_{μν}(x)` is `1` if one of its sides stays in a cube; otherwise
its corners lie in the four cubes which are the corners of the plaquette `p_{μν}(c)` of `V`, `c`
the cube of `x`, and it is this plaquette of `V`. -/
theorem plaq_gridExt (V : GField G g.num) (x : Site n) (μ ν : Fin 4) :
    plaq (gridExt g V).toConfig μ ν x = 1 ∨
      (plaqCorners (g.cubeOf x) μ ν = (plaqCorners x μ ν).image g.cubeOf ∧
        plaq (gridExt g V).toConfig μ ν x = plaq V.toConfig μ ν (g.cubeOf x)) := by
  rcases eq_or_ne μ ν with rfl | hμν
  · exact Or.inl (LatticePaths.plaq_self _ _)
  have hνμ := g.cubeOf_add_unit_add_unit_eq_iff x hμν
  have hμν' := g.cubeOf_add_unit_add_unit_eq_iff x hμν.symm
  simp only [plaq_eq, GField.toConfig_apply]
  by_cases hμ : g.cubeOf x = g.cubeOf (x + unit n μ) <;>
    by_cases hν : g.cubeOf x = g.cubeOf (x + unit n ν)
  · left
    rw [gridExt_of_eq g V hμ, gridExt_of_eq g V hν, gridExt_of_eq g V (hμν'.2 hν),
      gridExt_of_eq g V (hνμ.2 hμ)]
    simp
  · left
    rw [gridExt_of_eq g V hμ, gridExt_of_ne g V hν, gridExt_of_ne g V (mt hμν'.1 hν),
      gridExt_of_eq g V (hνμ.2 hμ), ← hμ]
    simp
  · left
    rw [gridExt_of_ne g V hμ, gridExt_of_eq g V hν, gridExt_of_eq g V (hμν'.2 hν),
      gridExt_of_ne g V (mt hνμ.1 hμ), ← hν]
    simp
  · right
    have eμ := (g.cubeOf_add_unit x μ).resolve_left (Ne.symm hμ)
    have eν := (g.cubeOf_add_unit x ν).resolve_left (Ne.symm hν)
    have eμν : g.cubeOf (x + unit n μ + unit n ν) = g.cubeOf x + unit g.num μ + unit g.num ν := by
      rw [(g.cubeOf_add_unit _ ν).resolve_left (Ne.symm (mt hμν'.1 hν)), eμ]
    refine ⟨by simp only [plaqCorners, image_insert, image_singleton, eμ, eν, eμν], ?_⟩
    rw [gridExt_of_ne g V hμ, gridExt_of_ne g V hν, gridExt_of_ne g V (mt hμν'.1 hν),
      gridExt_of_ne g V (mt hνμ.1 hμ), eμ, eν]

/-- **The plaquettes of a straight extension are bounded by those of the field** (`plaq_gridExt`):
if `|V(∂p') - 1| ≤ ε` for the positive plaquettes `p'` with corners in a set `E` of cubes, with
`ε ≥ 0`, then the plaquettes of the straight extension whose corners lie in cubes of `E` are at
most `ε`. -/
theorem plaqDev_gridExt_le_of_plaquettesIn {V : GField G g.num} {E : Finset g.Idx} {ε : ℝ} (hε : 0 ≤ ε)
    (hV : ∀ p ∈ plaquettesIn E, (plaqDev V p : ℝ) ≤ ε) {x : Site n} {μ ν : Fin 4}
    (hx : ∀ y ∈ plaqCorners x μ ν, g.cubeOf y ∈ E) :
    (plaqDev (gridExt g V) (x, μ, ν) : ℝ) ≤ ε := by
  rcases plaq_gridExt g V x μ ν with h | ⟨hc, h⟩
  · simpa only [coe_plaqDev, h, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero] using hε
  · have := plaqDev_le_of_forall_mem_plaquettesIn hε hV (x := g.cubeOf x) (μ := μ) (ν := ν)
      (hc ▸ image_subset_iff.2 hx)
    simpa only [coe_plaqDev, h] using this

end GridExt

/-! ### The data of the averages of a field -/

section Averages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)

variable {n : ℕ} {hn : n ≤ S.k} {W : Finset (Site S.size)} {V : GField G (S.cellNum n)} {ε : ℝ}

/-- **The averages of the straight extension of a field with small plaquettes are regular data**
(Core, the proofs of `prop:free-data` and `prop:box-general`(i): "the data consist of averages of
the straight extension of `V`, so that its plaquettes are trivial or plaquettes of `V`; it is
regular with the constant `ε`").  Let `W` be a union of cells of `T^{(n)}` and `V` a field of
`T^{(n)}` whose plaquettes in `W` are at most `ε ≥ 0`.  Then the data `M^i(Q^{s*}_n V)` are
regular on `W` with the constant `ε`, for every sequence of domains of the order `n`
(`Ω_{n+1} = ∅`). -/
theorem Scales.PlaqSmallOn.isRegularData_averages_straightExt (hV : S.PlaqSmallOn n hn W ε V)
    (hε : 0 ≤ ε) (hW : (S.cells n hn).IsUnion W) (hΩ : D.Ω (n + 1) = ∅) :
    IsRegularData hr D W (Data.averages hr (straightExt S n hn V)) ε := by
  intro j hj p hp hpW
  rcases Nat.lt_or_ge n j with hnj | hjn
  · obtain ⟨x, -, hx⟩ := (D.mem_layerPlaquettes.1 hp).2.1
    exact absurd (hΩ ▸ D.Ω_anti hnj hx) (notMem_empty x)
  rw [dataPlaqField_averages, (fieldAverage_straightExt S hr hjn hn V).1]
  refine plaqDev_gridExt_le_of_plaquettesIn (S.cellsOn hjn hn) hε hV fun y hy ↦ ?_
  have hyW : (S.cells j hj).centre y ∈ W :=
    CubeGrid.mem_pointsIn.1 (Scales.plaqCorners_subset_pointsIn_iff.2 hpW hy)
  rw [Scales.cubeOf_cellsOn_eq_cubeOf_centre]
  exact CubeGrid.mem_pointsIn.2 (hW _ hyW (CubeGrid.centre_mem_sites _))

end Averages

section CubeData

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (D : DomainSeq C.toScales e he R) {n : ℕ}
  {hn : n ≤ C.k} {W : Finset (Site C.size)} {V : GField G (C.cellNum n)} {ε : ℝ}

/-- **The data of `U_{n,Z}(V)` are regular with the constant of the plaquettes of `V`** (Core, the
proof of `prop:box-general`(i)): `Scales.PlaqSmallOn.isRegularData_averages_straightExt` for the
data `cubeData` of a system of grids. -/
theorem Scales.PlaqSmallOn.isRegularData_cubeData (hV : C.PlaqSmallOn n hn W ε V) (hε : 0 ≤ ε)
    (hW : (C.cells n hn).IsUnion W) (hΩ : D.Ω (n + 1) = ∅) :
    IsRegularData hr D W (cubeData C hr n hn V) ε :=
  hV.isRegularData_averages_straightExt hr D hε hW hΩ

end CubeData

end WilsonLoop

end CoreLean
