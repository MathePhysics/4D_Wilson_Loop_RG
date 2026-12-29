module

public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.FluctuationGeometry

/-!
# The geometry of the fluctuation integral of a step — domains, `eq:domain-sum`, bond count

The fluctuation integral of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:fluctuation-data`, `def:fluctuation-activities`) lives on the bonds `S = 𝖻^*(Λ)` of the
lattice `T^{(n)}`, its potentials are indexed by the domains `Y ∈ 𝐃_n`, the connected unions of
cubes of the grid `π_n` (`def:localisation`(iv)), with their linear sizes `d_n(Y)`, and its marked
factors by sets `D_G` of cubes of `π_n`.  This file builds that cube geometry,
`Scales.stepGeometry`, on any grid `g` of the fine lattice and any set of bonds of any lattice
`T^{(j)}`, and proves for it the facts of the grid which the estimates of the activities use
(`FluctuationGeometry.IsCoreGeometry`): the sizes are nonnegative, `eq:domain-sum`, and the count
of the bonds in a union of cubes.

## Main definitions

* `CoreLean.WilsonLoop.Scales.stepGeometry`: the cube geometry of a step: the domains
  `Cubes.domains` of the grid with their cubes and their linear sizes `CubeGrid.linSize`, given
  sets `D_G` of cubes, and the cubes of the ends of the bonds.

## Main statements

* `CoreLean.WilsonLoop.Scales.isBondBounded_fluctuationGeometry`: a union of `k` cubes of side
  `t L^j` carries at most `4t⁴k` bonds of `T^{(j)}`, hence at most `8M⁴k` when `t⁴ ≤ 2M⁴`.
* `CoreLean.WilsonLoop.Scales.isCoreGeometry_stepGeometry`: the geometry of a step is a geometry
  of the Core's estimates (`IsCoreGeometry M κ c_dom`) for `κ ≥ κ_c` and `M` at least the side of
  the cubes in units of the spacing of `T^{(j)}`; `CubeSystem.isCoreGeometry_stepGeometry_pi`: on
  the grid `π_n` of a cube system, with the block size `M`.  So is the geometry with a sub-family
  of the domains or of the marks (`FluctuationGeometry.IsCoreGeometry.comapDomains`,
  `FluctuationGeometry.IsCoreGeometry.comapMarks`).

## Implementation notes

* **The domains.**  `𝐃_n` is the existing `Cubes.domains g.num`, a `Finset` of unions of cubes;
  the domains are its elements, `↥(Cubes.domains g.num)`, a finite type with decidable equality.
* **The bond count.**  The Core counts `(M + 1)⁴ ≤ 2M⁴` sites in a closed cube of side `M`, which
  needs `M ≥ 6`; `M` is large under `eq:activity-conditions` (`δ_I M ≥ 2¹⁷(κ₁ + 1)`), so the
  Core's argument is sound where it is used.  Here every point of `T^{(j)}` lies in exactly one
  cube of the grid (`CubeGrid.cubeOf`), a cube of side `M L^j` contains exactly `M⁴` of them
  (`CubeGrid.card_pointsIn_unionSites`), and `8M⁴#(X)` bounds the bonds in `X` for every `M ≥ 1`,
  even with `4` in the place of `8`: the more general count.
* **Rewriting.**  `Scales.stepGeometry` is a definition with `simps` projections;
  `Scales.stepGeometry_eq_fluctuationGeometry` rewrites it into `Scales.fluctuationGeometry`, whose
  API (`Scales.map_bondsIn_fluctuationGeometry`, `Scales.mem_endCubes_fluctuationGeometry`, …)
  then applies.

## References

* Core, `def:localisation`(i),(iii),(iv), `lem:cube-count`, `eq:domain-sum`,
  `def:fluctuation-data`, `def:fluctuation-activities`, the proof of `lem:activity-term` (the
  dimension of `E₁` and step D).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-! ### The bond count -/

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k} {g : CubeGrid S.size}
  {B₀ : Finset (Fin 4 × Site (S.cellNum j))} {ι 𝔊 : Type*} {domainCubes : ι → Finset g.Idx}
  {size : ι → ℝ} {markedCubes : 𝔊 → Finset g.Idx}

/-- **A union of `k` cubes carries at most `4` bonds of `S` per point of `T^{(j)}` in it.** -/
theorem card_bondsIn_fluctuationGeometry_le (X : Finset g.Idx) :
    #((S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).bondsIn X) ≤
      4 * #((S.cells j hj).pointsIn (g.unionSites X)) := by
  rw [← card_map, map_bondsIn_fluctuationGeometry]
  exact (card_le_card inter_subset_right).trans (card_bondsIn_le _)

/-- **The bond count of the proof of `lem:activity-term`**: when the side of the cubes of `g` is
`t L^j`, a multiple of the spacing of `T^{(j)}`, a union of `k` cubes carries at most `4t⁴k` bonds
of `S`, hence at most `8M⁴k` for every `M` with `t⁴ ≤ 2M⁴`.  The Core's grid `π_n`, with `j = n`,
has `t = M`. -/
theorem isBondBounded_fluctuationGeometry (hdvd : S.L ^ j ∣ g.side) {M : ℝ}
    (hM : ((g.side / S.L ^ j : ℕ) : ℝ) ^ 4 ≤ 2 * M ^ 4) :
    (S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).IsBondBounded M := by
  intro X
  have hcard : #((S.fluctuationGeometry j hj g B₀ domainCubes size markedCubes).bondsIn X) ≤
      4 * (#X * (g.side / S.L ^ j) ^ 4) :=
    (card_bondsIn_fluctuationGeometry_le X).trans_eq <| by
      rw [CubeGrid.card_pointsIn_unionSites (c := S.cells j hj) hdvd]
      rfl
  calc ((_ : Finset _).card : ℝ) ≤ 4 * (#X * (g.side / S.L ^ j) ^ 4 : ℕ) := by exact_mod_cast hcard
    _ = 4 * ((g.side / S.L ^ j : ℕ) : ℝ) ^ 4 * #X := by push_cast; ring
    _ ≤ 4 * (2 * M ^ 4) * #X := by gcongr
    _ = 8 * M ^ 4 * #X := by ring

/-! ### The geometry of a step -/

variable (S j hj g B₀) in
/-- **The cube geometry of the fluctuation integral of a step** (Core, `def:fluctuation-data`,
`def:fluctuation-activities`): on the bonds of a set `B₀` of positive bonds of `T^{(j)}` (the
Core's `S = 𝖻^*(Λ)` at `j = n`) and the cubes of a grid `g` of the fine lattice (the Core's
`π_n`), the domains are those of `𝐃`, the connected unions of cubes of `g` (`Cubes.domains`,
`def:localisation`(iv)), with their linear sizes `d(Y)` (`CubeGrid.linSize`), and the sets `D_G`
are the given unions of cubes.  The conditions of `def:fluctuation-data` which tie the data to
`Λ`, `D_G ⊂ Λ` (iii) and the potentials of the domains which meet `Λ` (ii), are left to the user
of the geometry, where the data are stated (`FluctuationGeometry.restrictDomains`,
`FluctuationGeometry.restrictMarks`). -/
@[simps! domainCubes size markedCubes endCubes]
noncomputable def stepGeometry (markedCubes : 𝔊 → Finset g.Idx) :
    FluctuationGeometry B₀ (Cubes.domains g.num) 𝔊 g.Idx :=
  S.fluctuationGeometry j hj g B₀ (↑) (fun Y ↦ g.linSize Y) markedCubes

variable (S j hj g B₀) in
/-- The geometry of a step is the geometry of the grid with the domains `𝐃` and their linear
sizes: the rewriting into the API of `Scales.fluctuationGeometry`. -/
theorem stepGeometry_eq_fluctuationGeometry (markedCubes : 𝔊 → Finset g.Idx) :
    S.stepGeometry j hj g B₀ markedCubes =
      S.fluctuationGeometry (ι := Cubes.domains g.num) j hj g B₀ (↑) (fun Y ↦ g.linSize Y)
        markedCubes :=
  rfl

/-- **The geometry of a step is proper** when the sets `D_G` are nonempty: the domains are
connected, hence nonempty. -/
theorem isProper_stepGeometry (hG : ∀ G, (markedCubes G).Nonempty) :
    (S.stepGeometry j hj g B₀ markedCubes).IsProper := by
  rw [stepGeometry_eq_fluctuationGeometry]
  exact isProper_fluctuationGeometry (fun Y ↦ (Cubes.mem_domains.1 Y.2).nonempty) hG

/-- **`eq:domain-sum` for the geometry of a step**: for `κ ≥ κ_c`, the sum of `e^{-κ d(Y)}` over
the domains through a cube is at most `c_dom = PolymerGrid.D7`. -/
theorem isDomainSummable_stepGeometry {κ : ℝ} (hκ : kappaC ≤ κ) :
    (S.stepGeometry j hj g B₀ markedCubes).IsDomainSummable κ PolymerGrid.D7 := by
  intro q
  refine le_of_eq_of_le ?_ (g.sum_exp_neg_linSize_le_D7 hκ q)
  simp only [stepGeometry_domainCubes, stepGeometry_size]
  rw [sum_filter, sum_filter]
  exact sum_coe_sort (Cubes.domains g.num) fun Y ↦
    if q ∈ Y then Real.exp (-(κ * g.linSize Y)) else 0

/-- **The geometry of a step is a geometry of the Core's estimates** (Core, `lem:activity-term`,
`lem:activity-sum`): the linear sizes are nonnegative; for `κ ≥ κ_c`, the sum of `e^{-κ d(Y)}`
over the domains through a cube is at most `c_dom` (`eq:domain-sum`); and when the side of the
cubes of `g` is `t L^j` with `t ≤ M`, a union of `k` cubes carries at most `8M⁴k` bonds.  The
Core's grid `π_n`, with `j = n`, has `t = M`, and its `κ ≥ κ₂` gives `κ ≥ κ_c`
(`kappaC_le_kappa2`). -/
theorem isCoreGeometry_stepGeometry (hdvd : S.L ^ j ∣ g.side) {M κ : ℝ}
    (hM : ((g.side / S.L ^ j : ℕ) : ℝ) ≤ M) (hκ : kappaC ≤ κ) :
    (S.stepGeometry j hj g B₀ markedCubes).IsCoreGeometry M κ PolymerGrid.D7 where
  nonnegSize Y := CubeGrid.linSize_nonneg _
  isBondBounded := by
    rw [stepGeometry_eq_fluctuationGeometry]
    exact isBondBounded_fluctuationGeometry hdvd <|
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hM 4).trans
        (le_mul_of_one_le_left (by positivity) one_le_two)
  isDomainSummable := isDomainSummable_stepGeometry hκ

end Scales

namespace CubeSystem

variable (C : CubeSystem) {n : ℕ} (hn : n ≤ C.k) (B₀ : Finset (Fin 4 × Site (C.cellNum n)))
  {𝔊 : Type*} (markedCubes : 𝔊 → Finset (C.pi n hn).Idx)

/-- **The geometry of a step on the grid `π_n` is a geometry of the Core's estimates with the
block size `M`** (Core, `lem:activity-term`): the cubes of `π_n` have the side `M L^n`, so that a
union of `k` of them carries at most `8M⁴k` bonds of `T^{(n)}`, and the sum of `e^{-κ d_n(Y)}` over
the domains `Y ∈ 𝐃_n` through a cube is at most `c_dom` for `κ ≥ κ_c`. -/
theorem isCoreGeometry_stepGeometry_pi {κ : ℝ} (hκ : kappaC ≤ κ) :
    (C.stepGeometry n hn (C.pi n hn) B₀ markedCubes).IsCoreGeometry C.M κ PolymerGrid.D7 :=
  Scales.isCoreGeometry_stepGeometry (C.cells_side_dvd_pi hn)
    (by rw [C.pi_side hn, Nat.mul_div_cancel _ (pow_pos C.L_pos n)]) hκ

end CubeSystem

end CoreLean.WilsonLoop
