module

public import CoreLean.WilsonLoop.Core.BoxTorusExtension
public import CoreLean.WilsonLoop.Core.CellFormSymm
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter

/-!
# The domains which are not among the terms of a cell are large

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The kernel of the cell": a domain `X` which contains a point of the cell `b` and is not in the box about the centre of `b`, or does not fit into half the torus, has a linear size of the order of `N/M`. Its terms are exponentially small by `def:regular-terms`(iii).

* `fitsHalfTorus_siteBox`: a box of radius less than a quarter of the period fits into half the torus.
* `CubeGrid.lt_linSize_of_notMem_cellTerms`: the linear size of the other domains.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ} [NeZero n]

/-- A box of the radius `ρ` with `2(2ρ + 1) < n` fits into half the torus. -/
theorem fitsHalfTorus_siteBox {ρ : ℕ} (h : 2 * (2 * ρ + 1) < n) (c : Site n) : FitsHalfTorus (siteBox c ρ) :=
  ⟨_, 2 * ρ, h, fun _ hy μ ↦ val_sub_ballBox_corner_le (by omega) hy μ⟩

/-- **The domains which are not among the terms of a cell are large** (Core, the proof of `lem:cell-energy`): if `X` contains the point `z` of the cell `b`, and `(z, X)` is not in `cellTerms` for the box of the radius `ρ`, then `D < d(X)` for every `D` with `(D + 2) s ≤ ρ` and `2(2(D + 2)s + 1) < n`, `s` the side of the cubes. -/
theorem CubeGrid.lt_linSize_of_notMem_cellTerms {π c : CubeGrid n} {b : π.Idx} {ρ D : ℕ} (h₁ : (D + 2) * π.side ≤ ρ) (h₂ : 2 * (2 * ((D + 2) * π.side) + 1) < n) {z : c.Idx} {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hz : z ∈ c.pointsIn (π.unionSites X))
    (hzb : z ∈ c.pointsIn (π.sites b)) (h : (z, X) ∉ π.cellTerms c b ρ) : (D : ℝ) < π.linSize X := by
  by_contra hD
  have hbX : b ∈ X := by
    have h3 := CubeGrid.mem_unionSites.1 (CubeGrid.mem_pointsIn.1 hz)
    rwa [CubeGrid.mem_sites.1 (CubeGrid.mem_pointsIn.1 hzb)] at h3
  have h4 := CubeGrid.unionSites_subset_siteBox_centre (Cubes.mem_domains.1 hX) (not_lt.1 hD) hbX
  exact h (CubeGrid.mem_cellTerms.2 ⟨hX, hz, hzb, h4.trans (siteBox_mono _ h₁), (fitsHalfTorus_siteBox h₂ _).mono h4⟩)

end CoreLean.WilsonLoop

end
