module

public import CoreLean.PairManifoldHolo
public import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.SeqDomBridge
import CoreLean.WilsonLoop.Core.SourceMapBounds

/-!
# The sites of a localisation domain are a union of cells

A localisation domain `X` of `𝐃_j` is a union of closed cubes of the side `M a_j` of the continuum
torus (`RetainedSmallField.IsLocDomain`). The estimates on the grid of a run
(`ChangeOfBase.grid`) ask for a finite set of sites which is a union of cells of the side `a_j`
(`CubeGrid.IsUnion`). The sides `M L^j` and `L^j` are odd, so the cells of side `a_j` with centres
in `T^{(j)}` subdivide the cubes, and no site lies on a wall.

## Main statements

* `Scales.isUnion_of_eq_biUnion_cell`: the sites in a union of closed cubes of side `a_e` centred
  at points of `T^{(e)}` are a union of cubes of the grid of side `L^e`.
* `isUnion_cells_finFine`: the sites of a domain of `𝐃_j` are a union of cells of `T^{(j)}`.

## References

Core `def:grids`, `def:localisation`(i), (iv). Supplement `lem:tensor-divergence`(iii), which takes
a union of cells.
-/

public section

open Set

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages RetainedSmallField PairTerms

/-- **The sites in a union of closed grid cubes are a union of cubes of the grid** (Core,
`def:grids`): `X` is a union of closed cubes of side `a_e` centred at points of `T^{(e)}`, and `Y`
is the set of the sites whose points lie in `X`. The blocking factor of the torus of `X` is any
number equal to that of `S`. -/
theorem Scales.isUnion_of_eq_biUnion_cell {S : Scales} {L : ℕ} (hL : S.L = L) {e : ℕ}
    (he : e ≤ S.mT + S.k) {X C : Set (Tor (ellT L S.mT))} (hC : C ⊆ Lat (ellT L S.mT) (sp L S.k e))
    (hX : X = ⋃ c ∈ C, cell (sp L S.k e) c) {Y : Finset (Site S.size)}
    (hY : ∀ x, x ∈ Y ↔ Lattices.emb L S.k S.mT x ∈ X) : (S.grid e he).IsUnion Y := by
  subst hL hX
  intro x hx x' hx'
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 ((hY x).1 hx)
  obtain ⟨i, rfl⟩ := (Scales.mem_lat_iff_exists_centre S he).1 (hC hc)
  rw [CubeGrid.mem_sites.1 ((Scales.emb_mem_cell_centre_iff he).1 hxc)] at hx'
  exact (hY x').2 (mem_iUnion₂.2 ⟨_, hc, (Scales.emb_mem_cell_centre_iff he).2 hx'⟩)

/-- **The sites of a localisation domain are a union of cells** (Core `def:localisation`(iv)): a
domain of `𝐃_j` is a union of cubes of side `M a_j`, `M = L^{m_M}`, and each of them is a union of
cells of `T^{(j)}`. -/
theorem isUnion_cells_finFine {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] {j : ℕ} (hj : j ≤ A.k)
    {X : Set (Tor (ellT A.L A.mT))} (hX : IsLocDomain A j X) :
    ((ChangeOfBase.grid (hS A) A.mT A.k).cells j hj).IsUnion (finFine A X) := by
  obtain ⟨C, hC, e⟩ := hX.isCubeUnion
  have hs : gridSide A (A.L ^ A.mM) j = sp A.L A.k (A.mM + j) := natCast_pow_mul_sp _ _ _ _
  rw [hs] at hC e
  exact CubeGrid.IsUnion.of_dvd (pow_dvd_pow _ (Nat.le_add_left j A.mM))
    (Scales.isUnion_of_eq_biUnion_cell (S := ChangeOfBase.grid (hS A) A.mT A.k) (L_eq A).symm
    (add_le_add A.mM_le hj) hC e fun _ ↦ mem_finFine)

end CoreLean.WilsonLoop
