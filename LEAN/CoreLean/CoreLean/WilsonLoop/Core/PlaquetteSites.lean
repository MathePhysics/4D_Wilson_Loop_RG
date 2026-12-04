import CoreLean.WilsonLoop.Core.CubeUnion
import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The sets of sites of `PlaquetteTest` as unions of cubes

`CoreLean.WilsonLoop.cubeSites` and `CoreLean.WilsonLoop.enlargedSites`
(`WilsonLoop/Proof/PlaquetteTest.lean`) describe a cube `□` of the grid of side `s` and its
enlargement `□^{∼l}` by `l` layers of cubes of the grid of side `s'`, `s = L s'`, directly by
their sites, as the sites within `(s - 1) / 2` and `(s - 1) / 2 + l s'` of the centre.  This file
shows that these are the sites of the cube and of `□^{∼l}` formed as in the Core
(`def:localisation`(ii) with the operation of the finer grid, `def:parameters`(ii), l.12596):
`□` written as the union of the `L⁴` cubes of side `s'` in it, then enlarged `l` times in the
grid of side `s'`.

## Main results

* `CoreLean.WilsonLoop.cubeSites_eq_sites`: `cubeSites s c` is the cube `c` of the grid of side
  `s`.
* `CoreLean.WilsonLoop.enlargedSites_eq_unionSites`: `enlargedSites (L s') s' l c` is the set of
  sites of `□^{∼l}` in the grid of side `s'`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes

/-- The grid of side `s` with `m` cubes per direction on the lattice with `s * m` sites per
side. -/
def CubeGrid.ofSide (s m : ℕ) (hs : Odd s) : CubeGrid (s * m) := ⟨s, m, hs, rfl⟩

/-- The grid of side `s'` on the lattice with `(L * s') * m` sites per side, `L` odd, whose cubes
are `L⁴` to a cube of `CubeGrid.ofSide (L * s') m`. -/
def CubeGrid.fineOfSide (L s' m : ℕ) (hs' : Odd s') : CubeGrid (L * s' * m) :=
  ⟨s', L * m, hs', by ring⟩

variable {L s' m : ℕ}

/-- `cubeSites s c` is the set of sites of the cube `c` of the grid of side `s`. -/
theorem cubeSites_eq_sites {s : ℕ} (hs : Odd s) [NeZero (s * m)] (c : Fin 4 → ZMod m) :
    cubeSites s c = (CubeGrid.ofSide s m hs).sites c := by
  ext x
  simp [cubeSites, CubeGrid.sites, mem_siteBox, CubeGrid.centre, CubeGrid.ofSide, blockCtr,
    scaleSite]

/-- `enlargedSites (L s') s' l c`, the sites within `(L s' - 1) / 2 + l s'` of the centre of the
cube `c` of side `L s'`, is the set of sites of `□^{∼l}` formed in the grid of side `s'`: the cube
as the union of the cubes of side `s'` in it, enlarged `l` times. -/
theorem enlargedSites_eq_unionSites (hL : Odd L) (hs' : Odd s') [NeZero (L * s' * m)]
    (l : ℕ) (c : Fin 4 → ZMod m) :
    enlargedSites (L * s') s' l c =
      (CubeGrid.fineOfSide L s' m hs').unionSites
        (enlargeIter l (CubeGrid.refine (CubeGrid.fineOfSide L s' m hs')
          (CubeGrid.ofSide (L * s') m (hL.mul hs')) {c})) := by
  have h : (CubeGrid.fineOfSide L s' m hs').side ∣
      (CubeGrid.ofSide (L * s') m (hL.mul hs')).side := Dvd.intro_left L rfl
  rw [CubeGrid.unionSites_enlargeIter_refine h]
  ext x
  simp only [enlargedSites, mem_siteBox, mem_filter, mem_univ, true_and]
  exact ⟨fun hx => ⟨c, mem_singleton_self c, hx⟩, fun ⟨Q, hQ, hx⟩ => mem_singleton.1 hQ ▸ hx⟩

end WilsonLoop

end CoreLean
