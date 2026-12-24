module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

@[expose] public section

/-!
# The sets of sites of `PlaquetteTest` as unions of cubes

`CoreLean.WilsonLoop.enlargedSites` (`WilsonLoop/Proof/PlaquetteTest.lean`) describes the
enlargement `□^{∼l}` of a cube `□` of the grid of side `s` by `l` layers of cubes of the grid of
side `s'`, `s = L s'`, directly by its sites, as the `ℓ^∞`-ball of radius `(s - 1) / 2 + l s'`
about the centre.  This file shows that this is the set of sites of `□^{∼l}` formed as in the
Core (`def:localisation`(ii) with the operation of the finer grid, `def:parameters`(ii)): `□`
written as the union of the `L⁴` cubes of side `s'` in it, then enlarged `l` times in the grid
of side `s'`.

## Main results

* `CoreLean.WilsonLoop.CubeGrid.sites_ofSide`: the cube `c` of the grid of side `s` is the ball of
  radius `(s - 1) / 2` about `scaleSite s c`.
* `CoreLean.WilsonLoop.CubeGrid.sites_ofSide_subset_enlargedSites`: `□ ⊆ □^{∼l}`.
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

/-- The centre of the cube `c` of the grid of side `s` is `scaleSite s c`. -/
@[simp]
theorem CubeGrid.centre_ofSide {s : ℕ} (hs : Odd s) [NeZero (s * m)] (c : Fin 4 → ZMod m) :
    (CubeGrid.ofSide s m hs).centre c = scaleSite s c := by
  ext μ
  simp [CubeGrid.centre, CubeGrid.ofSide, blockCtr, scaleSite]

/-- The cube `c` of the grid of side `s` is the ball of radius `(s - 1) / 2` about its centre
`scaleSite s c`. -/
theorem CubeGrid.sites_ofSide {s : ℕ} (hs : Odd s) [NeZero (s * m)] (c : Fin 4 → ZMod m) :
    (CubeGrid.ofSide s m hs).sites c = siteBox (scaleSite s c) ((s - 1) / 2) := by
  unfold CubeGrid.sites
  rw [CubeGrid.centre_ofSide]
  rfl

/-- A cube lies in its enlargements. -/
theorem CubeGrid.sites_ofSide_subset_enlargedSites {s : ℕ} (hs : Odd s) (s' l : ℕ)
    [NeZero (s * m)] (c : Fin 4 → ZMod m) :
    (CubeGrid.ofSide s m hs).sites c ⊆ enlargedSites s s' l c := by
  rw [CubeGrid.sites_ofSide]
  exact siteBox_mono _ (Nat.le_add_right _ _)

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
  simp only [enlargedSites, mem_siteBox, mem_biUnion]
  exact ⟨fun hx => ⟨c, mem_singleton_self c, hx⟩, fun ⟨Q, hQ, hx⟩ => mem_singleton.1 hQ ▸ hx⟩

end WilsonLoop

end CoreLean
