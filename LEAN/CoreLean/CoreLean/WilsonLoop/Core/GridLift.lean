module

public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.LabelShift
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Lifts of grids of cubes under the blocking of a finer lattice

[WL] (`sec:two-runs`) compares run A, on the lattice with `n` sites per side, with run B, on the
lattice with `n' = L n` sites per side, at the shared scales: the grid `π_{j+1}` of run B (and so
`𝗋_{j+1}`, `𝗌_{j+1}`, `𝗆_{j+1}` and the cells of `T^{(j+1)}`) has cubes `L` times as large as the
grid `π_j` of run A, and as many of them; its cubes are the preimages of those of run A under the
blocking (`lem:shared-parameters`(i), Supplement `S-lem:matched-terms`).  This file states this
relation for any two grids and transports the combinatorics of unions of cubes along it.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.IsLift s g g'`: the grid `g'` of the lattice with `n'` sites per
  side is the lift of the grid `g` of the lattice with `n` sites per side by the blocking with
  blocks of `s` sites: its cubes are `s` times as large, and as many.
* `CubeGrid.IsLift.cubeEquiv`: the bijection of the cubes of `g` with those of `g'`, the transport
  `Site.castEquiv` of the indices along the equality of the numbers of cubes.

## Main statements

* `blockPreimage_union`, `blockPreimage_sdiff`: the preimage under the blocking commutes with the
  operations on sets; `blockPreimage_subset_blockPreimage_iff`: it reflects the inclusion.
* `CubeGrid.IsLift.size_eq`, `CubeGrid.IsLift.odd`: `n' = s n` and `s` is odd.
* `CubeGrid.IsLift.cubeOf`: the cube of `g'` of a site is the cube of `g` of its block;
  `CubeGrid.IsLift.blockSite_centre_cubeEquiv`: the block of the centre of a cube of `g'` is the
  centre of the cube of `g`.
* `CubeGrid.IsLift.sites_cubeEquiv`, `CubeGrid.IsLift.unionSites_map`: the cubes of `g'` and their
  unions are the preimages of those of `g` under the blocking;
  `CubeGrid.IsLift.inner_blockPreimage`: the cubes of `g'` in the preimage of a set are those of `g`
  in the set, and so are its points (`CubeGrid.IsLift.pointsIn_blockPreimage`);
  `CubeGrid.IsLift.sites_eq_blockPreimage_iff`: the cube of `g'` which is the preimage of a cube of
  `g` is its lift.
* `CubeGrid.IsLift.parent_cubeEquiv`, `.refine_map`, `.cover_map`, `.meet_map`: the nesting of two
  grids is that of their lifts; `CubeGrid.IsLift.shrinkSites_blockPreimage`,
  `CubeGrid.IsLift.box_cubeEquiv`, `CubeGrid.IsLift.unionSites_biUnion_map`: `S^{∼-d}`, the boxes
  of cubes and the unions of families commute with the lift.
* `Cubes.enlarge_map_castEquiv`, `Cubes.shrink_map_castEquiv`, `Cubes.fill_map_castEquiv`,
  `Cubes.cascadeLimit_map_castEquiv`, `Cubes.components_map_castEquiv`,
  `Cubes.touchComponents_map_castEquiv`, `Cubes.box_cast`: the operations on unions of cubes of
  `def:localisation` and `def:step-regions`(vi), and the boxes, are read from the indices only, so
  they commute with the transport of the indices.
* `CubeSystem.IsShift.R_succ`: the cube sizes `R_{j+1}` of run B are those `R_j` of run A.
* `CubeSystem.IsShift.isLift_grid`, `.isLift_pi`, `.isLift_r`, `.isLift_s`, `.isLift_m`,
  `.isLift_cells`: the grids of run B at the scale `j + 1` are the lifts of those of run A at the
  scale `j`; `CubeSystem.IsShift.blockPreimage_subset_blockPreimage_iff`,
  `CubeSystem.IsShift.blockPreimage_inj`: the preimage under the blocking of run B onto run A
  reflects the inclusion and the equality.

## Implementation notes

The numbers of cubes of `g` and of `g'` are equal (`IsLift.num_eq`) but not by definition: for the
grids of two cube systems they are `2 L^{m_𝕋 + k - e}` and `2 L^{m_𝕋 + (k + 1) - (e + 1)}`.  So the
indices are transported by `Site.cast`, and the unions of cubes by `Finset.map` along
`Site.castEquiv`, as elsewhere in the library (`SupportField.cast`).  The commutation of an
operation on unions of cubes with the transport holds for every operation which is defined for
every number of cubes; each is proved by `subst`.

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`; Supplement `S-lem:matched-terms`.
* Core `def:grids`, `def:localisation`, `def:step-regions`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The preimages under the blocking -/

section Blocking

variable {n m : ℕ} [NeZero n]

/-- The preimage of a union is the union of the preimages. -/
theorem blockPreimage_union (s : ℕ) (Y Y' : Finset (Site m)) :
    blockPreimage s n (Y ∪ Y') = blockPreimage s n Y ∪ blockPreimage s n Y' := by
  ext x
  simp

/-- The preimage of a difference is the difference of the preimages. -/
theorem blockPreimage_sdiff (s : ℕ) (Y Y' : Finset (Site m)) :
    blockPreimage s n (Y \ Y') = blockPreimage s n Y \ blockPreimage s n Y' := by
  ext x
  simp

/-- **The preimage under the blocking reflects the inclusion**: the blocking is onto. -/
theorem blockPreimage_subset_blockPreimage_iff {s : ℕ} (h : s * m = n) (hs : Odd s)
    {Y Y' : Finset (Site m)} : blockPreimage s n Y ⊆ blockPreimage s n Y' ↔ Y ⊆ Y' :=
  CubeGrid.unionSites_subset_unionSites (g := CubeGrid.ofMul s m hs h)

end Blocking

/-! ### The operations on unions of cubes commute with the transport of the indices -/

namespace Cubes

variable {m m' : ℕ}

/-- `Near` is read from the indices only. -/
@[simp]
theorem near_cast (h : m = m') {r : ℕ} {c c' : Fin 4 → ZMod m} :
    Near r (Site.cast h c) (Site.cast h c') ↔ Near r c c' := by
  subst h
  rfl

variable [NeZero m] [NeZero m']

/-- `X^∼` commutes with the transport of the indices. -/
theorem enlarge_map_castEquiv (h : m = m') (X : Finset (Fin 4 → ZMod m)) :
    enlarge (X.map (Site.castEquiv h).toEmbedding) = (enlarge X).map (Site.castEquiv h).toEmbedding
    := by
  subst h
  simp

/-- `X^{∼k}` commutes with the transport of the indices. -/
theorem enlargeIter_map_castEquiv (h : m = m') (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    enlargeIter k (X.map (Site.castEquiv h).toEmbedding) =
      (enlargeIter k X).map (Site.castEquiv h).toEmbedding := by
  subst h
  simp

/-- The complement commutes with the transport of the indices. -/
theorem compl_map_castEquiv (h : m = m') (X : Finset (Fin 4 → ZMod m)) :
    (X.map (Site.castEquiv h).toEmbedding)ᶜ = Xᶜ.map (Site.castEquiv h).toEmbedding := by
  subst h
  simp

/-- `X^{∼-k}` commutes with the transport of the indices. -/
theorem shrink_map_castEquiv (h : m = m') (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    shrink k (X.map (Site.castEquiv h).toEmbedding) =
      (shrink k X).map (Site.castEquiv h).toEmbedding := by
  subst h
  simp

omit [NeZero m] in
/-- The connected components commute with the transport of the indices. -/
theorem components_map_castEquiv (h : m = m') (X : Finset (Fin 4 → ZMod m)) :
    components (X.map (Site.castEquiv h).toEmbedding) =
      (components X).map (Site.castEquiv h).finsetCongr.toEmbedding := by
  subst h
  ext
  simp

omit [NeZero m] in
/-- The components for the touching commute with the transport of the indices. -/
theorem touchComponents_map_castEquiv (h : m = m') (X : Finset (Fin 4 → ZMod m)) :
    touchComponents (X.map (Site.castEquiv h).toEmbedding) =
      (touchComponents X).map (Site.castEquiv h).finsetCongr.toEmbedding := by
  subst h
  ext
  simp

/-- A box commutes with the transport of the indices. -/
theorem box_cast (h : m = m') (c : Fin 4 → ZMod m) (l : Fin 4 → ℕ) :
    box (Site.cast h c) l = (box c l).map (Site.castEquiv h).toEmbedding := by
  subst h
  simp

/-- The filling of `def:step-regions`(vi) commutes with the transport of the indices. -/
theorem fill_map_castEquiv (h : m = m') (w : ℕ) (Λ : Finset (Fin 4 → ZMod m)) :
    fill w (Λ.map (Site.castEquiv h).toEmbedding) = (fill w Λ).map (Site.castEquiv h).toEmbedding
    := by
  subst h
  simp

/-- **The cascade of `def:step-regions`(vi) commutes with the transport of the indices**, for
stages which remove the transported cubes. -/
theorem cascadeLimit_map_castEquiv (h : m = m') (w : ℕ)
    {bad : Finset (Fin 4 → ZMod m) → Finset (Fin 4 → ZMod m)}
    {bad' : Finset (Fin 4 → ZMod m') → Finset (Fin 4 → ZMod m')}
    (hbad : ∀ X, bad' (X.map (Site.castEquiv h).toEmbedding) =
      (bad X).map (Site.castEquiv h).toEmbedding)
    (Λ0 : Finset (Fin 4 → ZMod m)) :
    cascadeLimit w bad' (Λ0.map (Site.castEquiv h).toEmbedding) =
      (cascadeLimit w bad Λ0).map (Site.castEquiv h).toEmbedding := by
  subst h
  obtain rfl : bad' = bad := funext fun X ↦ by simpa using hbad X
  simp

end Cubes

/-! ### Lifts of grids -/

namespace CubeGrid

/-- **A cube is determined by its sites**: it contains its centre. -/
theorem sites_injective {n : ℕ} [NeZero n] (g : CubeGrid n) : Function.Injective g.sites :=
  fun c _ hc ↦ (cubeOf_centre c).symm.trans (mem_sites.1 (hc ▸ centre_mem_sites c))

variable {n n' : ℕ} {s : ℕ}

/-- **The grid `g'` is the lift of the grid `g` by the blocking with blocks of `s` sites**
([WL] `sec:two-runs`, `lem:shared-parameters`(i)): `g'` is a grid of a lattice with `s` times as
many sites per side (`IsLift.size_eq`), whose cubes are `s` times as large as those of `g`, and as
many.  Its cubes are the preimages of those of `g` under the blocking (`IsLift.sites_cubeEquiv`). -/
structure IsLift (s : ℕ) (g : CubeGrid n) (g' : CubeGrid n') : Prop where
  side_eq : g'.side = s * g.side
  num_eq : g'.num = g.num

variable {g G : CubeGrid n} {g' G' : CubeGrid n'}

namespace IsLift

/-- The lattice of a lift has `s` times as many sites per side. -/
theorem size_eq (h : IsLift s g g') : n' = s * n := by
  rw [← g'.side_mul_num, h.side_eq, h.num_eq, mul_assoc, g.side_mul_num]

/-- The blocks of a lift have an odd side. -/
theorem odd (h : IsLift s g g') : Odd s :=
  (Nat.odd_mul.1 (h.side_eq ▸ g'.odd_side)).1

/-- **The bijection of the cubes of `g` with those of its lift `g'`**: the transport of the
indices along the equality of the numbers of cubes. -/
abbrev cubeEquiv (h : IsLift s g g') : g.Idx ≃ g'.Idx :=
  Site.castEquiv h.num_eq.symm

theorem cubeEquiv_apply (h : IsLift s g g') (c : g.Idx) :
    h.cubeEquiv c = Site.cast h.num_eq.symm c :=
  rfl

/-- The transport of the result of `blockIdx` along an equality of the numbers of arcs. -/
private theorem cast_blockIdx {a b t : ℕ} (e : a = b) {k : ℕ} (v : Fin 4 → ZMod k) :
    Site.cast e (fun μ ↦ blockIdx t a (v μ)) = fun μ ↦ blockIdx t b (v μ) := by
  subst e
  rfl

/-- `blockIdx` reads the representative of a transported index. -/
private theorem blockIdx_cast_apply {a a' t b : ℕ} [NeZero b] (e : a = a') (c : Site a)
    (μ : Fin 4) : blockIdx t b (Site.cast e c μ) = blockIdx t b (c μ) := by
  subst e
  rfl

variable [NeZero n] [NeZero n']

/-- **The cube of the lift of a site is the cube of its block.** -/
theorem cubeOf (h : IsLift s g g') (x : Site n') :
    g'.cubeOf x = h.cubeEquiv (g.cubeOf (blockSite s n x)) := by
  have hb : ∀ μ, blockIdx g.side g.num (blockSite s n x μ) = blockIdx (s * g.side) g.num (x μ) :=
    fun μ ↦ blockIdx_blockIdx h.size_eq.symm g.side_mul_num h.odd g.odd_side (x μ)
  rw [cubeEquiv_apply]
  change _ = Site.cast _ fun μ ↦ blockIdx g.side g.num (blockSite s n x μ)
  simp only [hb, cast_blockIdx, ← h.side_eq]
  rfl

/-- A site lies in a cube of the lift iff its block lies in the cube of `g`. -/
theorem mem_sites_cubeEquiv (h : IsLift s g g') {x : Site n'} {c : g.Idx} :
    x ∈ g'.sites (h.cubeEquiv c) ↔ blockSite s n x ∈ g.sites c := by
  rw [mem_sites, mem_sites, h.cubeOf, h.cubeEquiv.apply_eq_iff_eq]

/-- **The cubes of the lift are the preimages of the cubes under the blocking.** -/
theorem sites_cubeEquiv (h : IsLift s g g') (c : g.Idx) :
    g'.sites (h.cubeEquiv c) = blockPreimage s n' (g.sites c) := by
  ext x
  rw [mem_blockPreimage, h.mem_sites_cubeEquiv]

/-- **A cube of the lift is the preimage of a cube exactly if it is its lift.** -/
theorem sites_eq_blockPreimage_iff (h : IsLift s g g') {c : g.Idx} {c' : g'.Idx} :
    g'.sites c' = blockPreimage s n' (g.sites c) ↔ c' = h.cubeEquiv c := by
  rw [← h.sites_cubeEquiv]
  exact g'.sites_injective.eq_iff

/-- **The unions of cubes of the lift are the preimages of the unions under the blocking.** -/
theorem unionSites_map (h : IsLift s g g') (X : Finset g.Idx) :
    g'.unionSites (X.map h.cubeEquiv.toEmbedding) = blockPreimage s n' (g.unionSites X) := by
  ext x
  rw [mem_unionSites, mem_blockPreimage, mem_unionSites, h.cubeOf, mem_map_equiv,
    Equiv.symm_apply_apply]

/-- **The block of the centre of the lift of a cube is the centre of the cube.** -/
theorem blockSite_centre_cubeEquiv (h : IsLift s g g') (c : g.Idx) :
    blockSite s n (g'.centre (h.cubeEquiv c)) = g.centre c := by
  have hm : g.side * g'.num = n := by rw [h.num_eq, g.side_mul_num]
  funext μ
  change blockIdx s n (blockCtr g'.side (Site.cast h.num_eq.symm c μ) : ZMod n') =
    blockCtr g.side (c μ)
  rw [h.side_eq, ← blockCtr_blockCtr hm, blockIdx_blockCtr h.size_eq.symm h.odd]
  simp only [blockCtr, Site.val_cast_apply]

/-- The cubes of the lift in the preimage of a set are the lifts of the cubes in the set. -/
theorem inner_blockPreimage (h : IsLift s g g') (Y : Finset (Site n)) :
    g'.inner (blockPreimage s n' Y) = (g.inner Y).map h.cubeEquiv.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := h.cubeEquiv.surjective c'
  rw [mem_inner, mem_map_equiv, Equiv.symm_apply_apply, mem_inner, h.sites_cubeEquiv]
  have hs := blockSite_surjective (n := n') h.size_eq.symm h.odd
  refine ⟨fun hc y hy ↦ ?_, fun hc x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    exact mem_blockPreimage.1 (hc (mem_blockPreimage.2 hy))
  · exact mem_blockPreimage.2 (hc (mem_blockPreimage.1 hx))

/-- **The points of the lift in the preimage of a set are the lifts of the points in the set**: the
cells of `g'` whose centres lie in `φ⁻¹ Y` are the lifts of the cells of `g` whose centres lie in
`Y` (`blockSite_centre_cubeEquiv`). -/
theorem pointsIn_blockPreimage (h : IsLift s g g') (Y : Finset (Site n)) :
    g'.pointsIn (blockPreimage s n' Y) = (g.pointsIn Y).map h.cubeEquiv.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := h.cubeEquiv.surjective c'
  rw [mem_pointsIn, mem_map_equiv, Equiv.symm_apply_apply, mem_pointsIn, mem_blockPreimage,
    h.blockSite_centre_cubeEquiv]

/-- The lift has as many points in the preimage of a set as `g` has in the set. -/
theorem card_pointsIn_blockPreimage (h : IsLift s g g') (Y : Finset (Site n)) :
    #(g'.pointsIn (blockPreimage s n' Y)) = #(g.pointsIn Y) := by
  rw [h.pointsIn_blockPreimage, card_map]

omit [NeZero n] in
/-- **The nesting of two grids is that of their lifts**: the parent in the lift of the coarser grid
of the lift of a cube is the lift of its parent. -/
theorem parent_cubeEquiv (hg : IsLift s g g') (hG : IsLift s G G') (c : g.Idx) :
    parent g' G' (hg.cubeEquiv c) = hG.cubeEquiv (parent g G c) := by
  have hdiv : G'.side / g'.side = G.side / g.side := by
    rw [hg.side_eq, hG.side_eq, Nat.mul_div_mul_left _ _ hg.odd.pos]
  rw [cubeEquiv_apply, cubeEquiv_apply]
  change (fun μ ↦ blockIdx (G'.side / g'.side) G'.num (Site.cast _ c μ)) =
    Site.cast _ fun μ ↦ blockIdx (G.side / g.side) G.num (c μ)
  simp only [hdiv, cast_blockIdx, blockIdx_cast_apply]

/-- The cubes of the lift whose parents lie in the lift of `X` are the lifts of the cubes whose
parents lie in `X`. -/
theorem refine_map (hg : IsLift s g g') (hG : IsLift s G G') (X : Finset G.Idx) :
    refine g' G' (X.map hG.cubeEquiv.toEmbedding) =
      (refine g G X).map hg.cubeEquiv.toEmbedding := by
  ext c'
  obtain ⟨c, rfl⟩ := hg.cubeEquiv.surjective c'
  simp only [mem_refine, mem_map_equiv, Equiv.symm_apply_apply, hg.parent_cubeEquiv hG]

omit [NeZero n] in
/-- The parents of the lifts of the cubes of `Y` are the lifts of their parents. -/
theorem cover_map (hg : IsLift s g g') (hG : IsLift s G G') (Y : Finset g.Idx) :
    cover g' G' (Y.map hg.cubeEquiv.toEmbedding) = (cover g G Y).map hG.cubeEquiv.toEmbedding := by
  rw [cover, cover, map_eq_image, map_eq_image, image_image, image_image]
  exact image_congr fun c _ ↦ hg.parent_cubeEquiv hG c

/-- **The cubes of the lift of `G` which meet the lift of `Y` are the lifts of the cubes of `G`
which meet `Y`** (the set `Y'` of `def:step-regions`). -/
theorem meet_map (hg : IsLift s g g') (hG : IsLift s G G') (Y : Finset g.Idx) :
    meet g' G' (Y.map hg.cubeEquiv.toEmbedding) = (meet g G Y).map hG.cubeEquiv.toEmbedding := by
  rw [meet, meet, Cubes.enlarge_map_castEquiv, cover_map hg hG]

/-- **`S^{∼-d}` commutes with the lift**: the cubes of the lift in the preimage of `S` are the
lifts of the cubes in `S` (`IsLift.inner_blockPreimage`). -/
theorem shrinkSites_blockPreimage (h : IsLift s g g') (S : Finset (Site n)) (d : ℕ) :
    g'.shrinkSites (blockPreimage s n' S) d = blockPreimage s n' (g.shrinkSites S d) := by
  rw [shrinkSites, shrinkSites, h.inner_blockPreimage, Cubes.shrink_map_castEquiv,
    h.unionSites_map]

/-- **The union of the lifts of a family of unions of cubes is the preimage of its union.** -/
theorem unionSites_biUnion_map (h : IsLift s g g') (𝒳 : Finset (Finset g.Idx)) :
    g'.unionSites ((𝒳.map h.cubeEquiv.finsetCongr.toEmbedding).biUnion id) =
      blockPreimage s n' (g.unionSites (𝒳.biUnion id)) := by
  ext x
  simp only [mem_unionSites, mem_blockPreimage, h.cubeOf, mem_biUnion, id, mem_map_equiv]
  refine ⟨fun ⟨X, hX, hx⟩ ↦ ⟨_, hX, ?_⟩, fun ⟨X, hX, hx⟩ ↦ ⟨h.cubeEquiv.finsetCongr X, ?_, ?_⟩⟩
  · simpa [Equiv.finsetCongr_symm, mem_map_equiv] using hx
  · rwa [Equiv.symm_apply_apply]
  · simpa [mem_map_equiv] using hx

/-- The lift of a box of cubes is the box of the lifts. -/
theorem box_cubeEquiv (h : IsLift s g g') (c : g.Idx) (l : Fin 4 → ℕ) :
    Cubes.box (h.cubeEquiv c) l = (Cubes.box c l).map h.cubeEquiv.toEmbedding :=
  Cubes.box_cast _ c l

end IsLift

end CubeGrid

/-! ### The grids of two runs at the shared scales -/

namespace CubeSystem

variable {C C' : CubeSystem}

/-- The cube size of run B at the shared scale `j` is that of run A. -/
theorem IsShift.R_succ (hC : C.IsShift C') (j : ℕ) : C'.R (j + 1) = C.R j := by
  rw [R, R, hC.L_eq, hC.eR_succ]

/-- **The grid of run B of the side `L^{e+1}` is the lift of the grid of run A of the side
`L^e`** ([WL] `lem:shared-parameters`(i)). -/
theorem IsShift.isLift_grid (hC : C.IsShift C') {e e' : ℕ} (he : e ≤ C.mT + C.k)
    (he' : e' ≤ C'.mT + C'.k) (hee : e' = e + 1) :
    CubeGrid.IsLift C.L (C.grid e he) (C'.grid e' he') where
  side_eq := by rw [Scales.grid_side, Scales.grid_side, hC.L_eq, hee, pow_succ']
  num_eq := by
    change 2 * C'.L ^ (C'.mT + C'.k - e') = 2 * C.L ^ (C.mT + C.k - e)
    rw [hC.L_eq, hC.mT_eq, hC.k_eq, hee]
    congr 2
    omega

variable {j : ℕ}

/-- The grid `π_{j+1}` of run B is the lift of the grid `π_j` of run A. -/
theorem IsShift.isLift_pi (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    CubeGrid.IsLift C.L (C.pi j hj) (C'.pi (j + 1) hj') :=
  hC.isLift_grid _ _ (by rw [hC.eM_eq]; omega)

/-- The grid `𝗋_{j+1}` of run B is the lift of the grid `𝗋_j` of run A. -/
theorem IsShift.isLift_r (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    CubeGrid.IsLift C.L (C.r j hj) (C'.r (j + 1) hj') :=
  hC.isLift_grid _ _ (by rw [hC.eM_eq, hC.eR_succ]; omega)

/-- The grid `𝗌_{j+1}` of run B is the lift of the grid `𝗌_j` of run A. -/
theorem IsShift.isLift_s (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    CubeGrid.IsLift C.L (C.s j hj) (C'.s (j + 1) hj') :=
  hC.isLift_grid _ _ (by rw [hC.eM₂_eq, hC.eR_succ]; omega)

/-- The grid `𝗆_{j+1}` of run B is the lift of the grid `𝗆_j` of run A. -/
theorem IsShift.isLift_m (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    CubeGrid.IsLift C.L (C.m j hj) (C'.m (j + 1) hj') :=
  hC.isLift_grid _ _ (by rw [hC.eM₂_eq, hC.eR_succ]; omega)

/-- The cells of `T^{(j+1)}` of run B are the lifts of the cells of `T^{(j)}` of run A. -/
theorem IsShift.isLift_cells (hC : C.IsShift C') (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    CubeGrid.IsLift C.L (C.cells j hj) (C'.cells (j + 1) hj') :=
  hC.isLift_grid _ _ rfl

/-- **The preimage under the blocking of the lattice of run B onto that of run A reflects the
inclusion.** -/
theorem IsShift.blockPreimage_subset_blockPreimage_iff (hC : C.IsShift C')
    {Y Y' : Finset (Site C.size)} :
    blockPreimage C.L C'.size Y ⊆ blockPreimage C.L C'.size Y' ↔ Y ⊆ Y' :=
  WilsonLoop.blockPreimage_subset_blockPreimage_iff hC.size_eq.symm C.odd_L

/-- **The preimage under the blocking of the lattice of run B onto that of run A is injective.** -/
theorem IsShift.blockPreimage_inj (hC : C.IsShift C') {Y Y' : Finset (Site C.size)} :
    blockPreimage C.L C'.size Y = blockPreimage C.L C'.size Y' ↔ Y = Y' :=
  (blockPreimage_injective hC.size_eq.symm C.odd_L).eq_iff

end CubeSystem

end WilsonLoop

end CoreLean
