import CoreLean.WilsonLoop.Core.Localisation

/-!
# Unions of cubes of nested grids and their enlargements

The Core applies the operations `X^{∼i}` of one grid to unions of cubes of another, and passes
from unions of cubes of one grid to unions of cubes of a coarser one:

* `def:parameters`(ii) (`Continuum Limit Drafts/BALABAN_CORE.tex`, l.12596): for a union `X` of
  cubes of `𝗋_j` the operations `X^{∼i}` are those of `𝗋_j`, and for a union `X` of cubes of
  `𝗌_j = π^{L M₂ R_j}_j` they are those of the finer grid `𝗆_j = π^{M₂ R_j}_j`.  In the model,
  the union of cubes of `𝗌_j` is first written as a union of cubes of `𝗆_j`
  (`CoreLean.WilsonLoop.CubeGrid.refine`) and then enlarged in `𝗆_j`.
* `def:step-regions` (l.12811): for a union `X` of cubes of `𝗌_{n+1}`, `X'` is the union of the
  cubes of `𝗋_{n+1}` which meet `X`; since `L² M₂ ≤ M`, `𝗋_{n+1}` is coarser than `𝗌_{n+1}`.
* `lem:contracted-geometry` (l.656): `X'` is the smallest union of cubes of `π^{LM}_k` which
  contains `X^∼`.

Two closed cubes of nested grids have a point in common if and only if the coarse cube contains
a fine cube which touches the fine one: the coarse cube is the union of its fine cubes, and a
point common to a fine cube `q` and the coarse cube lies in one of the fine cubes of the coarse
cube, which then touches `q`.  The coarse cubes which meet a union `Y` of fine cubes are therefore
those of `cover (Y^∼)` (`CoreLean.WilsonLoop.CubeGrid.meet`), which is the `X'` of
`lem:contracted-geometry`; the smallest union of coarse cubes containing `Y` is `cover Y`.

## Main results

* `CoreLean.WilsonLoop.CubeGrid.Near.parent`: the parents of cubes within distance `r` are within
  distance `r`; in particular the parents of touching cubes touch.
* `CoreLean.WilsonLoop.CubeGrid.exists_parent_eq_near_iff`: a fine cube is within distance `k` of
  a fine cube of the coarse cube `Q` iff it is within `(t - 1) / 2 + k` fine steps of the centre
  of `Q`, `t` the ratio of the sides.
* `CoreLean.WilsonLoop.CubeGrid.unionSites_enlargeIter_refine`: the sites of `X^{∼k}`, for a union
  `X` of coarse cubes enlarged in the fine grid, are the union of the balls of radius
  `(t s - 1) / 2 + k s` about the centres of the cubes of `X`.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- The parents of two cubes within distance `r` are within distance `r`. -/
theorem Near.parent (h : g.side ∣ G.side) {r : ℕ} {c c' : g.Idx} (hcc' : Cubes.Near r c c') :
    Cubes.Near r (parent g G c) (parent g G c') := near_iff.2 fun μ => by
  have ht := odd_div_side h
  have hmul := div_side_mul_num h
  simp only [CubeGrid.parent]
  rw [← cd_sub_blockCtr_le_iff hmul ht]
  calc cd (c μ - blockCtr (G.side / g.side) (blockIdx (G.side / g.side) G.num (c' μ)))
      ≤ cd (c μ - c' μ) +
        cd (c' μ - blockCtr (G.side / g.side) (blockIdx (G.side / g.side) G.num (c' μ))) :=
        cd_sub_le _ _ _
    _ ≤ r + (G.side / g.side - 1) / 2 := by
        exact add_le_add (near_iff.1 hcc' μ) (cd_sub_blockCtr_blockIdx_le hmul ht _)
    _ ≤ (G.side / g.side - 1) / 2 + G.side / g.side * r := by
        rw [add_comm]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left r ht.pos) _

/-- The parents of touching cubes touch. -/
theorem Touch.parent (h : g.side ∣ G.side) {c c' : g.Idx} (hcc' : Cubes.Touch c c') :
    Cubes.Touch (parent g G c) (parent g G c') :=
  Near.parent h hcc'

/-- A fine cube `c` lies within distance `k` of a fine cube of the coarse cube `Q` if and only if
it lies within `(t - 1) / 2 + k` fine steps of the centre of `Q`, `t` the ratio of the sides. -/
theorem exists_parent_eq_near_iff (h : g.side ∣ G.side) (Q : G.Idx) (c : g.Idx) (k : ℕ) :
    (∃ q, parent g G q = Q ∧ Cubes.Near k q c) ↔
      ∀ μ, cd (c μ - blockCtr (G.side / g.side) (Q μ)) ≤ (G.side / g.side - 1) / 2 + k := by
  have ht := odd_div_side h
  have hmul := div_side_mul_num h
  have hpar : ∀ q : g.Idx, parent g G q = Q ↔
      ∀ μ, cd (q μ - blockCtr (G.side / g.side) (Q μ)) ≤ (G.side / g.side - 1) / 2 := by
    intro q
    simp only [funext_iff, CubeGrid.parent, cd_sub_blockCtr_le_iff_eq hmul ht]
  constructor
  · rintro ⟨q, hq, hqc⟩ μ
    refine (cd_sub_le _ (q μ) _).trans ?_
    rw [add_comm]
    exact add_le_add ((hpar q).1 hq μ) (near_iff'.1 hqc μ)
  · intro hc
    have := fun μ => exists_cd_split (hc μ)
    choose w hw hw' using this
    refine ⟨fun μ => blockCtr (G.side / g.side) (Q μ) + w μ, (hpar _).2 fun μ => ?_,
      near_iff'.2 fun μ => ?_⟩
    · simpa using hw μ
    · simpa [sub_add_eq_sub_sub] using hw' μ

/-- The sites of the enlargement `X^{∼k}` in the grid `g` of a union `X` of cubes of a coarser
grid `G` (Core, `def:parameters`(ii)): the sites within `(side_G - 1) / 2 + k side_g` of the
centre of a cube of `X`. -/
theorem unionSites_enlargeIter_refine (h : g.side ∣ G.side) (X : Finset G.Idx) (k : ℕ) :
    g.unionSites (enlargeIter k (refine g G X)) =
      X.biUnion fun Q => siteBox (G.centre Q) ((G.side - 1) / 2 + k * g.side) := by
  have ht := odd_div_side h
  have hmul := div_side_mul_num h
  have harith : (g.side - 1) / 2 + g.side * ((G.side / g.side - 1) / 2 + k) =
      (G.side - 1) / 2 + k * g.side := by
    rw [mul_add, ← add_assoc, half_add_mul_half g.odd_side ht, side_mul_div_side h, mul_comm]
  ext x
  simp only [mem_unionSites, mem_enlargeIter, mem_refine, mem_biUnion, mem_siteBox]
  constructor
  · rintro ⟨q, hq, hqx⟩
    refine ⟨_, hq, ?_⟩
    have := (exists_parent_eq_near_iff h _ _ k).1 ⟨q, rfl, hqx⟩
    refine dinf_le_iff.2 fun μ => ?_
    have hμ := (cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side (x μ) _ _).2 (this μ)
    rw [blockCtr_blockCtr hmul, side_mul_div_side h, harith] at hμ
    exact hμ
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨q, hq, hqx⟩ := (exists_parent_eq_near_iff h Q (g.cubeOf x) k).2 fun μ => by
      rw [show g.cubeOf x μ = blockIdx g.side g.num (x μ) from rfl,
        ← cd_sub_blockCtr_le_iff g.side_mul_num g.odd_side, blockCtr_blockCtr hmul,
        side_mul_div_side h, harith]
      exact dinf_le_iff.1 hx μ
    exact ⟨q, hq ▸ hQ, hqx⟩

/-! ### The coarse cubes which meet a union of fine cubes -/

variable (g G)

/-- The cubes of the coarser grid `G` which meet (have a point in common with) the union `Y` of
cubes of `g`: those which contain a cube of `g` touching `Y`.  This is the `X'` of the Core's
`def:step-regions` (l.12811) for `g = 𝗌_{n+1}`, `G = 𝗋_{n+1}`, and the `X'` of
`lem:contracted-geometry` (l.656), the smallest union of cubes of `G` which contains `Y^∼`. -/
def meet (Y : Finset g.Idx) : Finset G.Idx := cover g G (enlarge Y)

variable {g G}

theorem meet_eq_cover_enlarge (Y : Finset g.Idx) : meet g G Y = cover g G (enlarge Y) := rfl

theorem mem_meet {Y : Finset g.Idx} {Q : G.Idx} :
    Q ∈ meet g G Y ↔ ∃ q, parent g G q = Q ∧ ∃ c ∈ Y, Cubes.Touch c q := by
  simp only [meet, mem_cover, mem_enlarge]
  exact ⟨fun ⟨q, hq, hqQ⟩ => ⟨q, hqQ, hq⟩, fun ⟨q, hqQ, hq⟩ => ⟨q, hq, hqQ⟩⟩

theorem cover_subset_meet (Y : Finset g.Idx) : cover g G Y ⊆ meet g G Y :=
  cover_mono (subset_enlarge Y)

theorem meet_mono {Y Y' : Finset g.Idx} (hY : Y ⊆ Y') : meet g G Y ⊆ meet g G Y' :=
  cover_mono (enlarge_mono hY)

/-- The sites of `Y^∼` lie in `Y'`. -/
theorem unionSites_enlarge_subset_meet (h : g.side ∣ G.side) (Y : Finset g.Idx) :
    g.unionSites (enlarge Y) ⊆ G.unionSites (meet g G Y) :=
  unionSites_subset_cover h _

end CubeGrid

end WilsonLoop

end CoreLean
