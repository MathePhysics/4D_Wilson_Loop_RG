module

public import CoreLean.WilsonLoop.Core.ContractedLayers
public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.CubeUnion
public import CoreLean.WilsonLoop.Core.ShortBox
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# The geometry about a component

A component of the region of large fields which an operation `𝐑` of the order `n` treats is a union
`X` of cubes of the grid `𝗋_n` in a cube of `100` cubes per side, and the polymers of the
exponentiation are unions of cubes of the finer grid `π_n`.  This file has the counts and the
distances about such an `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:component-geometry`), for two nested grids `g` (for `π_n`) and `G` (for `𝗋_n`) of the ratio
`R = G.side / g.side`, and for a cube of `w` cubes of `G` per side.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.side_div_side_le_linSize`: a domain of `g` with cubes in two cubes
  of `G` which do not touch has a linear size of at least `R`.
* `CubeGrid.card_refine_enlargeIter_le`: `lem:component-geometry`(i).
* `CubeGrid.side_div_side_le_linSize_of_notMem_enlargeIter`: `lem:component-geometry`(ii).
* `CubeGrid.card_isSmall_mem_enlargeIter_le`, `CubeGrid.card_isBox_isSmall_mem_enlargeIter_le`:
  `lem:component-geometry`(iii).

## Implementation notes

* **The numbers.**  The Core has `w = 100`, and `2` layers in (iii), which give its bounds
  `((100 + 2i) R_n)⁴`, `2^{205⁴}` and `104⁸`.
* **The torus.**  The bounds hold also when the enlargements wrap around the torus, for which the
  Core does not argue separately.

## References

* Core, `lem:component-geometry`, `eq:contracted-size`, `def:treated-components`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop.CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-! ### A domain which leaves a neighbourhood -/

/-- **A domain with cubes in two cubes of the coarser grid which do not touch** has a linear size of
at least the ratio of the sides (Core, the proof of `lem:component-geometry`(ii)).  The bound of the
linear size by the index distance of two cubes of one grid is `CubeGrid.cd_le_linSize`
(`Core/BoundarySupport.lean`). -/
theorem side_div_side_le_linSize (h : g.side ∣ G.side) {Y : Finset g.Idx} (hY : IsConn Y)
    {c c' : g.Idx} (hc : c ∈ Y) (hc' : c' ∈ Y) (hfar : ¬Near 1 (parent g G c) (parent g G c')) :
    ((G.side / g.side : ℕ) : ℝ) ≤ g.linSize Y := by
  have hs := two_mul_half_add_one h
  set hh := (G.side / g.side - 1) / 2
  have hn : g.toContracted.n = (2 * hh + 1) * G.num := num_eq_of_two_mul_add_one hs h
  rw [linSize_of_isConn hY, ← hs]
  have ha := g.toContracted.ha
  have hfar' : ¬Contracted.Grid.Touch (g := Contracted.Grid.coarse g.toContracted hh G.num hn)
      (Contracted.Grid.K hn c) (Contracted.Grid.K hn c') := by
    rw [parent_eq_K h hn c, parent_eq_K h hn c'] at hfar
    exact fun ht ↦ hfar (Contracted.Grid.touch_iff_near_one.1 ht)
  refine le_of_mul_le_mul_left ?_ ha
  rw [mul_comm]
  exact Contracted.Grid.le_a_mul_d_of_forall_le_dist (g := g.toContracted) (X := Y) hY hc hc'
    fun x hx y hy ↦ Contracted.Grid.far_of_not_touch hfar'
      (Contracted.Grid.cube_subset_coarse (hn := hn) c hx)
      (Contracted.Grid.cube_subset_coarse (hn := hn) c' hy)

/-- **A domain which leaves the neighbourhood of a component** (Core,
`lem:component-geometry`(ii)): if a domain `Y` of `g` contains a cube of `X^{∼i}` and a cube which
is not contained in `X^{∼(i+1)}`, the operations being those of `G`, then `d(Y) ≥ R`. -/
theorem side_div_side_le_linSize_of_notMem_enlargeIter (h : g.side ∣ G.side) {Y : Finset g.Idx}
    (hY : IsConn Y) {X : Finset G.Idx} {i : ℕ} {c c' : g.Idx} (hc : c ∈ Y) (hc' : c' ∈ Y)
    (hcX : c ∈ refine g G (enlargeIter i X)) (hcX' : c' ∉ refine g G (enlargeIter (i + 1) X)) :
    ((G.side / g.side : ℕ) : ℝ) ≤ g.linSize Y := by
  refine side_div_side_le_linSize h hY hc hc' fun hnear ↦ hcX' (mem_refine.2 ?_)
  rw [enlargeIter_succ, mem_enlarge]
  exact ⟨_, mem_refine.1 hcX, hnear⟩

/-! ### The counts -/

/-- **The number of cubes about a component** (Core, `lem:component-geometry`(i)): `X^{∼i}` consists
of at most `((w + 2i) R)⁴` cubes of the finer grid. -/
theorem card_refine_enlargeIter_le (h : g.side ∣ G.side) {w : ℕ} {X : Finset G.Idx}
    (hX : IsSmall w X) (i : ℕ) :
    #(refine g G (enlargeIter i X)) ≤ ((w + 2 * i) * (G.side / g.side)) ^ 4 := by
  obtain ⟨c, hc⟩ := hX.exists_enlargeIter_subset_box i
  rw [card_refine h, mul_pow]
  refine Nat.mul_le_mul_right _ ((card_le_card hc).trans ((card_box_le _ _).trans ?_))
  simp

open Classical in
/-- **The number of components about a cube** (Core, `lem:component-geometry`(iii), first part): a
cube `Q` of the finer grid lies in `X'^{∼i}` for at most `2^{(2(w + i) + 1)⁴}` unions `X'` of cubes
of `G` in a cube of `w` cubes per side. -/
theorem card_isSmall_mem_enlargeIter_le (w i : ℕ) (Q : g.Idx) :
    #{X : Finset G.Idx | IsSmall w X ∧ Q ∈ refine g G (enlargeIter i X)} ≤
      2 ^ (2 * (w + i) + 1) ^ 4 := by
  set B := enlargeIter (w + i) ({parent g G Q} : Finset G.Idx)
  have hB : #B ≤ (2 * (w + i) + 1) ^ 4 := by
    rw [show B = _ from congrArg (enlargeIter (w + i)) (box_one _).symm,
      enlargeIter_box fun _ ↦ le_rfl]
    refine (card_box_le _ _).trans ?_
    simp [add_comm]
  refine le_trans (card_le_card fun X hX ↦ ?_) ((card_powerset B).trans_le
    (Nat.pow_le_pow_right two_pos hB))
  obtain ⟨-, hX, hQ⟩ := mem_filter.1 hX
  obtain ⟨c₀, hc₀, hcQ⟩ := mem_enlargeIter.1 (mem_refine.1 hQ)
  obtain ⟨b, hb⟩ := isSmall_iff_exists_subset_box.1 hX
  refine mem_powerset.2 fun c hc ↦ mem_enlargeIter.2 ⟨_, mem_singleton_self _, ?_⟩
  have hcc₀ : Near w c₀ c := (near_of_mem_box (fun _ ↦ le_rfl) (hb hc₀) (hb hc)).mono (by omega)
  exact add_comm w i ▸ hcQ.symm.trans hcc₀

open Classical in
/-- **The number of box components about a cube** (Core, `lem:component-geometry`(iii), second
part): a cube `Q` of the finer grid lies in `X'^{∼i}` for at most `(w + 2i)⁸` products `X'` of four
intervals of cubes of `G` in a cube of `w` cubes per side. -/
theorem card_isBox_isSmall_mem_enlargeIter_le (w i : ℕ) (Q : g.Idx) :
    #{X : Finset G.Idx | IsBox X ∧ IsSmall w X ∧ Q ∈ refine g G (enlargeIter i X)} ≤
      (w + 2 * i) ^ 8 := by
  set P := parent g G Q
  set φ : (Fin 4 → Fin (w + 2 * i)) × (Fin 4 → Fin w) → Finset G.Idx := fun q ↦
    box (fun μ ↦ P μ + i - (q.1 μ : ℕ)) fun μ ↦ q.2 μ + 1
  calc _ ≤ #(univ.image φ) := by
        refine card_le_card fun X hX ↦ ?_
        obtain ⟨-, hbox, hX, hQ⟩ := mem_filter.1 hX
        obtain ⟨c₀, hc₀, -⟩ := mem_enlargeIter.1 (mem_refine.1 hQ)
        obtain ⟨b, hb⟩ := isSmall_iff_exists_subset_box.1 hX
        obtain ⟨c, l, hl, rfl⟩ := hbox.exists_eq_box_of_subset_box ⟨c₀, hc₀⟩ hb
        have hQ' := mem_refine.1 hQ
        rw [enlargeIter_box fun μ ↦ (hl μ).1, mem_box] at hQ'
        refine mem_image.2 ⟨⟨fun μ ↦ ⟨(P μ - (c μ - (i : ZMod G.num))).val, ?_⟩,
          fun μ ↦ ⟨l μ - 1, by have := hl μ; omega⟩⟩, mem_univ _, ?_⟩
        · have h1 := mem_arc.1 (hQ' μ)
          have := hl μ
          exact h1.trans_le (by omega)
        · simp only [φ]
          congr 1
          · funext μ
            simp only [ZMod.natCast_zmod_val]
            ring
          · funext μ
            have := hl μ
            omega
    _ ≤ (w + 2 * i) ^ 4 * w ^ 4 := by
        refine card_image_le.trans ?_
        simp
    _ ≤ (w + 2 * i) ^ 4 * (w + 2 * i) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
    _ = (w + 2 * i) ^ 8 := by ring

end WilsonLoop.CubeGrid

end CoreLean
