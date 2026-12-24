module

public import CoreLean.TermGeometry2
public import CoreLean.LADomLoc

@[expose] public section

/-! # The level and the diameter of the old terms in the region

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "in both settings the constituents with centres in `Y` are
indexed by the terms with `X_τ ⊂ Y`, all of the level `n + 1`, … and by the rule of `def:old-terms`(iii) with this
level, which refers to the scale and the diameter only". A set `X` whose points within `2Ma_n` are at the distance at
least `10Ma_n` from the complement of `Ω_{n+1}` (the hypothesis of the proposition on `Λ`, for `X ⊂ Λ`) has the level
`n + 1`: the points of `Z^{(n+1)}_X` lie within `2Ma_n` of `X`, and `b_{n+1}` vanishes at a point at the distance at
least `10Ma_n` from `Ω_{n+1}^c` (`scale_partition_ii_zero`) (`level_eq_top`). The diameter of a union of cells of a
side `a` is `max ‖c − c'‖ + a` over its centres, if it is less than half the period (`diam_cells_iff`): a point of a
cell is within `a/2` of the centre, and at a coordinate `ν` where `‖c − c'‖` is attained, moving the two points of the
cells by `λ/2` in the direction of the representative `r` of `(c − c')_ν`, `λ = min(a, p/2 − |r|)`, gives two points
whose `ν`-th coordinates differ by `|r| + λ`. Since `cellMap` preserves the distances of good centres
(`norm_cellMap_sub`), the diameters of `X` and of `τ(X)` agree (`diam_domMap_iff`).
* `level_eq_top`, `diam_cells_iff`, `diam_domMap_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages StepCubes

/-- **The level `n + 1`** (see the module documentation). -/
theorem level_eq_top {S : SeqDom} {n : ℕ} (hn : n ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : ∀ y, (∃ x ∈ X, ‖y - x‖ ≤ 2 * stepSide S n) → ∀ w ∉ S.Ω (n + 1), 10 * stepSide S n ≤ ‖y - w‖) :
    level S n X = n + 1 := by
  refine le_antisymm (level_spec n X).1 (le_level (by omega) le_rfl fun y hy => ?_)
  obtain ⟨x, hx, hyx⟩ := Zl_near hy
  rw [show n + 1 - 1 = n by omega] at hyx ⊢
  exact scale_partition_ii_zero hn (hX y ⟨x, hx, hyx.le⟩)

end RetainedSmallField

namespace Lattices

variable {p : ℝ} [Fact (0 < p)]

/-- **The diameter of a union of cells** (see the module documentation). -/
theorem diam_cells_iff {a s : ℝ} (ha : 0 ≤ a) (hs : s < p / 2) {C : Set (Tor p)} :
    (∀ x ∈ ⋃ c ∈ C, cell a c, ∀ y ∈ ⋃ c ∈ C, cell a c, ‖x - y‖ ≤ s) ↔ ∀ c ∈ C, ∀ c' ∈ C, ‖c - c'‖ + a ≤ s := by
  have hp : 0 < p := Fact.out
  constructor
  · intro h c hc c' hc'
    set t := c - c' with htdef
    obtain ⟨ν, hν⟩ := exists_coord_eq t
    set r := StepCubes.rep p (t ν) with hrdef
    have hr := StepCubes.rep_mem p (t ν)
    have hrabs : |r| ≤ p / 2 := abs_le.2 ⟨hr.1, hr.2.le⟩
    have hcoe : ((r : ℝ) : AddCircle p) = t ν := StepCubes.coe_rep p (t ν)
    have hnr : ‖t ν‖ = |r| := by
      rw [← hcoe]; exact (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by rw [abs_of_pos hp]; exact hrabs)
    set σ : ℝ := if 0 ≤ r then 1 else -1 with hσ
    set lam : ℝ := min a (p / 2 - |r|) with hlam
    have hlam0 : 0 ≤ lam := le_min ha (by linarith only [hrabs])
    have hlama : lam ≤ a := min_le_left _ _
    have hlamp : |r| + lam ≤ p / 2 := by have := min_le_right a (p / 2 - |r|); linarith only [this]
    have hσabs : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
    have hσr : |r + σ * lam| = |r| + lam := by
      rw [hσ]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith only [h0, hlam0])]
      · push_neg at h0
        rw [neg_one_mul, abs_of_neg h0, abs_of_nonpos (by linarith only [h0, hlam0])]
        ring
    set e : Tor p := Pi.single ν (((σ * lam / 2 : ℝ)) : AddCircle p) with hedef
    have hen : ‖e‖ ≤ a / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by linarith only [ha])).2 fun μ => ?_
      rw [hedef]
      by_cases hμ : μ = ν
      · subst hμ
        rw [Pi.single_eq_same]
        refine (norm_coe_le _).trans ?_
        rw [abs_div, abs_mul, hσabs, one_mul, abs_of_nonneg hlam0, abs_two]
        linarith only [hlama]
      · rw [Pi.single_eq_of_ne hμ, norm_zero]; linarith only [ha]
    have hx : c + e ∈ ⋃ c ∈ C, cell a c :=
      Set.mem_iUnion₂.2 ⟨c, hc, by rw [mem_cell, add_sub_cancel_left]; exact hen⟩
    have hy : c' - e ∈ ⋃ c ∈ C, cell a c :=
      Set.mem_iUnion₂.2 ⟨c', hc', by rw [mem_cell, sub_sub_cancel_left, norm_neg]; exact hen⟩
    have hxy := h _ hx _ hy
    have hcoord : (c + e - (c' - e)) ν = ((r + σ * lam : ℝ) : AddCircle p) := by
      have e1 : c + e - (c' - e) = t + (e + e) := by rw [htdef]; abel
      rw [e1, Pi.add_apply, Pi.add_apply, hedef, Pi.single_eq_same, ← hcoe, ← AddCircle.coe_add,
        ← AddCircle.coe_add]
      congr 1; ring
    have hnc : ‖(c + e - (c' - e)) ν‖ = |r| + lam := by
      rw [hcoord, (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by rw [abs_of_pos hp, hσr]; exact hlamp), hσr]
    have hle : |r| + lam ≤ s := (hnc ▸ coord_le _ ν).trans hxy
    by_cases hla : lam = a
    · rw [hν, hnr, ← hla]; exact hle
    · have : lam = p / 2 - |r| := by
        rcases min_choice a (p / 2 - |r|) with h1 | h1
        · exact absurd (hlam.trans h1) hla
        · exact hlam.trans h1
      rw [this] at hle
      linarith only [hle, hs]
  · intro h x hx y hy
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨c', hc', hyc⟩ := Set.mem_iUnion₂.1 hy
    have h1 := mem_cell.1 hxc
    have h2 := mem_cell.1 hyc
    have e1 : x - y = (x - c) + (c - c') - (y - c') := by abel
    rw [e1]
    have t1 := norm_sub_le ((x - c) + (c - c')) (y - c')
    have t2 := norm_add_le (x - c) (c - c')
    have := h c hc c' hc'
    linarith only [t1, t2, this, h1, h2]

end Lattices

namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField

variable {G : WGrid}

/-- **The diameters of `X` and `τ(X)` agree** (see the module documentation). -/
theorem diam_domMap_iff {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X) {s : ℝ}
    (hs : s < ellT G.T.L G.T.mT / 2) (hs' : s < ellT G.T'.L G.T'.mT / 2) :
    (∀ x ∈ G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c),
        ∀ y ∈ G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c), ‖x - y‖ ≤ s) ↔
      ∀ x ∈ ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c, ∀ y ∈ ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c,
        ‖x - y‖ ≤ s := by
  have ha : 0 ≤ piSide (S := G.T) G.S.mM j := (piSide_pos _ _).le
  have ha' : 0 ≤ piSide (S := G.T') G.S.mM j := (piSide_pos _ _).le
  have hgood : ∀ c ∈ C, GoodCell (G := G) c := fun c hc => ⟨latPt_spec G.T (hC hc), hCX c hc⟩
  rw [domMap_cubes hmj hC, diam_cells_iff ha' hs', diam_cells_iff ha hs, piSide_corr]
  constructor
  · intro h c hc c' hc'
    have := h _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    rwa [norm_sub_rev, norm_cellMap_sub (hgood c hc) (hgood c' hc'), norm_sub_rev] at this
  · rintro h _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    rw [norm_sub_rev, norm_cellMap_sub (hgood c hc) (hgood c' hc'), norm_sub_rev]
    exact h c hc c' hc'

end WGrid
end GridMaps
end CoreLean
