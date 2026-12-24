module

public import CoreLean.LAConsMapK3
public import CoreLean.LAKCube1
public import CoreLean.LAKCube4

@[expose] public section

/-! # The sets and the boxes of the contributing terms of `𝖪_□`

BALABAN_CORE.tex, `eq:cube-constituent`, `def:old-terms` and the proof of `prop:localised-action`(ii): for a good cube
`□` of the step and a term `τ` treated by its box at whose box `ζ_□` does not vanish:
* the set `X_τ` lies within `5s` of the corner `sk`, `s = Ma_n` (`set_near_corner`): the box lies within
  `2Ma_{λ−1} ≤ 2s` of `X_τ` (`Zl_near`), a site where `ζ_□ ≠ 0` within `2s` of the corner (`near_of_scaleZeta_ne`), and
  the diameter of `X_τ` is at most `Ma_{λ−1} ≤ s` (`TreatedByBox`); so `X_τ ⊂ □₀` (`near_cube0`) and its centre lies in
  `□̂₀ ⊂ Y` (`hatCells_mono`);
* a fine site of `□₀` lies within `s/2` of a centre of `Y` (`site_near_Y`);
* a union of cells of the side `a ≤ s` about good points of `□₀` and its image have the level `n + 1`: the points within
  `2s` of them lie within `3s` of a centre of `Y`, resp. of its image (`levels_top`, the margins of `YRegion`), so the
  fine sites of their boxes correspond (`box_cells_map`, `Zl_map`).
* `set_near_corner`, `near_cube0`, `hatCells_mono`, `site_near_Y`, `levels_top`, `box_cells_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex StepCubes RetainedUnit

/-- **The set of a contributing term lies within `5s` of the corner.** -/
lemma set_near_corner (S : SeqDom) {n : ℕ} (OD : OldTermData S n) (k : Fin 4 → Fin (stepQ S n)) (hk : IsGood S n k)
    {τ : OldTerm S} (hτ : KCond OD (Fin.last n) ⟨k, hk⟩ τ) :
    ∀ x ∈ τ.set, ‖x - kPt S n k‖ ≤ 5 * stepSide S n := by
  obtain ⟨-, hTr, -, x₁, hx₁, hζ⟩ := hτ
  have hs := stepSide_pos S n
  have h1 : scaleZeta S n k (S.ef x₁) ≠ 0 := left_ne_zero_of_mul hζ
  have hn1 : ‖S.ef x₁ - kPt S n k‖ ≤ 2 * stepSide S n :=
    (pi_norm_le_iff_of_nonneg (by linarith only [hs])).2 (near_of_scaleZeta_ne S k h1)
  obtain ⟨x₀, hx₀, hx₁₀⟩ := Zl_near hx₁
  have hl := (level_spec n τ.set).1
  have hsl : stepSide S (level S n τ.set - 1) ≤ stepSide S n := by
    have e := stepSide_add (S := S) (level S n τ.set - 1) (n - (level S n τ.set - 1))
    rw [show level S n τ.set - 1 + (n - (level S n τ.set - 1)) = n by omega] at e
    rw [e]
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - (level S n τ.set - 1)) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have := stepSide_pos S (level S n τ.set - 1)
    calc stepSide S (level S n τ.set - 1) = 1 * stepSide S (level S n τ.set - 1) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hL1 this.le
  intro x hx
  have hd := hTr.2 x hx x₀ hx₀
  have e : x - kPt S n k = (x - x₀) - (S.ef x₁ - x₀) + (S.ef x₁ - kPt S n k) := by abel
  rw [e]
  have t1 := norm_add_le ((x - x₀) - (S.ef x₁ - x₀)) (S.ef x₁ - kPt S n k)
  have t2 := norm_sub_le (x - x₀) (S.ef x₁ - x₀)
  linarith only [t1, t2, hd, hx₁₀, hn1, hsl]

/-- **A point within `11s/2` of the corner lies in `□₀`.** -/
lemma near_cube0 (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {x : Tor (ellT S.L S.mT)}
    (hx : ‖x - kPt S n k‖ ≤ 11 / 2 * stepSide S n) : x ∈ cube0 S n k := by
  have hs := stepSide_pos S n
  rw [cube0_eq_cell S hn k, cornerPt_eq_offset, mem_cell]
  refine (pi_norm_le_iff_of_nonneg (by linarith only [hs])).2 fun ν => ?_
  rw [Pi.sub_apply, ← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  have h3 := norm_coe_le (p := ellT S.L S.mT) (stepSide S n / 2)
  rw [abs_of_pos (by linarith only [hs])] at h3
  have h4 := norm_le_pi_norm (x - kPt S n k) ν
  rw [Pi.sub_apply] at h4
  linarith only [h3, h4, hx, hs]

/-- **The centre of a set is monotone in the set.** -/
lemma hatCells_mono (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    {Xs Xs' : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))} (h : Xs ⊆ Xs') :
    hatCells S n mw hmw' hC hmn Xs ⊆ hatCells S n mw hmw' hC hmn Xs' := by
  intro c hc
  obtain ⟨hcL, x, hx, hxc⟩ := Finset.mem_filter.1 hc
  exact Finset.mem_filter.2 ⟨hcL, x, h hx, hxc⟩

/-- **A union of cells of the side `a ≤ s` about points within `s/2` of points with margins `3s` has the level
`n + 1`.** -/
lemma level_top_gen (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {Yc : Set (Tor (ellT S.L S.mT))}
    (hmarg : ∀ c ∈ Yc, ∀ y : Tor (ellT S.L S.mT), ‖y - c‖ ≤ 3 * stepSide S n →
      ∀ w : Tor (ellT S.L S.mT), w ∉ S.Ω (n + 1) → 10 * stepSide S n ≤ ‖y - w‖)
    {C : Set (Tor (ellT S.L S.mT))} {a : ℝ} (has : a ≤ stepSide S n)
    (hCY : ∀ c ∈ C, ∃ cY ∈ Yc, ‖c - cY‖ ≤ stepSide S n / 2) :
    level S n (⋃ c ∈ C, cell a c) = n + 1 := by
  refine level_eq_top hn fun y ⟨x, hx, hyx⟩ w hw => ?_
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨cY, hcY, hccY⟩ := hCY c hc
  refine hmarg cY hcY y ?_ w hw
  have h1 := mem_cell.1 hxc
  have e : y - cY = (y - x) + (x - c) + (c - cY) := by abel
  rw [e]
  have t1 := norm_add_le ((y - x) + (x - c)) (c - cY)
  have t2 := norm_add_le (y - x) (x - c)
  linarith only [t1, t2, h1, hyx, hccY, has]

namespace WGrid

variable {G : WGrid}

/-- **A fine site of `□₀` lies within `s/2` of a centre of `Y`.** -/
lemma site_near_Y (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (k : Fin 4 → Fin (stepQ G.S G.n)) (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
    {x : Site (SequenceAverages.N0 G.T)} (hx : G.T.ef x ∈ cube0 G.S G.n k) :
    ∃ cY ∈ Y, ‖G.T.ef x - cY‖ ≤ stepSide G.S G.n / 2 := by
  obtain ⟨c, hcY, -, hxc⟩ := site_cell_of_hat hab hsub hx
  refine ⟨c, hcY, ?_⟩
  have := mem_cell.1 hxc
  rwa [← stepSide_eq_piSideS] at this

variable (hmM : G.S'.mM = G.S.mM) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)

include hmM hR in
/-- **A union of cells of the side `a ≤ s` about good points within `s/2` of centres of `Y`, and its image, have the
level `n + 1`** (see the module documentation). -/
theorem levels_top {C : Set (Tor (ellT G.T.L G.T.mT))} {a : ℝ} (ha : 0 ≤ a) (has : a ≤ stepSide G.S G.n)
    (hCY : ∀ c ∈ C, GoodCell (G := G) c ∧ ∃ cY ∈ Y, ‖c - cY‖ ≤ stepSide G.S G.n / 2) :
    level G.S G.n (⋃ c ∈ C, cell a c) = G.n + 1 ∧
      level G.S' G.n (⋃ d ∈ G.cellMap '' C, cell a d) = G.n + 1 := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hmk' : G.n ≤ G.S'.k := by have := G.hjk; rw [G.hk]; omega
  have hs' : stepSide G.S' G.n = stepSide G.S G.n := stepSide_corr hmM G.n
  have hYg : ∀ cY ∈ Y, GoodCell (G := G) cY := fun cY hcY => by
    refine ⟨latPt_spec G.T (hR.lat cY hcY), ?_⟩
    have := hR.deep cY hcY 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  refine ⟨level_top_gen G.S hmk (Yc := (Y : Set (Tor (ellT G.T.L G.T.mT)))) (fun c hc => hR.marg c hc) has
    fun c hc => (hCY c hc).2, ?_⟩
  refine level_top_gen G.S' hmk' (Yc := G.cellMap '' (Y : Set (Tor (ellT G.T.L G.T.mT))))
    (fun c' hc' y hy w hw => ?_) (by rw [hs']; exact has) (fun d hd => ?_)
  · obtain ⟨cY, hcY, rfl⟩ := hc'
    exact hR.marg' cY hcY y hy w hw
  · obtain ⟨c, hc, rfl⟩ := hd
    obtain ⟨hcg, cY, hcY, hccY⟩ := hCY c hc
    refine ⟨G.cellMap cY, ⟨cY, hcY, rfl⟩, ?_⟩
    rw [hs']
    exact (norm_cellMap_sub (hYg cY hcY) hcg).trans_le hccY

variable (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (k : Fin 4 → Fin (stepQ G.S G.n))
  (hsub : hatCells G.S G.n G.mw G.hmw G.hC hab (cube0 G.S G.n k) ⊆ Y)
  (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)

include hmM hR hvd hdN hdN' h10 h10' hab hab' hsub hkX in
/-- **The fine sites of the boxes of a union of cells of the side `a ≤ s` about good points within `5s` of the corner
and of its image correspond**, and those of the first lie within `8P` fine steps of the corner's fine site. -/
theorem box_cells_map {C : Set (Tor (ellT G.T.L G.T.mT))} (hCg : ∀ c ∈ C, GoodCell (G := G) c)
    (hCn : ∀ c ∈ C, ‖c - G.T.ef (crd G.T 0 (kPt G.S G.n k))‖ ≤ 5 * stepSide G.S G.n) {a : ℝ} (ha : 0 ≤ a)
    (has : a ≤ stepSide G.S G.n) :
    G.τ.map '' fineSet G.T (Zl G.S (level G.S G.n (⋃ c ∈ C, cell a c)) (⋃ c ∈ C, cell a c)) =
        fineSet G.T' (Zl G.S' (level G.S' G.n (⋃ d ∈ G.cellMap '' C, cell a d)) (⋃ d ∈ G.cellMap '' C, cell a d)) ∧
      ∀ x ∈ fineSet G.T (Zl G.S (level G.S G.n (⋃ c ∈ C, cell a c)) (⋃ c ∈ C, cell a c)), ∃ u : Fin 4 → ℤ,
        (∀ ν, |u ν| ≤ 8 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) ∧ x = ofs (crd G.T 0 (kPt G.S G.n k)) u := by
  have hmk : G.n ≤ G.S.k := by have := G.hjk; omega
  have hd := deep_of_F3 hab hR k hsub
  have hs := stepSide_pos G.S G.n
  have hz : G.T.ef (crd G.T 0 (kPt G.S G.n k)) = kPt G.S G.n k := by
    have hkL := kPt_lat G.S G.n k
    rw [CoreLean.RetainedSmallField.stepSide_eq] at hkL
    exact ef_crd_of_lat G.T hkL
  -- the centres are fine sites of `□₀`, near centres of `Y`
  have hCY : ∀ c ∈ C, GoodCell (G := G) c ∧ ∃ cY ∈ Y, ‖c - cY‖ ≤ stepSide G.S G.n / 2 := by
    intro c hc
    have hc0 : G.T.ef (crd G.T 0 c) ∈ cube0 G.S G.n k := by
      rw [(hCg c hc).1]
      refine near_cube0 G.S hmk k ?_
      have := hCn c hc
      rw [hz] at this
      exact this.trans (by linarith only [hs])
    obtain ⟨cY, hcY, h⟩ := site_near_Y hab k hsub hc0
    rw [(hCg c hc).1] at h
    exact ⟨hCg c hc, cY, hcY, h⟩
  obtain ⟨hl, hl'⟩ := levels_top hmM hR ha has hCY
  rw [hl, hl']
  exact Zl_map hmM hvd hdN hdN' h10 h10' hab hab' k hd hkX hCg hCn ha has

end WGrid
end GridMaps
end CoreLean
