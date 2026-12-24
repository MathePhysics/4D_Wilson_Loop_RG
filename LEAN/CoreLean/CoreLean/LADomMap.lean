module

public import CoreLean.LABadFn

@[expose] public section

/-! # The unions of cubes of `π_j` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the map `τ` carries the cubes of `π_n` … in `Z`"
and, for the old terms, the domains `X' ⊂ Y` at the scales `j ⩽ n`, `τ(X')` being the domain of the second setting.
The cubes of `π_j` are the cells of the side `s = L^{m_M + j}a₀` about the points of the lattice of the spacing `s`,
whose fine sites are sites (`latPt_spec`); a grid map whose vector is a multiple of `L^{m_M + j}` maps the centres of
the cells in `X̂` to centres of cells (`cellMap_lat`) and preserves membership in cells (`mem_cell_map`). The image of a
set `X` of the torus at the scale `j` is the union of the cells of the images of the centres of the cells of `π_j`
contained in `X` (`domMap`). For a union `X` of cells of `π_j` (`domCells_cubes`) whose centres lie in `X̂`:
* a fine site of `X̂` lies in `X` if and only if its image lies in `τ(X)` (`mem_domMap`);
* if moreover the fine sites within `L^{m_M+j}` of the centres lie in `X̂`, and `2L^{m_M+j}` is less than both periods,
  the fine sites of `τ(X)` are the images of those of `X` (`fineSet_domMap`), every site of a cell being an offset of
  its centre by at most `L^{m_M + j}` (`fine_near`).
* `domCells`, `domMap`, `domCells_cubes`, `mem_domMap`, `fineSet_domMap`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

namespace WGrid

/-- **The centres of the cells of `π_j` contained in `X`.** -/
def domCells (G : WGrid) (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.T.L G.T.mT)) :=
  {c | c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧ cell (piSide (S := G.T) G.S.mM j) c ⊆ X}

/-- **The image of `X` at the scale `j`**: the union of the cells of `π'_j` about the images of the centres of the
cells of `π_j` contained in `X`. -/
def domMap (G : WGrid) (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.T'.L G.T'.mT)) :=
  ⋃ c ∈ G.domCells j X, cell (piSide (S := G.T') G.S.mM j) (G.cellMap c)

variable {G : WGrid}

/-- **The centres of the cells of a union of cells are its centres.** -/
lemma domCells_cubes {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) :
    G.domCells j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) = C := by
  ext c
  constructor
  · rintro ⟨hcL, hsub⟩
    have hself : G.T.ef (crd G.T 0 c) ∈ cell (piSide (S := G.T) G.S.mM j) c := by
      rw [latPt_spec G.T hcL, mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos _ _) two_pos).le
    obtain ⟨c', hc'C, hc'⟩ := Set.mem_iUnion₂.1 (hsub hself)
    rw [cell_unique hmj hcL (hC hc'C) hself hc']
    exact hc'C
  · intro hc
    exact ⟨hC hc, Set.subset_biUnion_of_mem (u := fun c' => cell (piSide (S := G.T) G.S.mM j) c') hc⟩

/-- The sides of the cells of `π_j` agree in the two settings. -/
lemma piSide_corr (a b : ℕ) : piSide (S := G.T') a b = piSide (S := G.T) a b := by
  rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
  show ((G.S'.L ^ (a + b) : ℕ) : ℝ) * eta G.S'.L G.S'.k = ((G.S.L ^ (a + b) : ℕ) : ℝ) * eta G.S.L G.S.k
  rw [G.hL, G.hk]

/-- **A fine site of `X̂` lies in a union of cells with centres in `X̂` iff its image lies in the image.** -/
lemma mem_domMap {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X)
    {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    G.T'.ef (G.τ.map x) ∈ G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) ↔
      G.T.ef x ∈ ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c := by
  unfold domMap
  rw [domCells_cubes hmj hC]
  simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun c => and_congr_right fun hc => ?_
  rw [piSide_corr]
  exact G.mem_cell_map (hC hc) (hCX c hc) hx _

/-- **The fine sites of the image are the images of the fine sites** (see the module documentation). -/
lemma fineSet_domMap {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j))
    (hdeep : ∀ c ∈ C, ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ)) → ofs (crd G.T 0 c) w ∈ G.X)
    (hsm : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map '' fineSet G.T (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) =
      fineSet G.T' (G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c)) := by
  set P : ℕ := G.S.L ^ (G.S.mM + j) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X := fun c hc => by
    have := hdeep c hc 0 fun ν => by rw [Pi.zero_apply, abs_zero]; exact hP0
    rwa [GridMaps.ofs_zero] at this
  have hs : piSide (S := G.T) G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hs' : piSide (S := G.T') G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_corr, hs, a0_eq_real]
  have hhalf : ∀ (a : ℝ), 0 < a → (P : ℝ) * a / 2 ≤ (P : ℝ) * a := fun a ha => by
    have : (0 : ℝ) ≤ (P : ℝ) * a := by positivity
    linarith only [this]
  -- a fine site of a cell is an offset of its centre by at most `P`
  have hnear : ∀ (T : SeqDom) (c : Tor (ellT T.L T.mT)) (x : Site (SequenceAverages.N0 T)),
      ‖T.ef x - T.ef (crd T 0 c)‖ ≤ (P : ℝ) * SequenceAverages.a0 T / 2 →
      x = ofs (crd T 0 c) (fun ν => (x ν - crd T 0 c ν).valMinAbs) ∧
        ∀ ν, |(x ν - crd T 0 c ν).valMinAbs| ≤ (P : ℤ) := fun T c x h =>
    fine_near T (h.trans (hhalf _ (CoreLean.SequenceAverages.a0_pos T)))
  ext x'
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.1 hx
    have hxc' : ‖G.T.ef x - G.T.ef (crd G.T 0 c)‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T / 2 := by
      rw [latPt_spec G.T (hC hcC), ← hs]; exact mem_cell.1 hxc
    obtain ⟨e, hw⟩ := hnear G.T c x hxc'
    have hxX : x ∈ G.X := by rw [e]; exact hdeep c hcC _ hw
    exact (mem_domMap hmj hC hCX hxX).2 hx
  · intro hx'
    have hx'' : G.T'.ef x' ∈ G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) := hx'
    unfold domMap at hx''
    rw [domCells_cubes hmj hC] at hx''
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.1 hx''
    have hxc' : ‖G.T'.ef x' - G.T'.ef (G.τ.map (crd G.T 0 c))‖ ≤ (P : ℝ) * SequenceAverages.a0 G.T' := by
      have h := mem_cell.1 hxc
      rw [hs'] at h
      exact h.trans (hhalf _ (CoreLean.SequenceAverages.a0_pos G.T'))
    obtain ⟨e, hw⟩ := fine_near G.T' hxc'
    set w : Fin 4 → ℤ := fun ν => (x' ν - G.τ.map (crd G.T 0 c) ν).valMinAbs with hwdef
    have hx₁ : ofs (crd G.T 0 c) (w ∘ G.τ.σ) ∈ G.X := hdeep c hcC _ fun ν => hw (G.τ.σ ν)
    have hτ : G.τ.map (ofs (crd G.T 0 c) (w ∘ G.τ.σ)) = x' := by
      have hwσ : ∀ i, |(w ∘ G.τ.σ) i| ≤ (P : ℤ) := fun i => hw (G.τ.σ i)
      refine (G.τ.map_ofs (hCX c hcC) hx₁ (fun i => by linarith only [hwσ i, hsm, abs_nonneg ((w ∘ G.τ.σ) i)])
        (fun i => by linarith only [hwσ i, hsm', abs_nonneg ((w ∘ G.τ.σ) i)])).trans ?_
      rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact e.symm
    refine ⟨ofs (crd G.T 0 c) (w ∘ G.τ.σ), ?_, hτ⟩
    show G.T.ef (ofs (crd G.T 0 c) (w ∘ G.τ.σ)) ∈ ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c
    refine (mem_domMap hmj hC hCX hx₁).1 ?_
    rw [hτ]
    exact hx'

end WGrid
end GridMaps
end CoreLean
