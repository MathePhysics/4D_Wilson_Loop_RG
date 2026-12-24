module

public import CoreLean.CubeGeometry
public import CoreLean.LAIII18

@[expose] public section

/-! # `prop:localised-action`(iii): `#(Y) ⩽ 5⁴#(Y₀)` for `Y = Y₀^{∼2}`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": "`#(Y) ⩽ 5⁴#(Y₀)`" for
`Y₀^{∼2} = Y`. A cube of `Y₀^{∼2}` is within the distance `2s` (`s` the side of `π_n`, the sup-norm) of a cube of
`Y₀`; the centres lie on the lattice of the spacing `s`, so that there are at most `5⁴` of them about each cube of `Y₀`.

* `latC_round`, `lat_round`: a lattice vector of the norm at most `(j + ½)a` has the norm at most `ja` (`latC_norm`: the
  norm of a lattice coordinate is a multiple of `a`).
* `tilde_cubesOf`: `(⋃_{d ∈ D} cell_s(d))^∼ = ⋃_{d ∈ D ∪ E} cell_s(d)` with `E` the lattice centres of the cells which
  touch a cell contained in the union.
* `near_of_tilde`: for `D` on the lattice, a lattice centre `c` with `cell_s(c) ⊆ (⋃_D cell_s)^∼` has some `d ∈ D` with
  `‖c − d‖ ⩽ s`; `near_of_tilde2`: for `∼2`, `‖c − d‖ ⩽ 2s`.
* `card_enl2Cells_le`: `#(Y₀^{∼2}) ⩽ 5⁴#(Y₀)`. -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies

/-- A lattice coordinate of the norm at most `(j + ½)a` has the norm at most `ja`. -/
theorem latC_round {p a : ℝ} {M : ℕ} (ha : 0 < a) (hM : 0 < M) (hp : p = M * a) {t : AddCircle p}
    (ht : t ∈ LatC p a) {j : ℕ} (hn : ‖t‖ ≤ (j + 1 / 2) * a) : ‖t‖ ≤ j * a := by
  obtain ⟨r, rfl⟩ := ht
  obtain ⟨s, -, hs, -⟩ := latC_norm ha hM hp r
  rw [hs] at hn ⊢
  have h1 : |(s : ℝ)| ≤ j + 1 / 2 := le_of_mul_le_mul_right hn ha
  have h2 : |s| ≤ (j : ℤ) := by
    have h4 : ((|s| : ℤ) : ℝ) ≤ (j : ℝ) + 1 / 2 := by rw [Int.cast_abs]; exact h1
    by_contra hc
    push Not at hc
    have h5 : (((j : ℤ) + 1 : ℤ) : ℝ) ≤ ((|s| : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at h5
    linarith only [h1, h5]
  have h3 : |(s : ℝ)| ≤ (j : ℝ) := by rw [← Int.cast_abs]; exact_mod_cast h2
  exact mul_le_mul_of_nonneg_right h3 ha.le

/-- A lattice vector of the norm at most `(j + ½)a` has the norm at most `ja`. -/
theorem lat_round {p a : ℝ} {M : ℕ} (ha : 0 < a) (hM : 0 < M) (hp : p = M * a) {z : Tor p}
    (hz : z ∈ Lat p a) {j : ℕ} (hn : ‖z‖ ≤ (j + 1 / 2) * a) : ‖z‖ ≤ j * a := by
  have hj : (0 : ℝ) ≤ j * a := by positivity
  refine (pi_norm_le_iff_of_nonneg hj).2 fun ν => ?_
  exact latC_round ha hM hp (hz ν) ((norm_le_pi_norm z ν).trans hn)

variable (S : SeqDom)

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **`∼` of a union of cubes** (see the module documentation). -/
theorem tilde_cubesOf (s : ℝ) (D : Set Torus) :
    RetainedSmallField.tilde S s (RetainedSmallField.cubesOf S s D) =
      RetainedSmallField.cubesOf S s (D ∪ {c' | c' ∈ Lat (ellT S.L S.mT) s ∧
        ∃ c ∈ RetainedSmallField.gridCentres S s (RetainedSmallField.cubesOf S s D),
          RetainedSmallField.Touch S s c c'}) := by
  unfold RetainedSmallField.tilde RetainedSmallField.cubesOf
  rw [Set.biUnion_union]

/-- **The cubes of `X^∼` are near those of `X`** (see the module documentation). -/
theorem near_of_tilde {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s) {D : Set Torus}
    (hD : D ⊆ Lat (ellT S.L S.mT) s) {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) s)
    (hsub : cell s c ⊆ RetainedSmallField.tilde S s (RetainedSmallField.cubesOf S s D)) :
    ∃ d ∈ D, ‖c - d‖ ≤ s := by
  have hpos : Fact (0 < ellT S.L S.mT) := ⟨by rw [hp]; positivity⟩
  -- two lattice points in one cell are equal
  have hsame : ∀ {x y : Torus}, x ∈ Lat (ellT S.L S.mT) s → y ∈ Lat (ellT S.L S.mT) s → ‖x - y‖ ≤ s / 2 →
      ‖x - y‖ ≤ 0 := fun hx hy h => by
    have := lat_round hs hM hp (lat_sub hx hy) (j := 0) (by push_cast; linarith only [h])
    simpa using this
  have hcc : c ∈ cell s c := by
    rw [mem_cell, sub_self, norm_zero]; positivity
  rcases hsub hcc with hX | hE
  · obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hX
    have := hsame hc (hD hd) (mem_cell.1 hcd)
    exact ⟨d, hd, this.trans hs.le⟩
  · obtain ⟨c', ⟨hc'L, c₁, ⟨hc₁L, hc₁X⟩, htouch⟩, hcc'⟩ := Set.mem_iUnion₂.1 hE
    -- `c = c'`
    have h1 := hsame hc hc'L (mem_cell.1 hcc')
    -- `c₁` is a cube of `D`
    have hc₁c₁ : c₁ ∈ cell s c₁ := by rw [mem_cell, sub_self, norm_zero]; positivity
    obtain ⟨d, hd, hc₁d⟩ := Set.mem_iUnion₂.1 (hc₁X hc₁c₁)
    have h2 := hsame hc₁L (hD hd) (mem_cell.1 hc₁d)
    -- the touching cells: `‖c' − c₁‖ ⩽ s`
    have h3 : ‖c' - c₁‖ ≤ s := CubeGeometry.cells_touch_iff.1 htouch
    refine ⟨d, hd, ?_⟩
    calc ‖c - d‖ = ‖(c - c') + (c' - c₁) + (c₁ - d)‖ := by congr 1; abel
      _ ≤ ‖c - c'‖ + ‖c' - c₁‖ + ‖c₁ - d‖ := norm_add₃_le
      _ ≤ 0 + s + 0 := by gcongr
      _ = s := by ring

/-- **The cubes of `X^{∼2}` are within `2s` of those of `X`** (see the module documentation). -/
theorem near_of_tilde2 {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s) {D : Set Torus}
    (hD : D ⊆ Lat (ellT S.L S.mT) s) {c : Torus} (hc : c ∈ Lat (ellT S.L S.mT) s)
    (hsub : cell s c ⊆ RetainedSmallField.tildeIter S s 2 (RetainedSmallField.cubesOf S s D)) :
    ∃ d ∈ D, ‖c - d‖ ≤ 2 * s := by
  set E := {c' | c' ∈ Lat (ellT S.L S.mT) s ∧ ∃ c ∈ RetainedSmallField.gridCentres S s
    (RetainedSmallField.cubesOf S s D), RetainedSmallField.Touch S s c c'} with hE
  have hiter : RetainedSmallField.tildeIter S s 2 (RetainedSmallField.cubesOf S s D) =
      RetainedSmallField.tilde S s (RetainedSmallField.cubesOf S s (D ∪ E)) := by
    rw [← tilde_cubesOf]; rfl
  rw [hiter] at hsub
  have hDE : D ∪ E ⊆ Lat (ellT S.L S.mT) s := Set.union_subset hD fun x hx => hx.1
  obtain ⟨d₁, hd₁, hcd₁⟩ := near_of_tilde S hs hM hp hDE hc hsub
  rcases hd₁ with hd₁ | ⟨hd₁L, hd₁E⟩
  · exact ⟨d₁, hd₁, hcd₁.trans (by linarith only [hs])⟩
  · -- `d₁ ∈ E` is within `s` of a cube of `D`
    have hd₁sub : cell s d₁ ⊆ RetainedSmallField.tilde S s (RetainedSmallField.cubesOf S s D) := by
      intro x hx
      exact Or.inr (Set.mem_iUnion₂.2 ⟨d₁, ⟨hd₁L, hd₁E⟩, hx⟩)
    obtain ⟨d, hd, hd₁d⟩ := near_of_tilde S hs hM hp hD hd₁L hd₁sub
    refine ⟨d, hd, ?_⟩
    calc ‖c - d‖ = ‖(c - d₁) + (d₁ - d)‖ := by congr 1; abel
      _ ≤ ‖c - d₁‖ + ‖d₁ - d‖ := norm_add_le _ _
      _ ≤ s + s := add_le_add hcd₁ hd₁d
      _ = 2 * s := by ring

variable (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`#(Y₀^{∼2}) ⩽ 5⁴#(Y₀)`** (see the module documentation). -/
theorem card_enl2Cells_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hnk : n ≤ S.k)
    (Y₀ : Finset (Tor (ellT (TT).L (TT).mT))) (hY₀ : Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset) :
    (enl2Cells S n mw hmw' hC hmn Y₀).card ≤ Y₀.card * 5 ^ 4 := by
  have hs : 0 < RetainedSmallField.gridSide S (S.L ^ S.mM) n := RetainedSmallField.gridSide_pos S S.mM n
  have hNpos : 0 < RetainedSmallField.scaleCells S n := by
    unfold RetainedSmallField.scaleCells; have := S.Lpos; positivity
  have : NeZero (RetainedSmallField.scaleCells S n) := ⟨hNpos.ne'⟩
  have hper := RetainedSmallField.scale_period S hnk
  have hp : ellT S.L S.mT = (RetainedSmallField.scaleCells S n : ℝ) * RetainedSmallField.gridSide S (S.L ^ S.mM) n := by
    rw [← hper, mul_comm]
  have hD : ((Y₀ : Set (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT S.L S.mT))) ⊆ Lat (ellT S.L S.mT) (RetainedSmallField.gridSide S (S.L ^ S.mM) n) :=
    fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hY₀ hc)
  have h := card_lat_points_le hs hper (enl2Cells S n mw hmw' hC hmn Y₀) Y₀ 4 fun c hc => by
    obtain ⟨hcL, hcsub⟩ := Finset.mem_filter.1 hc
    have hcL' := (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 hcL
    obtain ⟨d, hd, hcd⟩ := near_of_tilde2 S hs hNpos hp hD hcL' hcsub
    refine ⟨hcL', d, hd, mem_cell.2 ?_⟩
    push_cast
    linarith only [hcd]
  exact h

end RetainedUnit
end CoreLean
