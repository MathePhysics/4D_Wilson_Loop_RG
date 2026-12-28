module

public import CoreLean.GridDG3
public import CoreLean.LACentres
public import CoreLean.LAConn1

@[expose] public section

/-! # The centres of the constituents are connected unions of cubes of `π_n`

Proof of `prop:localised-action`: "The centres are connected unions of cubes of `π_n`: two cubes of a grid finer than
`π_n` which share a wall lie in one cube of `π_n` or in two which share a wall".

Every site of the torus lies in exactly one cube of `π_n` (`cell_unique`, `L` odd); `parC z` is the centre of a cube of
`π_n` containing `z`. If two sites differ by `δ ⩽ s/2` in the coordinate `μ` only (`s` the side of `π_n`), their
cubes agree in the other coordinates (the cube with the centre of the first in the coordinates `ν ≠ μ` and of the
second in the coordinate `μ` contains the second site, so it is its cube), and their centres differ by a point of the
lattice of norm at most `s/2 + δ + s/2 ⩽ 3s/2` in the coordinate `μ`, that is by `0` or `± s` (`latC_small_iff`):
the cubes are equal or share a wall (`parC_step`). So the cubes of `π_n` which contain the sites of a set `D` of sites
joined by such steps form a wall-connected set (`hatCells_wconn`), and:

* `hatCells_ball_wconn`: the sites in a closed ball are joined by steps `± a₀` (`lat_ball_wconn`); this gives the
  centres `□̂₀` of the cubes `□₀ = □^{∼5}` (`hat_cube0_wconn`) and `X̂'` of the cubes `X'` of the action terms
  (`hat_actCube_wconn`);
* `hat_domain_wconn`: for a domain `X ∈ 𝐃_j`, `j ⩽ n`, the centres of its cubes are joined by steps `± a_j`, and each
  site of `X` lies in the cube of `π_n` of the centre of its cube of `π_j` (`cell_sub_cell_of_mem`, `L` odd); for
  `j = n` the cubes of `X` are those of `X̂`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages

variable (W : SeqDom)

/-- **The lattice points of side `a₀` are the sites.** -/
lemma exists_ef_of_lat {z : Tor (ellT W.L W.mT)} (hz : z ∈ Lat (ellT W.L W.mT) (sp W.L W.k 0)) :
    ∃ x : Site (SequenceAverages.N0 W), W.ef x = z := by
  have h := range_emb (N := SequenceAverages.N0 W) (L := W.L) (k := W.k) (m := W.mT) W.Lpos
    (SequenceAverages.N0_eq W)
  have : z ∈ range (emb (N := SequenceAverages.N0 W) W.L W.k W.mT) := by rw [h]; exact hz
  exact this

lemma ef_lat (x : Site (SequenceAverages.N0 W)) : W.ef x ∈ Lat (ellT W.L W.mT) (sp W.L W.k 0) :=
  W.ef_mem_TL0 x

/-- **The lattice of a grid `π_j` lies in that of the sites.** -/
lemma lat_piSide_sub (m j : ℕ) :
    Lat (ellT W.L W.mT) (piSide (S := W) m j) ⊆ Lat (ellT W.L W.mT) (sp W.L W.k 0) := by
  intro c hc ν
  obtain ⟨r, hr⟩ := hc ν
  have e : piSide (S := W) m j = ((W.L ^ (m + j) : ℕ) : ℝ) * sp W.L W.k 0 := by
    rw [piSide_eq]; simp [sp]
  refine ⟨r * ((W.L ^ (m + j) : ℕ) : ℤ), ?_⟩
  rw [hr, e]
  push_cast
  ring_nf

lemma ellT_eq_sp0 : ellT W.L W.mT = ((SequenceAverages.N0 W : ℕ) : ℝ) * sp W.L W.k 0 := by
  rw [ellT_eq_N (N := SequenceAverages.N0 W) W.Lpos (SequenceAverages.N0_eq W)]
  simp [sp]

lemma sp0_pos : 0 < sp W.L W.k 0 := Lattices.sp_pos W.Lpos 0

/-- **The centre of a cube of `π` containing a point.** -/
def parC (m n : ℕ) (z : Tor (ellT W.L W.mT)) : Tor (ellT W.L W.mT) :=
  Classical.choose (cells_cover (piSide_pos (S := W) m n) z)

lemma parC_lat (m n : ℕ) (z : Tor (ellT W.L W.mT)) :
    parC W m n z ∈ Lat (ellT W.L W.mT) (piSide (S := W) m n) :=
  (Classical.choose_spec (cells_cover (piSide_pos (S := W) m n) z)).1

lemma parC_mem (m n : ℕ) (z : Tor (ellT W.L W.mT)) : z ∈ cell (piSide (S := W) m n) (parC W m n z) :=
  (Classical.choose_spec (cells_cover (piSide_pos (S := W) m n) z)).2

variable {W}

/-- **The centre of the cube of a lattice point of `π` is the point.** -/
lemma parC_self {m n : ℕ} (hmn : m + n ≤ W.mT + W.k) {c : Tor (ellT W.L W.mT)}
    (hc : c ∈ Lat (ellT W.L W.mT) (piSide (S := W) m n)) : parC W m n c = c := by
  obtain ⟨x, hx⟩ := exists_ef_of_lat W (lat_piSide_sub W m n hc)
  have h1 : W.ef x ∈ cell (piSide (S := W) m n) c := by
    rw [hx, mem_cell, sub_self, norm_zero]; have := piSide_pos (S := W) m n; positivity
  have h2 : W.ef x ∈ cell (piSide (S := W) m n) (parC W m n c) := by rw [hx]; exact parC_mem W m n c
  exact (cell_unique (S := W) hmn hc (parC_lat W m n c) h1 h2).symm

/-- **Two sites which differ by `δ ⩽ s/2` in one coordinate lie in equal cubes of `π` or in two which share a
wall** (see the module documentation). -/
theorem parC_step {m n : ℕ} (hmn : m + n ≤ W.mT + W.k) {x x' : Site (SequenceAverages.N0 W)} {μ : Fin 4} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδs : 2 * δ ≤ piSide (S := W) m n)
    (h : W.ef x' = W.ef x + Pi.single μ ((δ : ℝ) : AddCircle (ellT W.L W.mT))) :
    parC W m n (W.ef x) = parC W m n (W.ef x') ∨
      parC W m n (W.ef x') = parC W m n (W.ef x) +
        Pi.single μ ((piSide (S := W) m n : ℝ) : AddCircle (ellT W.L W.mT)) ∨
      parC W m n (W.ef x) = parC W m n (W.ef x') +
        Pi.single μ ((piSide (S := W) m n : ℝ) : AddCircle (ellT W.L W.mT)) := by
  set s := piSide (S := W) m n with hsdef
  set c := parC W m n (W.ef x)
  set c' := parC W m n (W.ef x')
  have hs : 0 < s := piSide_pos m n
  have hc : c ∈ Lat (ellT W.L W.mT) s := parC_lat W m n _
  have hc' : c' ∈ Lat (ellT W.L W.mT) s := parC_lat W m n _
  have hxc : ‖W.ef x - c‖ ≤ s / 2 := mem_cell.1 (parC_mem W m n _)
  have hxc' : ‖W.ef x' - c'‖ ≤ s / 2 := mem_cell.1 (parC_mem W m n _)
  have hco : ∀ ν, ν ≠ μ → W.ef x' ν = W.ef x ν := fun ν hν => by
    rw [h, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]
  -- the cube of the second site agrees with that of the first off the coordinate `μ`
  set c'' := Function.update c μ (c' μ)
  have hc'' : c'' ∈ Lat (ellT W.L W.mT) s := fun ν => by
    rcases eq_or_ne ν μ with rfl | hν
    · simp only [c'', Function.update_self]; exact hc' ν
    · simp only [c'', Function.update_of_ne hν]; exact hc ν
  have hx'c'' : W.ef x' ∈ cell s c'' := by
    rw [mem_cell]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => ?_
    rcases eq_or_ne ν μ with rfl | hν
    · simp only [c'', Pi.sub_apply, Function.update_self]
      exact (norm_le_pi_norm (W.ef x' - c') ν).trans hxc'
    · simp only [c'', Pi.sub_apply, Function.update_of_ne hν]
      rw [hco ν hν]
      exact (norm_le_pi_norm (W.ef x - c) ν).trans hxc
  have he : c'' = c' := cell_unique (S := W) hmn hc'' hc' hx'c'' (parC_mem W m n _)
  have hoff : ∀ ν, ν ≠ μ → c' ν = c ν := fun ν hν => by
    rw [← he]; simp only [c'', Function.update_of_ne hν]
  -- the coordinate `μ`
  have hdiff : ‖c' μ - c μ‖ ≤ ((2 * 1 + 1 : ℕ) : ℝ) * s / 2 := by
    have h1 : ‖W.ef x' μ - c' μ‖ ≤ s / 2 := (norm_le_pi_norm (W.ef x' - c') μ).trans hxc'
    have h2 : ‖W.ef x μ - c μ‖ ≤ s / 2 := (norm_le_pi_norm (W.ef x - c) μ).trans hxc
    have h3 : W.ef x' μ - W.ef x μ = ((δ : ℝ) : AddCircle (ellT W.L W.mT)) := by
      rw [h, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    have h4 : ‖((δ : ℝ) : AddCircle (ellT W.L W.mT))‖ ≤ δ := (norm_coe_le δ).trans (abs_of_nonneg hδ).le
    have e : c' μ - c μ = (-(W.ef x' μ - c' μ) + (W.ef x' μ - W.ef x μ)) + (W.ef x μ - c μ) := by abel
    have h5 : ‖-(W.ef x' μ - c' μ) + (W.ef x' μ - W.ef x μ)‖ ≤ ‖W.ef x' μ - c' μ‖ + δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, h3]
      exact add_le_add le_rfl h4
    rw [e]
    refine (norm_add_le _ _).trans ?_
    push_cast
    linarith only [h1, h2, h5, hδs]
  have hp : ellT W.L W.mT = ((2 * W.L ^ (W.mT + W.k - (m + n)) : ℕ) : ℝ) * s := by
    rw [hsdef, ← GridMaps.gridSide_eq_piSide (S := W)]
    exact RetainedSmallField.ellT_eq_gridSide W hmn
  have hM : 0 < 2 * W.L ^ (W.mT + W.k - (m + n)) := by have := W.Lpos; positivity
  obtain ⟨j, hj, hjeq⟩ := (latC_small_iff hs hM hp 1).1 ⟨latC_sub (hc' μ) (hc μ), hdiff⟩
  have hj' : -1 ≤ j ∧ j ≤ 1 := abs_le.1 (by exact_mod_cast hj)
  have hcases : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right; right
    funext ν
    rcases eq_or_ne ν μ with rfl | hν
    · rw [Pi.add_apply, Pi.single_eq_same]
      have : c' ν = c ν + ((((-1 : ℤ) : ℝ) * s : ℝ) : AddCircle (ellT W.L W.mT)) := by rw [← hjeq]; abel
      rw [this, add_assoc, ← AddCircle.coe_add, show (((-1 : ℤ) : ℝ) * s + s) = 0 by push_cast; ring,
        AddCircle.coe_zero, add_zero]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, hoff ν hν]
  · left
    funext ν
    rcases eq_or_ne ν μ with rfl | hν
    · have : c' ν - c ν = 0 := by rw [hjeq]; simp
      exact (sub_eq_zero.1 this).symm
    · exact (hoff ν hν).symm
  · right; left
    funext ν
    rcases eq_or_ne ν μ with rfl | hν
    · rw [Pi.add_apply, Pi.single_eq_same]
      have : c' ν = c ν + ((((1 : ℤ) : ℝ) * s : ℝ) : AddCircle (ellT W.L W.mT)) := by rw [← hjeq]; abel
      rw [this]
      push_cast
      rw [one_mul]
    · rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, hoff ν hν]

/-- **The steps of a set of sites go to equal cubes of `π` or to steps of `π`.** -/
theorem parC_stepIn {m n : ℕ} (hmn : m + n ≤ W.mT + W.k) {D : Set (Tor (ellT W.L W.mT))}
    (hD : ∀ d ∈ D, ∃ x : Site (SequenceAverages.N0 W), W.ef x = d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδs : 2 * δ ≤ piSide (S := W) m n) (u v : Tor (ellT W.L W.mT)) (huv : StepIn (ellT W.L W.mT) δ D u v) :
    parC W m n u = parC W m n v ∨
      StepIn (ellT W.L W.mT) (piSide (S := W) m n) (parC W m n '' D) (parC W m n u) (parC W m n v) := by
  obtain ⟨hu, hv, μ, h⟩ := huv
  obtain ⟨x, rfl⟩ := hD u hu
  obtain ⟨x', rfl⟩ := hD v hv
  have hmem : parC W m n (W.ef x) ∈ parC W m n '' D ∧ parC W m n (W.ef x') ∈ parC W m n '' D :=
    ⟨⟨_, hu, rfl⟩, ⟨_, hv, rfl⟩⟩
  rcases h with h | h
  · rcases parC_step hmn hδ hδs h with e | e | e
    · exact Or.inl e
    · exact Or.inr ⟨hmem.1, hmem.2, μ, Or.inl e⟩
    · exact Or.inr ⟨hmem.1, hmem.2, μ, Or.inr e⟩
  · rcases parC_step hmn hδ hδs h with e | e | e
    · exact Or.inl e.symm
    · exact Or.inr ⟨hmem.1, hmem.2, μ, Or.inr e⟩
    · exact Or.inr ⟨hmem.1, hmem.2, μ, Or.inl e⟩

end WalkFamilies

namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies

section Inst

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`X̂` is the set of the cubes of `π_n` of the points of `D`**, for a set `D` of sites of `Xs` such that every site
of `Xs` lies in the cube of `π_n` of a point of `D`. -/
theorem hatCells_eq_image (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Xs D : Set (Tor (ellT (TT).L (TT).mT)))
    (hDs : ∀ d ∈ D, ∃ x : Site (SequenceAverages.N0 (TT)), (TT).ef x = d ∧ d ∈ Xs)
    (hcov : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ Xs →
      ∃ d ∈ D, (TT).ef x ∈ cell (piSide (S := TT) S.mM n) (parC (TT) S.mM n d)) :
    ((hatCells S n mw hmw' hC hmn Xs : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) = parC (TT) S.mM n '' D := by
  ext c
  constructor
  · intro hc
    obtain ⟨hcL, x, hxX, hxc⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hc)
    obtain ⟨d, hd, hxd⟩ := hcov x hxX
    exact ⟨d, hd, cell_unique (S := TT) hmn (parC_lat (TT) S.mM n d)
      ((lat_piSide_finite (S := TT) hmn).mem_toFinset.1 hcL) hxd hxc⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨x, rfl, hxX⟩ := hDs d hd
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(lat_piSide_finite (S := TT) hmn).mem_toFinset.2
      (parC_lat (TT) S.mM n _), x, hxX, parC_mem (TT) S.mM n _⟩)

/-- **`X̂` is wall-connected** when the points `D` of the preceding lemma are joined by steps which go to equal or
wall-sharing cubes of `π_n`. -/
theorem hatCells_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (Xs D : Set (Tor (ellT (TT).L (TT).mT))) {δ : ℝ}
    (hDs : ∀ d ∈ D, ∃ x : Site (SequenceAverages.N0 (TT)), (TT).ef x = d ∧ d ∈ Xs)
    (hcov : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ Xs →
      ∃ d ∈ D, (TT).ef x ∈ cell (piSide (S := TT) S.mM n) (parC (TT) S.mM n d))
    (hstep : ∀ u v, StepIn (ellT (TT).L (TT).mT) δ D u v → parC (TT) S.mM n u = parC (TT) S.mM n v ∨
      StepIn (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) (parC (TT) S.mM n '' D) (parC (TT) S.mM n u)
        (parC (TT) S.mM n v))
    (hD : WConn δ D) :
    WConn (piSide (S := TT) S.mM n) ((hatCells S n mw hmw' hC hmn Xs : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
  rw [hatCells_eq_image S n mw hmw' hC hmn Xs D hDs hcov]
  exact hD.image _ hstep

/-- **The cubes of `π_n` of the sites in a closed ball are wall-connected.** -/
theorem hatCells_ball_wconn (hmn : S.mM + n ≤ (TT).mT + (TT).k) (h2 : 2 * sp (TT).L (TT).k 0 ≤ piSide (S := TT) S.mM n)
    (Xs : Set (Tor (ellT (TT).L (TT).mT))) (yt : Fin 4 → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hXs : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ Xs ↔
      dist ((TT).ef x) (projT (ellT (TT).L (TT).mT) yt) ≤ R) :
    WConn (piSide (S := TT) S.mM n) ((hatCells S n mw hmw' hC hmn Xs : Finset _) : Set (Tor (ellT (TT).L (TT).mT))) := by
  set D : Set (Tor (ellT (TT).L (TT).mT)) :=
    {c | c ∈ Lat (ellT (TT).L (TT).mT) (sp (TT).L (TT).k 0) ∧ dist c (projT (ellT (TT).L (TT).mT) yt) ≤ R}
  have hsite : ∀ d ∈ D, ∃ x : Site (SequenceAverages.N0 (TT)), (TT).ef x = d := fun d hd =>
    exists_ef_of_lat (TT) hd.1
  refine hatCells_wconn S n mw hmw' hC hmn Xs D (δ := sp (TT).L (TT).k 0) (fun d hd => ?_) (fun x hx => ?_)
    (parC_stepIn hmn hsite (sp0_pos (TT)).le h2)
    (lat_ball_wconn (sp0_pos (TT)) (ellT_eq_sp0 (TT)) yt hR)
  · obtain ⟨x, rfl⟩ := hsite d hd
    exact ⟨x, rfl, (hXs x).2 hd.2⟩
  · exact ⟨(TT).ef x, ⟨ef_lat (TT) x, (hXs x).1 hx⟩, parC_mem (TT) S.mM n _⟩

end Inst

end RetainedUnit
end CoreLean
