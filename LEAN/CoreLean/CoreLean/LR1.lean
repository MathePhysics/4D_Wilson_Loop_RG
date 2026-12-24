module

public import CoreLean.RetainedPairSpace
public import CoreLean.RestrictionArith
public import CoreLean.RetainedMinimalSequence

@[expose] public section

/-! # `lem:restriction`, LR1: the box of the coarser grid covering a box

Proof of `lem:restriction`: "Let `j' > j`, and let `□'` be the union of the cubes of the preimage of `π_{j'}` whose
interiors meet the interior of `□`. It is a box of `ℝ⁴` which contains `□`. Its image lies in `Y` [...]. Its sides are
at most `s_□ + 2Ma_{j'} ≤ 22Ma_{j'} ≤ 20LMa_{j'}`." In the covering coordinates the cubes of the preimage of `π_j` are
indexed by `c ∈ ℤ⁴`, the cube `c` having the centre `Ma_j c`; with `Λ = L^{j'−j} = 2h + 1` odd, the cube `c` of `π_j`
lies in the cube `⌊(c + h)/Λ⌋` of `π_{j'}` (`parent_spec`: `|c − Λ⌊(c + h)/Λ⌋| ≤ h`). The box `□'` is the box of the
parents of the first and of the last cells of `□` (`parentBox`). It contains `□`, as a set of points and as a set of
fine sites (`parentBox_contains`, `parentBox_fineSites`); `Λ n' ≤ n + 4h` for the numbers of cells (`parentBox_cells`),
whence `s' ≤ s + 2Ma_{j'}` and `n' ≤ 22`. Its image lies in `Y`: a point of `□'` lies in a cube `c'` of `□'`; this
cube contains a cube `c` of `□`, whose centre is a point of `X ⊂ Y` at a distance `≤ hMa_j < Ma_{j'}/2` from the centre
of `c'`; since `Y` is a union of cubes of `π_{j'}` and two cubes of a grid meet only in boundary points
(`cells_inter`), the cube `c'` lies in `Y` (`cell_subset_of_near`).
* `parent_spec`, `parent_mono`, `parentBox`, `parentBox_cells`, `parentBox_contains`, `parentBox_fineSites`,
  `cell_subset_of_near`, `parentBox_image`, `parentBox_pairBox`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedGauge RetainedVariational

/-! ### The parent indices -/

/-- The index of the cube of the coarser grid (`Λ = 2h + 1` cubes of the finer grid per side) containing the cube
`c` of the finer grid. -/
def parentIdx (h : ℕ) (c : ℤ) : ℤ := (c + h) / (2 * h + 1 : ℕ)

theorem parent_spec (h : ℕ) (c : ℤ) :
    -(h : ℤ) ≤ c - (2 * h + 1 : ℕ) * parentIdx h c ∧ c - (2 * h + 1 : ℕ) * parentIdx h c ≤ h := by
  unfold parentIdx
  have hpos : (0 : ℤ) < ((2 * h + 1 : ℕ) : ℤ) := by positivity
  have e := _root_.Int.emod_add_mul_ediv (c + h) ((2 * h + 1 : ℕ) : ℤ)
  have h0 := _root_.Int.emod_nonneg (c + h) hpos.ne'
  have h1 := _root_.Int.emod_lt_of_pos (c + h) hpos
  push_cast at e h0 h1 hpos ⊢
  constructor <;> linarith

theorem parent_mono (h : ℕ) {c c' : ℤ} (hc : c ≤ c') : parentIdx h c ≤ parentIdx h c' :=
  _root_.Int.ediv_le_ediv (by positivity) (by linarith)

/-- **The box of the parents** of the first and of the last cells of a box. -/
def parentBox (h : ℕ) (B : CoverGridBox) : CoverGridBox where
  firstCell μ := parentIdx h (B.firstCell μ)
  cells μ := (parentIdx h (B.firstCell μ + B.cells μ - 1) - parentIdx h (B.firstCell μ) + 1).toNat
  cells_pos μ := by
    have := parent_mono h (show B.firstCell μ ≤ B.firstCell μ + B.cells μ - 1 by have := B.cells_pos μ; omega)
    omega

theorem parentBox_cells_eq (h : ℕ) (B : CoverGridBox) (μ : Fin 4) :
    ((parentBox h B).cells μ : ℤ) =
      parentIdx h (B.firstCell μ + B.cells μ - 1) - parentIdx h (B.firstCell μ) + 1 := by
  have := parent_mono h (show B.firstCell μ ≤ B.firstCell μ + B.cells μ - 1 by have := B.cells_pos μ; omega)
  simp only [parentBox]
  omega

theorem parentBox_last (h : ℕ) (B : CoverGridBox) (μ : Fin 4) :
    (parentBox h B).firstCell μ + (parentBox h B).cells μ - 1 = parentIdx h (B.firstCell μ + B.cells μ - 1) := by
  have := parentBox_cells_eq h B μ
  simp only [parentBox] at this ⊢
  omega

/-- `Λn' ≤ n + 4h`. -/
theorem parentBox_cells (h : ℕ) (B : CoverGridBox) (μ : Fin 4) :
    (2 * h + 1) * (parentBox h B).cells μ ≤ B.cells μ + 4 * h := by
  have e := parentBox_cells_eq h B μ
  have s1 := parent_spec h (B.firstCell μ)
  have s2 := parent_spec h (B.firstCell μ + B.cells μ - 1)
  have hz : ((2 * h + 1 : ℕ) : ℤ) * ((parentBox h B).cells μ : ℤ) ≤ (B.cells μ : ℤ) + 4 * h := by
    rw [e]
    have := B.cells_pos μ
    push_cast at s1 s2 ⊢
    nlinarith
  exact_mod_cast hz

/-- The bounds of the parents as real numbers: `Λf' ≤ f + h` and `l ≤ Λl' + h`. -/
theorem parentBox_real (h : ℕ) (B : CoverGridBox) (μ : Fin 4) :
    (2 * (h : ℝ) + 1) * ((parentBox h B).firstCell μ : ℝ) ≤ (B.firstCell μ : ℝ) + h ∧
      (B.firstCell μ : ℝ) + (B.cells μ : ℝ) - 1 ≤
        (2 * (h : ℝ) + 1) * (((parentBox h B).firstCell μ : ℝ) + ((parentBox h B).cells μ : ℝ) - 1) + h := by
  have s1 := parent_spec h (B.firstCell μ)
  have s2 := parent_spec h (B.firstCell μ + B.cells μ - 1)
  have hl := parentBox_last h B μ
  have hl' : (((parentBox h B).firstCell μ : ℤ) : ℝ) + (((parentBox h B).cells μ : ℕ) : ℝ) - 1 =
      ((parentIdx h (B.firstCell μ + B.cells μ - 1) : ℤ) : ℝ) := by
    rw [← hl]; push_cast; ring
  have e1 : ((parentBox h B).firstCell μ : ℤ) = parentIdx h (B.firstCell μ) := rfl
  constructor
  · have : (((2 * h + 1 : ℕ) : ℤ) : ℝ) * ((parentIdx h (B.firstCell μ) : ℤ) : ℝ) ≤ ((B.firstCell μ : ℤ) : ℝ) + h := by
      have := s1.1
      have h' : ((2 * h + 1 : ℕ) : ℤ) * parentIdx h (B.firstCell μ) ≤ B.firstCell μ + h := by linarith
      exact_mod_cast h'
    rw [e1]; push_cast at this ⊢; linarith
  · rw [hl']
    have h' : B.firstCell μ + (B.cells μ : ℤ) - 1 ≤
        ((2 * h + 1 : ℕ) : ℤ) * parentIdx h (B.firstCell μ + B.cells μ - 1) + h := by linarith [s2.2]
    have := (Int.cast_le (R := ℝ)).2 h'
    push_cast at this ⊢; linarith

/-- **`□ ⊂ □'`.** -/
theorem parentBox_contains (a : ℝ) (ha : 0 < a) (h w : ℕ) (B : CoverGridBox) :
    minimalOrbitCoverBox a B w 0 ⊆ minimalOrbitCoverBox a (parentBox h B) ((2 * h + 1) * w) 0 := by
  intro x hx μ
  obtain ⟨h1, h2⟩ := hx μ
  obtain ⟨r1, r2⟩ := parentBox_real h B μ
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  push_cast at h1 h2 ⊢
  constructor
  · refine le_trans ?_ h1
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith [mul_le_mul_of_nonneg_left r1 hw]
  · refine h2.trans ?_
    apply mul_le_mul_of_nonneg_left _ ha.le
    nlinarith [mul_le_mul_of_nonneg_left r2 hw]

/-- An index of a cube of a row of cubes containing a point of the row. -/
theorem exists_row_index {g t : ℝ} (hg : 0 < g) {f l : ℤ} (hfl : f ≤ l) (h1 : g * ((f : ℝ) - 1 / 2) ≤ t)
    (h2 : t ≤ g * ((l : ℝ) + 1 / 2)) : ∃ c : ℤ, f ≤ c ∧ c ≤ l ∧ |t - g * c| ≤ g / 2 := by
  set r := ⌊t / g + 1 / 2⌋ with hr
  have hr1 : (r : ℝ) ≤ t / g + 1 / 2 := Int.floor_le _
  have hr2 : t / g + 1 / 2 < r + 1 := Int.lt_floor_add_one _
  have ht1 : (f : ℝ) - 1 / 2 ≤ t / g := by rw [le_div_iff₀ hg]; linarith
  have ht2 : t / g ≤ (l : ℝ) + 1 / 2 := by rw [div_le_iff₀ hg]; linarith
  have hfr : f ≤ r := by
    by_contra hc
    have : (r : ℝ) + 1 ≤ f := by exact_mod_cast (show r + 1 ≤ f by omega)
    linarith
  have key : ∀ c : ℤ, |t / g - c| ≤ 1 / 2 → |t - g * c| ≤ g / 2 := by
    intro c hc
    have e : t - g * c = g * (t / g - c) := by field_simp
    rw [e, abs_mul, abs_of_pos hg]
    nlinarith
  by_cases hrl : r ≤ l
  · refine ⟨r, hfr, hrl, key r ?_⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨l, hfl, le_rfl, key l ?_⟩
    have : (l : ℝ) + 1 ≤ r := by exact_mod_cast (show l + 1 ≤ r by omega)
    rw [abs_le]; constructor <;> linarith

/-- A cube of `□'` contains a cube of `□`. -/
theorem exists_child_index (h : ℕ) {f l c' : ℤ} (hfl : f ≤ l) (hf : parentIdx h f ≤ c')
    (hl : c' ≤ parentIdx h l) : ∃ c : ℤ, f ≤ c ∧ c ≤ l ∧ |c - (2 * h + 1 : ℕ) * c'| ≤ h := by
  have s1 := parent_spec h f
  have s2 := parent_spec h l
  have hΛ : (0 : ℤ) ≤ ((2 * h + 1 : ℕ) : ℤ) := by positivity
  have m1 := mul_le_mul_of_nonneg_left hf hΛ
  have m2 := mul_le_mul_of_nonneg_left hl hΛ
  generalize ((2 * h + 1 : ℕ) : ℤ) * c' = P at *
  generalize ((2 * h + 1 : ℕ) : ℤ) * parentIdx h f = Pf at *
  generalize ((2 * h + 1 : ℕ) : ℤ) * parentIdx h l = Pl at *
  by_cases hPf : P < f
  · exact ⟨f, le_rfl, hfl, by rw [abs_le]; constructor <;> omega⟩
  · by_cases hPl : l < P
    · exact ⟨l, hfl, le_rfl, by rw [abs_le]; constructor <;> omega⟩
    · exact ⟨P, by omega, by omega, by rw [abs_le]; constructor <;> omega⟩

/-! ### The boxes on the torus -/

variable (S : SeqDom)

/-- **A cube of a grid one of whose points near its centre lies in a union of cubes of the grid lies in it.** -/
theorem cell_subset_of_near {s : ℝ} (hs : 0 < s) {M : ℕ} (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S s Y) {y z : Tor (ellT S.L S.mT)}
    (hy : y ∈ Lat (ellT S.L S.mT) s) (hz : z ∈ Y) (hzy : ‖z - y‖ < s / 2) : cell s y ⊆ Y := by
  obtain ⟨C, hC, rfl⟩ := hY
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
  by_cases e : c = y
  · subst e
    exact subset_biUnion_of_mem (u := fun c => cell s c) hc
  · exfalso
    have := (cells_inter hs hM hp (hC hc) hy e hzc (mem_cell.2 hzy.le)).2
    linarith

/-- `Ma_j = a₀ · (the cell width in fine units)`. -/
theorem gridSide_eq_boxWidth (j : ℕ) : gridSide S (S.L ^ S.mM) j = a0 S * (boxWidth S j : ℝ) := by
  unfold gridSide boxWidth sp a0
  push_cast
  ring

theorem boxWidth_parent {j j' h : ℕ} (hjj : j ≤ j') (hΛ : S.L ^ (j' - j) = 2 * h + 1) :
    boxWidth S j' = (2 * h + 1) * boxWidth S j := by
  unfold boxWidth
  rw [← hΛ]
  have e : j' = (j' - j) + j := by omega
  conv_lhs => rw [e, pow_add]
  ring

theorem boxWidth_odd (j : ℕ) : Odd (boxWidth S j) := by
  unfold boxWidth
  exact (S.L_odd.pow).mul S.L_odd.pow

/-- **The image of `□'` lies in `Y`** (see the module documentation). -/
theorem parentBox_image {j j' h : ℕ} (hjj : j ≤ j') (hΛ : S.L ^ (j' - j) = 2 * h + 1)
    (hj'k : S.mM + j' ≤ S.mT + S.k) {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y)
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) (B : CoverGridBox)
    (hB : ∀ z ∈ minimalOrbitCoverBox (a0 S) B (boxWidth S j) 0, minimalOrbitCoverProjection S z ∈ X) :
    ∀ z ∈ minimalOrbitCoverBox (a0 S) (parentBox h B) (boxWidth S j') 0, minimalOrbitCoverProjection S z ∈ Y := by
  intro z hz
  have ha := a0_pos S
  have hw : (0 : ℝ) < boxWidth S j := by
    have := (boxWidth_odd S j).pos; exact_mod_cast this
  set g : ℝ := a0 S * (boxWidth S j : ℝ) with hg
  have hg0 : 0 < g := mul_pos ha hw
  have hw' : (boxWidth S j' : ℝ) = (2 * h + 1 : ℝ) * boxWidth S j := by
    rw [boxWidth_parent S hjj hΛ]; push_cast; ring
  set g' : ℝ := a0 S * (boxWidth S j' : ℝ) with hg'
  have hgg : g' = (2 * h + 1 : ℝ) * g := by rw [hg', hw', hg]; ring
  have hg'0 : 0 < g' := by rw [hgg]; positivity
  -- the cube of `□'` containing `z`
  have hrow : ∀ μ, ∃ c' : ℤ, (parentBox h B).firstCell μ ≤ c' ∧
      c' ≤ (parentBox h B).firstCell μ + (parentBox h B).cells μ - 1 ∧ |z μ - g' * c'| ≤ g' / 2 := by
    intro μ
    obtain ⟨h1, h2⟩ := hz μ
    have hpos := (parentBox h B).cells_pos μ
    refine exists_row_index hg'0 (by omega) ?_ ?_
    · rw [hg']; push_cast at h1 ⊢; linarith
    · rw [hg']; push_cast at h2 ⊢; linarith
  choose c' hc'1 hc'2 hc'3 using hrow
  -- a cube of `□` in it
  have hchild : ∀ μ, ∃ c : ℤ, B.firstCell μ ≤ c ∧ c ≤ B.firstCell μ + B.cells μ - 1 ∧
      |c - (2 * h + 1 : ℕ) * c' μ| ≤ h := by
    intro μ
    have hpos := B.cells_pos μ
    refine exists_child_index h (by omega) (hc'1 μ) ?_
    rw [← parentBox_last h B μ]; exact hc'2 μ
  choose c hc1 hc2 hc3 using hchild
  -- its centre lies in `X`
  have hζ : minimalOrbitCoverProjection S (fun μ => g * c μ) ∈ X := by
    refine hB _ fun μ => ?_
    have e1 : ((c μ : ℤ) : ℝ) ≥ (B.firstCell μ : ℝ) := by exact_mod_cast hc1 μ
    have e2 : ((c μ : ℤ) : ℝ) ≤ (B.firstCell μ : ℝ) + (B.cells μ : ℝ) - 1 := by
      have := (Int.cast_le (R := ℝ)).2 (hc2 μ); push_cast at this; linarith
    rw [hg]
    push_cast
    rw [mul_assoc]
    constructor
    · apply mul_le_mul_of_nonneg_left _ ha.le; nlinarith
    · apply mul_le_mul_of_nonneg_left _ ha.le; nlinarith
  -- the centre of the cube of `□'`
  set y' := minimalOrbitCoverProjection S (fun μ => g' * c' μ) with hy'
  have hsj' : gridSide S (S.L ^ S.mM) j' = g' := by rw [gridSide_eq_boxWidth]
  have hyLat : y' ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j') := by
    intro μ
    rw [hsj']
    change (((g' * c' μ : ℝ)) : AddCircle (ellT S.L S.mT)) ∈ _
    rw [mul_comm]
    exact latC_mul g' (c' μ)
  have hnear : ‖minimalOrbitCoverProjection S (fun μ => g * c μ) - y'‖ < gridSide S (S.L ^ S.mM) j' / 2 := by
    rw [← dist_eq_norm, hsj']
    have hle := minimiser_coverProjection_dist_le S (fun μ => g * c μ) (fun μ => g' * c' μ)
      (r := g * h) (by positivity) (fun μ => by
        have e : g * (c μ : ℝ) - g' * (c' μ : ℝ) = g * ((c μ : ℝ) - (2 * h + 1 : ℝ) * c' μ) := by rw [hgg]; ring
        change |g * (c μ : ℝ) - g' * (c' μ : ℝ)| ≤ g * h
        rw [e, abs_mul, abs_of_pos hg0]
        have := hc3 μ
        have h3 : |((c μ - (2 * h + 1 : ℕ) * c' μ : ℤ) : ℝ)| ≤ h := by exact_mod_cast this
        push_cast at h3
        exact mul_le_mul_of_nonneg_left h3 hg0.le)
    refine lt_of_le_of_lt hle ?_
    rw [hgg]; nlinarith
  obtain ⟨M, hp⟩ : ∃ M : ℕ, ellT S.L S.mT = (M : ℝ) * gridSide S (S.L ^ S.mM) j' ∧ 0 < M :=
    ⟨_, ellT_eq_gridSide S hj'k, by have := S.Lpos; positivity⟩
  have hsub := cell_subset_of_near S (by rw [hsj']; exact hg'0) hp.2 hp.1 hY hyLat (hXY hζ) hnear
  refine hsub (mem_cell.2 ?_)
  rw [← dist_eq_norm, hsj']
  exact minimiser_coverProjection_dist_le S z (fun μ => g' * c' μ) (by positivity) hc'3

theorem gridSide_parent {j j' h : ℕ} (hjj : j ≤ j') (hΛ : S.L ^ (j' - j) = 2 * h + 1) :
    gridSide S (S.L ^ S.mM) j' = (2 * h + 1 : ℝ) * gridSide S (S.L ^ S.mM) j := by
  rw [gridSide_eq_boxWidth, gridSide_eq_boxWidth, boxWidth_parent S hjj hΛ]
  push_cast; ring

/-- **`□'` is a box of the condition (i) for `Y` at scale `j'`, with the side `s' ≤ s + 2Ma_{j'}`.** -/
theorem parentBox_pairBox {j j' h : ℕ} (hjj : j < j') (hΛ : S.L ^ (j' - j) = 2 * h + 1)
    (hj'k : S.mM + j' ≤ S.mT + S.k) {X Y : Set (Tor (ellT S.L S.mT))} (hXY : X ⊆ Y)
    (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) j') Y) {B : CoverGridBox} (hB : PairBox S X j B) :
    PairBox S Y j' (parentBox h B) ∧
      boxSide S j' (parentBox h B) ≤ boxSide S j B + 2 * gridSide S (S.L ^ S.mM) j' := by
  have hLΛ : S.L ≤ 2 * h + 1 := by
    rw [← hΛ]; exact Nat.le_self_pow (by omega) _
  have hL3 := S.three_le_L
  refine ⟨⟨fun μ => ?_, parentBox_image S hjj.le hΛ hj'k hXY hY B hB.2⟩, ?_⟩
  · have h1 := parentBox_cells h B μ
    have h2 := hB.1 μ
    have h3 : (2 * h + 1) * (parentBox h B).cells μ ≤ (2 * h + 1) * 22 := by nlinarith
    have h4 : (parentBox h B).cells μ ≤ 22 := Nat.le_of_mul_le_mul_left h3 (by omega)
    omega
  · obtain ⟨μ0, -, hμ0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (parentBox h B).cells
    have h1 := parentBox_cells h B μ0
    have h2 : B.cells μ0 ≤ Finset.univ.sup B.cells := Finset.le_sup (Finset.mem_univ μ0)
    have h3 : (2 * h + 1) * Finset.univ.sup (parentBox h B).cells ≤ Finset.univ.sup B.cells + 2 * (2 * h + 1) := by
      rw [hμ0]; omega
    have h3r : (2 * h + 1 : ℝ) * (Finset.univ.sup (parentBox h B).cells : ℕ) ≤
        (Finset.univ.sup B.cells : ℕ) + 2 * (2 * h + 1) := by exact_mod_cast h3
    unfold boxSide
    rw [gridSide_parent S hjj.le hΛ]
    have hg : 0 ≤ gridSide S (S.L ^ S.mM) j := (gridSide_pos S S.mM j).le
    nlinarith

/-- `Ma_j ≤ s_□ ≤ 20LMa_j` for a box of the condition (i). -/
theorem boxSide_bounds {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {B : CoverGridBox} (hB : PairBox S X j B) :
    gridSide S (S.L ^ S.mM) j ≤ boxSide S j B ∧ boxSide S j B ≤ 20 * S.L * gridSide S (S.L ^ S.mM) j := by
  have hg : 0 ≤ gridSide S (S.L ^ S.mM) j := (gridSide_pos S S.mM j).le
  have h1 : 1 ≤ Finset.univ.sup B.cells :=
    (B.cells_pos 0).trans_le (Finset.le_sup (f := B.cells) (Finset.mem_univ 0))
  have h2 : Finset.univ.sup B.cells ≤ 20 * S.L := Finset.sup_le fun μ _ => hB.1 μ
  have h1r : (1 : ℝ) ≤ (Finset.univ.sup B.cells : ℕ) := by exact_mod_cast h1
  have h2r : ((Finset.univ.sup B.cells : ℕ) : ℝ) ≤ 20 * S.L := by exact_mod_cast h2
  unfold boxSide
  constructor <;> nlinarith

end RetainedSmallField
end CoreLean

end
