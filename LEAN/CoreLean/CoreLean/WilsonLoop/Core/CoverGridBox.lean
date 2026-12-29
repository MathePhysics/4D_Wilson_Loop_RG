module

public import CoreLean.RetainedMinimalOrbitStatement
public import CoreLean.WilsonLoop.Core.PairSpace
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Round

/-!
# Boxes of the covering space as upstream's grid boxes

The boxes of the Core's `def:pair-space`(i) have two formalisations.  Ours are boxes of sites of
the covering space `ℤ⁴` (`CoverBox`, `Core/PairSpace.lean`), unions of cubes of side `σ`
(`CoverBox.IsUnionOfCubes`).  Upstream's are the grid boxes `RetainedGauge.CoverGridBox` of cells
of width `w`, with their fine sites `CoverGridBox.fineSites` and their real boxes
`RetainedVariational.minimalOrbitCoverBox`.  This file passes between the two and places the real
box over the cells of its fine sites.

## Main definitions

* `CoreLean.WilsonLoop.CoverBox.toGridBox`: the grid box of the cells of a union of cubes.
* `CoreLean.RetainedGauge.CoverGridBox.toCoverBox`: conversely, the box of the covering space of
  the cells of a grid box.

## Main statements

* `CoreLean.WilsonLoop.CoverBox.fineSites_toGridBox`: the fine sites of the grid box of a union of
  cubes of odd side are the sites of the box.
* `CoreLean.WilsonLoop.CoverBox.side_eq_mul_sup_cells`: the longest side of a union of cubes.
* `CoreLean.RetainedGauge.CoverGridBox.toGridBox_toCoverBox`,
  `CoreLean.WilsonLoop.CoverBox.toCoverBox_toGridBox`: the two passages are inverse;
  `CoreLean.RetainedGauge.CoverGridBox.sites_toCoverBox`: for an odd width the sites of the box
  of the covering space are the fine sites of the grid box.
* `CoreLean.RetainedGauge.CoverGridBox.exists_mem_fineSites_abs_sub_le`: every point of the real box
  is within `a/2` of a fine site of the box in each coordinate, for an odd width.
* `CoreLean.WilsonLoop.Scales.coe_mem_toTorus_of_mem_coverBox`: the real box lies over the closed
  union of the cells of `X` when its fine sites lie over `X`;
  `Scales.coe_mem_toTorus_of_abs_sub_le`, a point within `a₀/2` of a site over `X`.
* `CoreLean.WilsonLoop.reduceCover_eq_cast_ofs`: upstream's reduction of the covering space to a
  lattice is `ofs 0`, transported.

## References

* Core, `def:pair-space`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices LatticePaths RetainedGauge RetainedVariational

variable {n : ℕ}

/-- The reduction of a point of the covering space to a lattice is the transported projection
`ofs 0`. -/
theorem reduceCover_eq_cast_ofs {n' : ℕ} [NeZero n] (h : n = n') (z : Fin 4 → ℤ) :
    reduceCover n' z = (ofs (0 : Site n) z).cast h := by
  subst h
  funext σ
  simp [reduceCover, ofs]

/-- **Every point of the real box of a grid box is within `a/2` of a fine site of the box** in
each coordinate, for an odd cell width `w` and any margin: the real box is the union of the cubes
of side `a` centred at its fine sites. -/
theorem _root_.CoreLean.RetainedGauge.CoverGridBox.exists_mem_fineSites_abs_sub_le {a : ℝ}
    (ha : 0 < a) (B : CoverGridBox) {w margin : ℕ} (hw : Odd w) {z : Fin 4 → ℝ}
    (hz : z ∈ minimalOrbitCoverBox a B w margin) :
    ∃ y ∈ B.fineSites w margin, ∀ i, |z i - a * y i| ≤ a / 2 := by
  have hw2 : (((w : ℤ) / 2 : ℤ) : ℝ) = (w : ℝ) / 2 - 1 / 2 := by
    obtain ⟨m, rfl⟩ := hw
    push_cast
    rw [show (2 * (m : ℤ) + 1) / 2 = m by omega]
    push_cast
    ring
  have key : ∀ i, ∃ y : ℤ, (w : ℤ) * B.firstCell i - (w / 2 : ℕ) - margin ≤ y ∧
      y ≤ (w : ℤ) * (B.firstCell i + B.cells i - 1) + (w / 2 : ℕ) + margin ∧
      |z i / a - y| ≤ 1 / 2 := by
    intro i
    obtain ⟨h₁, h₂⟩ := hz i
    have hc : (1 : ℝ) ≤ B.cells i := by exact_mod_cast B.cells_pos i
    have hw0 : (0 : ℝ) ≤ w := w.cast_nonneg
    refine exists_int_mem_Icc_abs_sub_le_half ?_ ?_ ?_
    · have hc' : (1 : ℤ) ≤ B.cells i := by exact_mod_cast B.cells_pos i
      have : (0 : ℤ) ≤ w * (B.cells i - 1) := mul_nonneg (by positivity) (by omega)
      linarith
    · rw [le_div_iff₀ ha]
      push_cast
      rw [hw2]
      linarith
    · rw [div_le_iff₀ ha]
      push_cast
      rw [hw2]
      linarith
  choose y hy using key
  refine ⟨y, fun i ↦ ⟨(hy i).1, (hy i).2.1⟩, fun i ↦ ?_⟩
  have h := (hy i).2.2
  rw [show z i - a * y i = a * (z i / a - y i) by field_simp, abs_mul, abs_of_pos ha]
  nlinarith

/-- **A point of the covering space within `a₀/2` of a site over `X` in every coordinate lies over
the closed union of the cells of `X`**: the cell `Δ₀` of the site is the closed cube of side `a₀`
centred at it. -/
theorem Scales.coe_mem_toTorus_of_abs_sub_le (S : Scales) {X : Finset (Site S.size)}
    {y : Fin 4 → ℤ} (hy : ofs 0 y ∈ X) {z : Fin 4 → ℝ}
    (hz : ∀ i, |z i - eta S.L S.k * y i| ≤ eta S.L S.k / 2) :
    (fun μ ↦ (z μ : AddCircle (ellT S.L S.mT))) ∈ S.toTorus X := by
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  refine Scales.mem_toTorus.2 ⟨ofs 0 y, hy, ?_⟩
  rw [Δ, cell, Metric.mem_closedBall, sp, pow_zero, one_mul, dist_pi_le_iff (by positivity)]
  intro i
  rw [Scales.emb, Lattices.emb,
    coe_val_mul_eta (N := S.size) (m := S.mT) S.L_pos rfl (t := y i) (by simp [ofs]),
    dist_eq_norm, ← AddCircle.coe_sub]
  calc ‖((z i - y i * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT))‖
      ≤ ‖z i - y i * eta S.L S.k‖ := QuotientAddGroup.norm_mk_le_norm
    _ ≤ eta S.L S.k / 2 := by rw [Real.norm_eq_abs, mul_comm]; exact hz i

/-- **The image of the real box of a grid box lies in the closed union of the cells of `X`**
when the projections `ofs 0` of the fine sites of the box lie in `X`, for an odd cell width: the
condition `PairBox` of upstream's `def:pair-space`(i) on a box of fine sites of `X`. -/
theorem Scales.coe_mem_toTorus_of_mem_coverBox (S : Scales) {B : CoverGridBox} {w : ℕ}
    (hw : Odd w) {X : Finset (Site S.size)} (hX : ∀ y ∈ B.fineSites w 0, ofs 0 y ∈ X)
    {z : Fin 4 → ℝ} (hz : z ∈ minimalOrbitCoverBox (eta S.L S.k) B w 0) :
    (fun μ ↦ (z μ : AddCircle (ellT S.L S.mT))) ∈ S.toTorus X := by
  obtain ⟨y, hy, hzy⟩ := B.exists_mem_fineSites_abs_sub_le (eta_pos S.L_pos) hw hz
  exact S.coe_mem_toTorus_of_abs_sub_le (hX y hy) hzy

namespace CoverBox

/-- **The grid box of a box of the covering space** for the cells of side `σ`: the cells of the
box, when it is a union of them (`IsUnionOfCubes`) with every side positive. -/
def toGridBox (B : CoverBox) (σ : ℕ) (hB : ∀ ν, 0 < B.len ν / σ) : CoverGridBox where
  firstCell ν := (B.corner ν + ((σ : ℤ) - 1) / 2) / σ
  cells ν := B.len ν / σ
  cells_pos := hB

@[simp]
theorem toGridBox_cells (B : CoverBox) (σ : ℕ) (hB : ∀ ν, 0 < B.len ν / σ) (ν : Fin 4) :
    (B.toGridBox σ hB).cells ν = B.len ν / σ :=
  rfl

/-- **The fine sites of the grid box of a union of cubes are the sites of the box**, for an odd
side `σ`. -/
theorem fineSites_toGridBox {B : CoverBox} {σ : ℕ} (hσ : Odd σ) (hB : B.IsUnionOfCubes σ)
    (hpos : ∀ ν, 0 < B.len ν / σ) : (B.toGridBox σ hpos).fineSites σ 0 = B.sites := by
  ext x
  simp only [CoverGridBox.fineSites, mem_sites, toGridBox, Set.mem_ofPred_eq]
  refine forall_congr' fun ν ↦ ?_
  obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := hB ν
  obtain ⟨m, rfl⟩ := hσ
  have h₂ : (2 * m + 1) / 2 = m := by omega
  have h₃ : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = m := by push_cast; omega
  rw [h₃] at hd ⊢
  rw [h₂, hd, Int.mul_ediv_cancel_left _ (by positivity), hc,
    Nat.mul_div_cancel_left _ (by omega)]
  push_cast
  have hcorner : B.corner ν = (2 * m + 1) * d - m := by push_cast at hd; linarith
  rw [hcorner]
  constructor <;> rintro ⟨h₄, h₅⟩ <;> constructor <;> nlinarith

/-- The longest side of a union of cubes of side `σ` is `σ` times its number of cells. -/
theorem side_eq_mul_sup_cells {B : CoverBox} {σ : ℕ} (hB : B.IsUnionOfCubes σ)
    (hpos : ∀ ν, 0 < B.len ν / σ) :
    B.side = σ * Finset.univ.sup (B.toGridBox σ hpos).cells := by
  have hlen (ν : Fin 4) : B.len ν = σ * (B.toGridBox σ hpos).cells ν :=
    (Nat.mul_div_cancel' (hB ν).2).symm
  refine le_antisymm (Finset.sup_le fun ν _ ↦ ?_) ?_
  · rw [hlen]
    exact Nat.mul_le_mul_left _
      (Finset.le_sup (f := (B.toGridBox σ hpos).cells) (Finset.mem_univ ν))
  · obtain ⟨ν, -, hν⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (B.toGridBox σ hpos).cells
    rw [hν, ← hlen]
    exact B.len_le_side ν

end CoverBox

end WilsonLoop

/-! ### The box of the covering space of a grid box -/

namespace RetainedGauge.CoverGridBox

open WilsonLoop

/-- **The box of the covering space of a grid box** with cells of width `σ`: the sites of its
cells, the cell `c` of `π` being the sites within `(σ - 1)/2` of `σ c`.  It is a union of cubes of
side `σ` (`toCoverBox_isUnionOfCubes`); for `σ > 0` it has the same cells
(`toGridBox_toCoverBox`), and for an odd `σ` its sites are the fine sites of the grid box
(`sites_toCoverBox`). -/
def toCoverBox (B : CoverGridBox) (σ : ℕ) : CoverBox where
  corner ν := σ * B.firstCell ν - ((σ : ℤ) - 1) / 2
  len ν := σ * B.cells ν

variable (B : CoverGridBox) {σ : ℕ}

@[simp]
theorem toCoverBox_corner (ν : Fin 4) :
    (B.toCoverBox σ).corner ν = σ * B.firstCell ν - ((σ : ℤ) - 1) / 2 :=
  rfl

@[simp]
theorem toCoverBox_len (ν : Fin 4) : (B.toCoverBox σ).len ν = σ * B.cells ν :=
  rfl

theorem toCoverBox_isUnionOfCubes : (B.toCoverBox σ).IsUnionOfCubes σ :=
  fun ν ↦ ⟨⟨B.firstCell ν, by simp⟩, dvd_mul_right _ _⟩

theorem toCoverBox_len_div_pos (hσ : 0 < σ) (ν : Fin 4) : 0 < (B.toCoverBox σ).len ν / σ := by
  rw [toCoverBox_len, Nat.mul_div_cancel_left _ hσ]
  exact B.cells_pos ν

/-- For `σ > 0`, the grid box of the box of the covering space of a grid box is the grid box. -/
theorem toGridBox_toCoverBox (hσ : 0 < σ) :
    (B.toCoverBox σ).toGridBox σ (B.toCoverBox_len_div_pos hσ) = B := by
  obtain ⟨f, c, hc⟩ := B
  simp only [CoverBox.toGridBox, toCoverBox_corner, toCoverBox_len, CoverGridBox.mk.injEq]
  refine ⟨funext fun ν ↦ ?_, funext fun ν ↦ Nat.mul_div_cancel_left _ hσ⟩
  rw [sub_add_cancel, Int.mul_ediv_cancel_left _ (by exact_mod_cast hσ.ne')]

/-- For an odd `σ`, the fine sites of a grid box are the sites of its box of the covering
space. -/
theorem sites_toCoverBox (hσ : Odd σ) : (B.toCoverBox σ).sites = B.fineSites σ 0 := by
  have h := CoverBox.fineSites_toGridBox hσ B.toCoverBox_isUnionOfCubes
    (B.toCoverBox_len_div_pos hσ.pos)
  rw [B.toGridBox_toCoverBox hσ.pos] at h
  exact h.symm

/-- For `σ > 0`, the longest side of the box of the covering space of a grid box is `σ` times its
largest number of cells. -/
theorem side_toCoverBox (hσ : 0 < σ) :
    (B.toCoverBox σ).side = σ * Finset.univ.sup B.cells := by
  have h := CoverBox.side_eq_mul_sup_cells B.toCoverBox_isUnionOfCubes
    (B.toCoverBox_len_div_pos hσ)
  rwa [B.toGridBox_toCoverBox hσ] at h

/-- The box of the covering space of the grid box of a union of cubes is the union of cubes. -/
theorem _root_.CoreLean.WilsonLoop.CoverBox.toCoverBox_toGridBox {B : CoverBox}
    (hB : B.IsUnionOfCubes σ) (hpos : ∀ ν, 0 < B.len ν / σ) :
    (B.toGridBox σ hpos).toCoverBox σ = B := by
  obtain ⟨corner, len⟩ := B
  simp only [toCoverBox, CoverBox.toGridBox, CoverBox.mk.injEq]
  refine ⟨funext fun ν ↦ ?_, funext fun ν ↦ Nat.mul_div_cancel' (hB ν).2⟩
  rw [Int.mul_ediv_cancel' (hB ν).1, add_sub_cancel_right]

end RetainedGauge.CoverGridBox

end CoreLean
