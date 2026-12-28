module

public import CoreLean.RetainedMinimalOrbitStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:space-admissible`, SA1b: the box of cubes of a grid about a short interval of `ℤ⁴`

For an odd cell width `w` and a box `[lo, hi]` of `ℤ⁴` with sides less than `w`, the cells of the grid of width `w`
(the cell `i` has the sites `wi - h, …, wi + h`, `w = 2h + 1`) which meet `[lo, hi]` form a `CoverGridBox` with at most
two cells in each direction; its fine sites contain `[lo, hi]`, and every real point of its real box lies in a closed
cell which contains a site of `[lo, hi]`.
* `cellIdx`, `cellIdx_spec`, `cellIdx_mono`, `boxOf`, `boxOf_cells_le`, `boxOf_fineSites`, `boxOf_cover`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open RetainedGauge RetainedVariational

/-- The index of the cell of the grid of width `w` which contains `z`. -/
def cellIdx (w : ℕ) (z : ℤ) : ℤ := (z + ((w / 2 : ℕ) : ℤ)) / (w : ℤ)

lemma cellIdx_spec {w : ℕ} (hw : Odd w) (z : ℤ) :
    (w : ℤ) * cellIdx w z - ((w / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (w : ℤ) * cellIdx w z + ((w / 2 : ℕ) : ℤ) := by
  obtain ⟨h, rfl⟩ := hw
  have hw0 : (0 : ℤ) < ((2 * h + 1 : ℕ) : ℤ) := by positivity
  have hh : (((2 * h + 1) / 2 : ℕ) : ℤ) = h := by congr 1; omega
  have e := Int.mul_ediv_add_emod (z + (((2 * h + 1) / 2 : ℕ) : ℤ)) ((2 * h + 1 : ℕ) : ℤ)
  have h1 := Int.emod_nonneg (z + (((2 * h + 1) / 2 : ℕ) : ℤ)) hw0.ne'
  have h2 := Int.emod_lt_of_pos (z + (((2 * h + 1) / 2 : ℕ) : ℤ)) hw0
  simp only [cellIdx]
  rw [hh] at e h1 h2 ⊢
  push_cast at e h1 h2 hw0 ⊢
  constructor <;> linarith

lemma cellIdx_mono {w : ℕ} (hw : 0 < w) {z z' : ℤ} (h : z ≤ z') : cellIdx w z ≤ cellIdx w z' :=
  Int.ediv_le_ediv (by exact_mod_cast hw) (by linarith)

/-- Two sites at a distance less than `w` lie in the same or in adjacent cells. -/
lemma cellIdx_sub_le {w : ℕ} (hw : Odd w) {z z' : ℤ} (h : z' - z < w) : cellIdx w z' ≤ cellIdx w z + 1 := by
  have h1 := cellIdx_spec hw z
  have h2 := cellIdx_spec hw z'
  obtain ⟨k, rfl⟩ := hw
  have hh : (((2 * k + 1) / 2 : ℕ) : ℤ) = k := by congr 1; omega
  rw [hh] at h1 h2
  push_cast at h h1 h2
  by_contra hc
  push_neg at hc
  have : (2 * (k : ℤ) + 1) * (cellIdx (2 * k + 1) z + 2) ≤ (2 * k + 1) * cellIdx (2 * k + 1) z' :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  nlinarith

/-- **The box of the cells which meet `[lo, hi]`.** -/
def boxOf (w : ℕ) (hw0 : 0 < w) (lo hi : Fin 4 → ℤ) (hle : ∀ ν, lo ν ≤ hi ν) : CoverGridBox where
  firstCell := fun ν => cellIdx w (lo ν)
  cells := fun ν => (cellIdx w (hi ν) - cellIdx w (lo ν) + 1).toNat
  cells_pos := fun ν => by
    have := cellIdx_mono hw0 (hle ν)
    omega

lemma boxOf_cells_le {w : ℕ} (hw : Odd w) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν) (hs : ∀ ν, hi ν - lo ν < w)
    (ν : Fin 4) : (boxOf w hw.pos lo hi hle).cells ν ≤ 2 := by
  have := cellIdx_sub_le hw (hs ν)
  have := cellIdx_mono hw.pos (hle ν)
  show (cellIdx w (hi ν) - cellIdx w (lo ν) + 1).toNat ≤ 2
  omega

lemma boxOf_cells_eq {w : ℕ} (hw : Odd w) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν) (ν : Fin 4) :
    ((boxOf w hw.pos lo hi hle).cells ν : ℤ) = cellIdx w (hi ν) - cellIdx w (lo ν) + 1 := by
  have := cellIdx_mono hw.pos (hle ν)
  show (((cellIdx w (hi ν) - cellIdx w (lo ν) + 1).toNat : ℕ) : ℤ) = _
  omega

/-- **The fine sites of the box contain `[lo, hi]`.** -/
lemma boxOf_fineSites {w : ℕ} (hw : Odd w) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν) {z : Fin 4 → ℤ}
    (hz : ∀ ν, lo ν ≤ z ν ∧ z ν ≤ hi ν) : z ∈ (boxOf w hw.pos lo hi hle).fineSites w 0 := by
  intro ν
  have h1 := cellIdx_spec hw (lo ν)
  have h2 := cellIdx_spec hw (hi ν)
  have hc := boxOf_cells_eq hw hle ν
  have hf : (boxOf w hw.pos lo hi hle).firstCell ν = cellIdx w (lo ν) := rfl
  rw [hf, hc]
  simp only [Nat.cast_zero, sub_zero, add_zero]
  constructor
  · linarith [(hz ν).1, h1.1]
  · have : (w : ℤ) * (cellIdx w (lo ν) + (cellIdx w (hi ν) - cellIdx w (lo ν) + 1) - 1) = w * cellIdx w (hi ν) := by
      ring
    linarith [(hz ν).2, h2.2]

/-- **Every real point of the real box lies in a closed cell which contains a site of `[lo, hi]`**: there are a
cell index `i` with `|z_ν - awi_ν| ≤ aw/2` and a site `Y ∈ [lo, hi]` with `|Y_ν - wi_ν| ≤ h`. -/
lemma boxOf_cover {w : ℕ} (hw : Odd w) {a : ℝ} (ha : 0 < a) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν)
    (hs : ∀ ν, hi ν - lo ν < w) {z : Fin 4 → ℝ}
    (hz : z ∈ minimalOrbitCoverBox a (boxOf w hw.pos lo hi hle) w 0) :
    ∃ i Y : Fin 4 → ℤ, (∀ ν, |z ν - a * ((w : ℝ) * i ν)| ≤ a * ((w : ℝ) / 2)) ∧
      (∀ ν, lo ν ≤ Y ν ∧ Y ν ≤ hi ν) ∧ ∀ ν, |Y ν - (w : ℤ) * i ν| ≤ ((w / 2 : ℕ) : ℤ) := by
  have key : ∀ ν, ∃ iν Yν : ℤ, |z ν - a * ((w : ℝ) * iν)| ≤ a * ((w : ℝ) / 2) ∧ lo ν ≤ Yν ∧ Yν ≤ hi ν ∧
      |Yν - (w : ℤ) * iν| ≤ ((w / 2 : ℕ) : ℤ) := by
    intro ν
    have hzν := hz ν
    have hc := boxOf_cells_eq hw hle ν
    have hf : (boxOf w hw.pos lo hi hle).firstCell ν = cellIdx w (lo ν) := rfl
    rw [hf] at hzν
    have hcR : ((boxOf w hw.pos lo hi hle).cells ν : ℝ) = ((cellIdx w (hi ν) - cellIdx w (lo ν) + 1 : ℤ) : ℝ) := by
      exact_mod_cast hc
    rw [hcR] at hzν
    push_cast at hzν
    have hl := cellIdx_spec hw (lo ν)
    have hh := cellIdx_spec hw (hi ν)
    have hsub := cellIdx_sub_le hw (hs ν)
    have hmono := cellIdx_mono hw.pos (hle ν)
    have habs : ∀ {Y i : ℤ}, (w : ℤ) * i - ((w / 2 : ℕ) : ℤ) ≤ Y → Y ≤ (w : ℤ) * i + ((w / 2 : ℕ) : ℤ) →
        |Y - (w : ℤ) * i| ≤ ((w / 2 : ℕ) : ℤ) := fun h1 h2 => abs_le.2 ⟨by linarith, by linarith⟩
    by_cases hz1 : z ν ≤ a * ((w : ℝ) * cellIdx w (lo ν) + (w : ℝ) / 2)
    · refine ⟨cellIdx w (lo ν), lo ν, abs_le.2 ⟨?_, ?_⟩, le_rfl, hle ν, habs hl.1 hl.2⟩
      · nlinarith [hzν.1]
      · linarith
    · -- the second cell, `cellIdx (hi) = cellIdx (lo) + 1`
      have hne : cellIdx w (hi ν) ≠ cellIdx w (lo ν) := by
        intro he
        rw [he] at hzν
        have : z ν ≤ a * ((w : ℝ) * cellIdx w (lo ν) + (w : ℝ) / 2) := by
          have := hzν.2; nlinarith
        exact hz1 this
      have he : cellIdx w (hi ν) = cellIdx w (lo ν) + 1 := by omega
      refine ⟨cellIdx w (hi ν), hi ν, abs_le.2 ⟨?_, ?_⟩, hle ν, le_rfl, habs hh.1 hh.2⟩
      · rw [he]; push_cast; push_neg at hz1; nlinarith
      · rw [he] at hzν ⊢; push_cast at hzν ⊢; nlinarith [hzν.2]
  choose i Y hi hY1 hY2 hY3 using key
  exact ⟨i, Y, hi, fun ν => ⟨hY1 ν, hY2 ν⟩, hY3⟩

end WalkFamilies
end CoreLean

end
