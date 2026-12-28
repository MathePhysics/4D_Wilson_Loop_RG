module

public import CoreLean.SA1a

@[expose] public section

/-! # `lem:background-admissible`, BGA5: a cover box on a finer grid

A box of the cells of the side `wp` (`w`, `p` odd) is the box of the cells of the side `w` with `p` times as many cells
along each side: with `w = 2b + 1` and `p = 2a + 1`, `(wp)/2 = 2ab + a + b`, so the first cell `f` becomes `pf - a`.
The cubes of the wide class of the walk sequence are boxes of the grid of the side `L^{m_w + j}`; the gauge of
`prop:landau-variants` is on the boxes of the grid of the side `L^{m₁ + j}`, `m₁ ≤ m_w`.
* `CoverGridBox.refine`, `fineSites_refine`, `fineSites_close`. -/

noncomputable section

namespace CoreLean
namespace RetainedGauge

/-- The box `B` on the grid of a side `p` times smaller. -/
def CoverGridBox.refine (B : CoverGridBox) (p : ℕ) (hp : 0 < p) : CoverGridBox where
  firstCell μ := (p : ℤ) * B.firstCell μ - ((p / 2 : ℕ) : ℤ)
  cells μ := B.cells μ * p
  cells_pos μ := Nat.mul_pos (B.cells_pos μ) hp

/-- **The refined box has the same sites.** -/
theorem fineSites_refine (B : CoverGridBox) {w p : ℕ} (hw : Odd w) (hpo : Odd p) (margin : ℕ) :
    (B.refine p hpo.pos).fineSites w margin = B.fineSites (w * p) margin := by
  obtain ⟨b, rfl⟩ := hw
  obtain ⟨a, rfl⟩ := hpo
  have hwp : (2 * b + 1) * (2 * a + 1) / 2 = 2 * a * b + a + b := by
    rw [show (2 * b + 1) * (2 * a + 1) = 2 * (2 * a * b + a + b) + 1 by ring]
    omega
  have hb : (2 * b + 1) / 2 = b := by omega
  have ha : (2 * a + 1) / 2 = a := by omega
  ext x
  simp only [CoverGridBox.fineSites, CoverGridBox.refine, Set.mem_ofPred_eq]
  refine forall_congr' fun μ => ?_
  rw [hwp, hb, ha]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [h1]
    · nlinarith [h2]
  · rintro ⟨h1, h2⟩
    constructor
    · nlinarith [h1]
    · nlinarith [h2]

/-- A site of the box enlarged by the margin `d` lies within `d` of a site of the box. -/
theorem fineSites_close (B : CoverGridBox) {w d : ℕ}
    {x : CoverSite} (hx : x ∈ B.fineSites w d) :
    ∃ y ∈ B.fineSites w 0, Blocks.supZ x y ≤ d := by
  let lo (μ : Fin 4) := (w : ℤ) * B.firstCell μ - (w / 2 : ℕ)
  let hi (μ : Fin 4) := (w : ℤ) * (B.firstCell μ + B.cells μ - 1) + (w / 2 : ℕ)
  have hle (μ) : lo μ ≤ hi μ := by
    have hCells : (1 : ℤ) ≤ (B.cells μ : ℤ) := by exact_mod_cast B.cells_pos μ
    have hp : 0 ≤ (w : ℤ) * ((B.cells μ : ℤ) - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hCells)
    have hHalf : (0 : ℤ) ≤ (w / 2 : ℕ) := Nat.cast_nonneg _
    dsimp only [lo, hi]
    nlinarith only [hp, hHalf]
  let y (μ : Fin 4) := max (lo μ) (min (hi μ) (x μ))
  refine ⟨y, ?_, ?_⟩
  · intro μ
    change lo μ - (0 : ℕ) ≤ y μ ∧ y μ ≤ hi μ + (0 : ℕ)
    simpa only [Nat.cast_zero, sub_zero, add_zero] using
      And.intro (le_max_left (lo μ) (min (hi μ) (x μ)))
        (max_le (hle μ) (min_le_left (hi μ) (x μ)))
  · unfold Blocks.supZ
    refine Finset.sup_le fun μ _ => ?_
    have hClamp (l h z : ℤ) (hlh : l ≤ h) (hl : l - (d : ℤ) ≤ z) (hu : z ≤ h + (d : ℤ)) :
        (z - max l (min h z)).natAbs ≤ d := by
      simp only [max_def, min_def]
      split_ifs <;> omega
    exact hClamp (lo μ) (hi μ) (x μ) (hle μ) (hx μ).1 (hx μ).2

end RetainedGauge
end CoreLean

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal LatticePaths PairConcrete RetainedUnit RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

end WalkFamilies
end CoreLean
