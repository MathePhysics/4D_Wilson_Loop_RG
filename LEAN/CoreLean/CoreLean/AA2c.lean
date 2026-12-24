module

public import CoreLean.AA2b
public import CoreLean.SA1d

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA2c: the cover box of a cube

For the box `boxOf w lo hi` of the cells of width `w` (odd) which meet `[lo, hi]`:
* `w · cells ≤ hi − lo + 2w` in every direction (`boxOf_cells_mul_le`);
* its fine sites enlarged by `m` lie in `[lo − w − m, hi + w + m]` (`boxOf_fineSites_bounds`);
* for the box of `□̃^{m}`, with `w + m' ≤ L^{m_M + j}`, these lie in the box of `□̃^{m+1}`
  (`boxOf_cube_enlarged`).
* `boxOf_cells_mul_le`, `boxOf_fineSites_bounds`, `boxOf_cube_enlarged`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge WalkLocal WalkBridge PartitionUnity

theorem boxOf_cells_mul_le {w : ℕ} (hw : Odd w) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν) (ν : Fin 4) :
    ((boxOf w hw.pos lo hi hle).cells ν : ℤ) * w ≤ hi ν - lo ν + 2 * w := by
  have hc := boxOf_cells_eq hw hle ν
  have h1 := cellIdx_spec hw (lo ν)
  have h2 := cellIdx_spec hw (hi ν)
  have hw2 : 2 * ((w / 2 : ℕ) : ℤ) ≤ w := by have := Nat.mul_div_le w 2; omega
  rw [hc]
  nlinarith

theorem boxOf_fineSites_bounds {w : ℕ} (hw : Odd w) {lo hi : Fin 4 → ℤ} (hle : ∀ ν, lo ν ≤ hi ν) (m : ℕ)
    {x : CoverSite} (hx : x ∈ (boxOf w hw.pos lo hi hle).fineSites w m) (ν : Fin 4) :
    lo ν - w - m ≤ x ν ∧ x ν ≤ hi ν + w + m := by
  have hc := boxOf_cells_eq hw hle ν
  have h1 := cellIdx_spec hw (lo ν)
  have h2 := cellIdx_spec hw (hi ν)
  have hf : (boxOf w hw.pos lo hi hle).firstCell ν = cellIdx w (lo ν) := rfl
  have hw2 : 2 * ((w / 2 : ℕ) : ℤ) ≤ w := by have := Nat.mul_div_le w 2; omega
  obtain ⟨hx1, hx2⟩ := hx ν
  rw [hf] at hx1 hx2
  rw [hc] at hx2
  have e : (w : ℤ) * (cellIdx w (lo ν) + (cellIdx w (hi ν) - cellIdx w (lo ν) + 1) - 1) = w * cellIdx w (hi ν) := by
    ring
  rw [e] at hx2
  constructor <;> linarith

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : (WalkBridge.toScales S hM hR).Idx}

/-- The fine sites of the box of `□̃^m`, enlarged by `m'`, lie in the box of `□̃^{m+1}` if `w + m' ≤ L^{m_M+j}`. -/
theorem boxOf_cube_enlarged {w : ℕ} (hw : Odd w) (m m' : ℕ)
    (hwm : w + m' ≤ S.L ^ (S.mM + (q.1 : ℕ))) {x : CoverSite}
    (hx : x ∈ (boxOf w hw.pos (cubeLo hM hR q m) (cubeHi hM hR q m) (cubeLo_le_hi hM hR q m)).fineSites w m')
    (ν : Fin 4) : cubeLo hM hR q (m + 1) ν ≤ x ν ∧ x ν ≤ cubeHi hM hR q (m + 1) ν := by
  obtain ⟨h1, h2⟩ := boxOf_fineSites_bounds hw (cubeLo_le_hi hM hR q m) m' hx ν
  have hwm' : ((w : ℕ) : ℤ) + (m' : ℤ) ≤ ((S.L ^ (S.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast hwm
  simp only [cubeLo, cubeHi] at h1 h2 ⊢
  push_cast at h1 h2 hwm' ⊢
  constructor <;> nlinarith

end WalkFamilies
end CoreLean

end
