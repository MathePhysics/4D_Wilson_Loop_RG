module

public import CoreLean.RetainedUnitLatticeInverse
public import CoreLean.WilsonLoop.Core.BlockAverageLocality
public import CoreLean.WilsonLoop.Core.LayerCubes
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.VariationalCovariance

@[expose] public section

/-!
# The distances of the centres of the cells, and of the blocks of a coarse bond

The lattice `T^{(j)}` of the scales is the lattice of the centres of the cells of the order `j`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`): the centre of the cell of a
point `a` of `T^{(j)}` is the fine site `L^j a`, at the point `L^j a a₀ = a a_j` of the torus.
This file computes the distances of the centres of the cubes of a grid, and bounds the distance
from the first end `c_-` of a bond `c` of `T^{(n+1)}` to the points of `T^{(n)}` in the two blocks
`B¹(c) = B(c_-) ∪ B(c_+)` of `c` (Core, `def:average`, `def:block-paths`).  The proof of
`lem:pair-terms`(i) places the points of `Δ'_c ⊃ B¹(c)` within `(3/2) L a_n` of `c_-`; for the two
blocks the bound is `(3 ⌊L/2⌋ + 1) a_n = ((3L - 1)/2) a_n ≤ (3/2) L a_n` (`L` odd), which places
their blocks of order `n` in the cube `□̃⁹` of the walks.

## Main statements

* `CoreLean.WilsonLoop.cd_blockCtr`, `CoreLean.WilsonLoop.dinf_blockCtr`: the inclusion
  `u ↦ s u` of `ℤ / m` in `ℤ / s m` (`blockCtr`) multiplies the distances by `s`;
  `CoreLean.WilsonLoop.dinf_scaleSite`, `CoreLean.WilsonLoop.CubeGrid.dinf_centre_centre`: the
  same for the inclusion `x ↦ r x` of the lattices and for the centres of the cubes of a grid.
* `CoreLean.WilsonLoop.Scales.dist_emb`, `CoreLean.WilsonLoop.Scales.spacing_eq_pow_mul`,
  `CoreLean.WilsonLoop.Scales.pow_mul_spacing_zero`: the distance of two fine sites is
  `|x - y|_∞ a₀`, `a_j = L^j a₀` and `L^n a₀ = a_{n+1} / L`.
* `CoreLean.WilsonLoop.Scales.dinf_centre_cells`,
  `CoreLean.WilsonLoop.Scales.dist_emb_centre_cells`: the centres of the cells of two points
  `a`, `b` of `T^{(j)}` are at the `ℓ^∞`-distance `L^j |a - b|_∞` on the fine lattice, and at
  the distance `|a - b|_∞ a_j` on the torus (upstream's `RetainedUnit.dist_levelPoint`).
* `CoreLean.WilsonLoop.dinf_scaleSite_le_of_blockPair`: a point of the two blocks of a coarse
  bond from `y` lies within the `ℓ^∞`-distance `3 ⌊L/2⌋ + 1` of `L y`.
* `CoreLean.WilsonLoop.Scales.dist_emb_centre_le_of_blockPair`: the centre of the cell of a point
  of `T^{(n)}` in the two blocks of a bond `c` of `T^{(n+1)}` lies within the distance
  `(3 ⌊L/2⌋ + 1) a_n` of the centre of the cell of `c_-`.

## References

* Core, `def:lattices`, `def:grids`, `def:average`, `def:block-paths`, the proof of
  `lem:pair-terms`(i).
-/

namespace CoreLean

namespace WilsonLoop

open Blocks Lattices

/-! ### The inclusion `u ↦ s u` multiplies the distances by `s` -/

section BlockCtr

variable {m n s : ℕ} [NeZero m] [NeZero n]

/-- **The inclusion `u ↦ s u` of `ℤ / m` in `ℤ / n`, `n = s m`, multiplies the circle distance by
`s`.** -/
theorem cd_blockCtr (h : s * m = n) (u : ZMod m) : cd (blockCtr s u : ZMod n) = s * cd u := by
  have hI := ZMod.valMinAbs_mem_Ioc u
  rw [Set.mem_Ioc] at hI
  have hm : (n : ℤ) = s * m := by exact_mod_cast h.symm
  have hs : (0 : ℤ) < s := by
    exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by rw [← h, h0, zero_mul])
  have h1 := mul_lt_mul_of_pos_left hI.1 hs
  have h2 := mul_le_mul_of_nonneg_left hI.2 hs.le
  rw [blockCtr_eq_intCast h (ZMod.coe_valMinAbs u), cd,
    valMinAbs_intCast (by rw [hm]; linarith) (by rw [hm]; linarith), Int.natAbs_mul,
    Int.natAbs_natCast, cd]

/-- **The inclusion `x ↦ s x` of `(ℤ / m)⁴` in `(ℤ / n)⁴`, `n = s m`, multiplies the
`ℓ^∞`-distance by `s`.** -/
theorem dinf_blockCtr (h : s * m = n) (x y : Pt m) :
    dinf (N := n) (fun μ ↦ blockCtr s (x μ)) (fun μ ↦ blockCtr s (y μ)) = s * dinf x y := by
  have hc : ∀ μ, cd ((blockCtr s (x μ) : ZMod n) - blockCtr s (y μ)) = s * cd (x μ - y μ) :=
    fun μ ↦ by rw [← blockCtr_sub h, cd_blockCtr h]
  refine le_antisymm (dinf_le_iff.2 fun μ ↦ ?_) ?_
  · exact (hc μ).trans_le (Nat.mul_le_mul_left s (cd_le_dinf x y μ))
  · obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun μ ↦ cd (x μ - y μ)
    rw [dinf, hμ, ← hc]
    exact cd_le_dinf (N := n) (fun μ ↦ blockCtr s (x μ)) (fun μ ↦ blockCtr s (y μ)) μ

end BlockCtr

/-- **The inclusion `x ↦ r x` of the lattice with `n` sites per side in the lattice with `r n`
sites per side multiplies the `ℓ^∞`-distance by `r`.** -/
theorem dinf_scaleSite {n : ℕ} [NeZero n] (r : ℕ) [NeZero r] (x y : Site n) :
    dinf (scaleSite r x) (scaleSite r y) = r * dinf x y :=
  dinf_blockCtr (m := n) (n := r * n) rfl x y

/-- **The centres of the cubes of indices `a`, `b` of a grid are at the `ℓ^∞`-distance
`side · |a - b|_∞`** (Core, `def:grids`). -/
theorem CubeGrid.dinf_centre_centre {n : ℕ} [NeZero n] (g : CubeGrid n) (a b : g.Idx) :
    dinf (g.centre a) (g.centre b) = g.side * dinf a b :=
  dinf_blockCtr g.side_mul_num a b

/-! ### The centres of the cells of `T^{(j)}` -/

namespace Scales

variable {S : Scales} {j : ℕ}

/-- **The centres of the cells of two points `a`, `b` of `T^{(j)}` are at the `ℓ^∞`-distance
`L^j |a - b|_∞`** on the fine lattice (Core, `def:lattices`). -/
theorem dinf_centre_cells (hj : j ≤ S.k) (a b : Site (S.cellNum j)) :
    dinf ((S.cells j hj).centre a) ((S.cells j hj).centre b) = S.L ^ j * dinf a b :=
  (S.cells j hj).dinf_centre_centre a b

/-- **The centres of the cells of two points `a`, `b` of `T^{(j)}` are at the distance
`|a - b|_∞ a_j`** on the torus (Core, `def:lattices`): upstream's `RetainedUnit.dist_levelPoint`,
read on the centres of the cells (`DomainSeq.levelPoint_cast`). -/
theorem dist_emb_centre_cells (hj : j ≤ S.k) (a b : Site (S.cellNum j)) :
    dist (S.emb ((S.cells j hj).centre a)) (S.emb ((S.cells j hj).centre b)) =
      dinf a b * S.spacing j := by
  let D := DomainSeq.torus S 0 (Nat.zero_le _) 1 0 (Nat.zero_le _)
  have h := RetainedUnit.dist_levelPoint D.toSeqDom hj (a.cast (D.cellNum_eq_nn hj))
    (b.cast (D.cellNum_eq_nn hj))
  rw [D.levelPoint_cast hj, D.levelPoint_cast hj, dinf_cast] at h
  exact h.trans (congrArg _ (sp_eq_spacing _ _))

/-- **Two fine sites are at the distance `|x - y|_∞ a₀`** on the torus. -/
theorem dist_emb (x y : Site S.size) : dist (S.emb x) (S.emb y) = dinf x y * S.spacing 0 := by
  rw [dist_eq_norm, norm_emb_sub, eta_eq_spacing_zero]

/-- `a_j = L^j a₀`. -/
theorem spacing_eq_pow_mul (j : ℕ) : S.spacing j = (S.L : ℝ) ^ j * S.spacing 0 := by
  rw [← div_eq_iff (S.spacing_pos 0).ne', spacing_div_spacing, Nat.cast_zero, sub_zero,
    zpow_natCast]

/-- `L^n a₀ = a_{n+1} / L`: a bound in the units of `a_{n+1}` gains a factor `L⁻¹` at the scale
`L^n` in the units `a₀`. -/
theorem pow_mul_spacing_zero (n : ℕ) : (S.L : ℝ) ^ n * S.spacing 0 = S.spacing (n + 1) / S.L := by
  rw [S.spacing_eq_pow_mul (n + 1), pow_succ, mul_right_comm,
    mul_div_assoc, div_self (by exact_mod_cast S.L_pos.ne'), mul_one]

end Scales

/-! ### The two blocks of a bond of the coarse lattice -/

section BlockPair

variable {n : ℕ} {L : ℕ} [NeZero (L * n)]

/-- **A point of the two blocks `B¹(c) = B(c_-) ∪ B(c_+)` of a bond `c` of the coarse lattice from
`y` lies within the `ℓ^∞`-distance `3 ⌊L/2⌋ + 1` of `L y`** (Core, `def:average`,
`def:block-paths`): its offset from `L y` lies in `[-⌊L/2⌋, 3 ⌊L/2⌋ + 1]` in each direction.  For
odd `L`, `3 ⌊L/2⌋ + 1 = (3L - 1)/2`. -/
theorem dinf_scaleSite_le_of_blockPair {μ : Fin 4} {y : Site n} {w : Site (L * n)}
    (hw : blockPair L μ y w) : dinf w (scaleSite L y) ≤ 3 * (L / 2) + 1 := by
  refine dinf_le_iff.2 fun σ ↦ ?_
  rw [← AxialReference.rep_cast (scaleSite L y) (L / 2) w σ]
  refine (cd_intCast_le _).trans ?_
  have hb : -((L / 2 : ℕ) : ℤ) ≤ AxialReference.rep (scaleSite L y) (L / 2) w σ ∧
      AxialReference.rep (scaleSite L y) (L / 2) w σ ≤ 3 * (L / 2 : ℕ) + 1 := by
    rcases hw with hw | hw
    · exact ⟨(hw σ).1, (hw σ).2.trans (by omega)⟩
    · by_cases hσ : σ = μ
      · exact ⟨by have := ((hw σ).2 hσ).1; omega, ((hw σ).2 hσ).2⟩
      · exact ⟨((hw σ).1 hσ).1, ((hw σ).1 hσ).2.trans (by omega)⟩
  omega

end BlockPair

namespace Scales

variable {S : Scales} {n : ℕ}

/-- **The points of the two blocks of a bond `c` of `T^{(n+1)}` lie near `c_-`** (Core, the proof
of `lem:pair-terms`(i): the points of `Δ'_c` lie within `(3/2) L a_n` of `c_-`): the centre of the
cell of a point `w` of `T^{(n)}` in the two blocks `B¹(c) = B(c_-) ∪ B(c_+) ⊂ Δ'_c` of the bond `c`
from `y`, read as the lattice with `L` times as many sites per side as `T^{(n+1)}`, lies within
the distance `(3 ⌊L/2⌋ + 1) a_n` of the centre of the cell of `y`.  For odd `L` the bound is
`((3L - 1)/2) a_n ≤ (3/2) L a_n`: the Core's bound, for the two blocks rather than all of
`Δ'_c`. -/
theorem dist_emb_centre_le_of_blockPair (hn : n + 1 ≤ S.k) {μ : Fin 4}
    {y : Site (S.cellNum (n + 1))} {w : Site (S.L * S.cellNum (n + 1))}
    (hw : blockPair S.L μ y w) :
    dist (S.emb ((S.cells n (by omega)).centre (w.cast (S.L_mul_cellNum_succ (by omega)))))
        (S.emb ((S.cells (n + 1) hn).centre y)) ≤ (3 * (S.L / 2) + 1 : ℕ) * S.spacing n := by
  have hL := S.L_mul_cellNum_succ (j := n) (by omega)
  have h := dist_emb_centre_cells (S := S) (by omega : n ≤ S.k) (w.cast hL)
    ((scaleSite S.L y).cast hL)
  rw [dinf_cast] at h
  rw [← centre_scaleSite n hn y, ← Site.cast_eq_natCast_val hL]
  exact h.trans_le (mul_le_mul_of_nonneg_right
    (by exact_mod_cast dinf_scaleSite_le_of_blockPair hw) (S.spacing_pos n).le)

end Scales

end WilsonLoop

end CoreLean
