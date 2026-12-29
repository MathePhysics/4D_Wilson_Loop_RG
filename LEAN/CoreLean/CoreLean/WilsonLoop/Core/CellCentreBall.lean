module

public import CoreLean.BlockLattice
public import CoreLean.WilsonLoop.Core.CellCentreDistance

/-!
# The open balls about a fine site

The unions of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the
proof, "The gauge fixing and the Jacobian") are formed with the open balls of the radius
`M a_n / 2` about the points of the lattices.  On the fine lattice the open ball of the radius
`s a₀ / 2` about a site is the closed `ℓ^∞`-ball of the radius `(s - 1)/2`; at `s = L^j` this is
upstream's half side `h_j = (L^j - 1)/2` of the cells of the order `j` (`CoreLean.Blocks.half`).

## Main statements

* `CoreLean.Blocks.half_mono`: `h_j` is monotone in `j`.
* `CoreLean.WilsonLoop.Scales.dist_emb_lt_iff`: `|x - c|_∞ a₀ < s a₀ / 2` iff
  `|x - c|_∞ ≤ (s - 1)/2`, for `s > 0`.
* `CoreLean.WilsonLoop.Scales.dist_emb_lt_pow_iff`: the case `s = L^j`, with `h_j`.

## References

* Core, `def:lattices`, the proof of `lem:remainder-local`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace Blocks

/-- **The half side `h_j = (L^j - 1)/2` of the cells is monotone in the order `j`.** -/
theorem half_mono (L : ℕ) : Monotone (half L) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · intro i j _
    simp only [half]
    rcases i with _ | _ <;> rcases j with _ | _ <;> simp
  · exact fun _ _ h ↦ Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right hL h) 1)

end Blocks

namespace WilsonLoop

open Blocks

namespace Scales

variable (S : Scales)

/-- **The open ball of the radius `s a₀ / 2` about a site is the closed `ℓ^∞`-ball of the radius
`(s - 1)/2`**: `|x - c|_∞ a₀ < s a₀ / 2` iff `|x - c|_∞ ≤ (s - 1)/2`, for `s > 0`. -/
theorem dist_emb_lt_iff (x c : Site S.size) {s : ℕ} (hs : 0 < s) :
    dist (S.emb x) (S.emb c) < (s : ℝ) * S.spacing 0 / 2 ↔ dinf x c ≤ (s - 1) / 2 := by
  rw [Scales.dist_emb, lt_div_iff₀ two_pos, mul_comm _ (2 : ℝ), ← mul_assoc,
    mul_lt_mul_iff_of_pos_right (S.spacing_pos 0)]
  constructor <;> intro h
  · have : 2 * dinf x c < s := by exact_mod_cast h
    omega
  · exact_mod_cast (show 2 * dinf x c < s by omega)

/-- **The open ball of the radius `L^j a₀ / 2` about a site is the closed `ℓ^∞`-ball of the radius
`h_j = (L^j - 1)/2`** (`dist_emb_lt_iff` at `s = L^j`, upstream's `Blocks.half`). -/
theorem dist_emb_lt_pow_iff (x c : Site S.size) (j : ℕ) :
    dist (S.emb x) (S.emb c) < (S.L : ℝ) ^ j * S.spacing 0 / 2 ↔
      dinf x c ≤ Blocks.half S.L j := by
  rw [← Nat.cast_pow]
  exact S.dist_emb_lt_iff x c (pow_pos S.L_pos j)

end Scales

end WilsonLoop

end CoreLean
