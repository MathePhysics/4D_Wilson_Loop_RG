module

public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance

/-!
# The `ℓ¹`-distance of the discrete torus and the weighted distance

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) measures the lengths of paths of the torus in
the norm `|·|₁` (`def:distance`), and bounds sets by their `ℓ¹`-distance to others
(`lem:deviation-test-action`: `N` lies within `(r_𝖰 + 4) a_n` of `𝒪`).  Upstream's
`CoreLean.Blocks.d1` (`CoreLean/BlockPartition.lean`) is the `ℓ¹`-distance `|x - y|₁` of the
discrete torus.  Its triangle inequality, symmetry and `d1 x x = 0` are upstream's
`CoreLean.Transports.d1_triangle`, `d1_comm`, `d1_self`, which are not repeated here.  This
file adds, in upstream's namespace `CoreLean.Blocks` next to `d1`, the transport along an equality
of sizes and `|x|₁ ≤ 4 |x|_∞` (a copy, see its docstring), and bounds the weighted distance of a
sequence of domains below by the `ℓ¹`-distance.

## Main statements

* `CoreLean.Blocks.d1_cast`: invariance under the transport along an equality of sizes.
* `CoreLean.Blocks.d1_le_four_dinf`: `|x|₁ ≤ 4 |x|_∞` (with upstream's `Blocks.dinf_le_d1`,
  `|x|_∞ ≤ |x|₁`).
* `CoreLean.Lattices.dist1_emb`: `|xa₀ - ya₀|₁ = |x - y|₁ a₀` on the torus.
* `CoreLean.Lattices.SeqDom.d1_div_pow_le_dF`,
  `CoreLean.WilsonLoop.DomainSeq.d1_div_pow_le_siteDist`: for a sequence whose domains above `m`
  are empty, `|x - x'|₁ / L^m ≤ d(x, x')` (Core, `def:distance`: the weights are at least
  `a_m⁻¹`).
* `CoreLean.WilsonLoop.CubeGrid.d1_centre_add_unit_le`,
  `CoreLean.WilsonLoop.CubeGrid.d1_centre_cubeOf_le`: the `ℓ¹`-distances of the centres of
  neighbouring cubes, and of a site to the centre of its cube.

## References

* Core, `def:distance`, `lem:distance`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace Blocks

variable {N : ℕ}

/-- The `ℓ¹`-distance is invariant under the transport of the sites along an equality of sizes. -/
@[simp]
theorem d1_cast {n n' : ℕ} (h : n = n') (x y : Site n) : d1 (x.cast h) (y.cast h) = d1 x y := by
  subst h
  rfl

-- TODO(dedup): one `d1_le_four_dinf` for all tori, next to `Blocks.d1`.
/-- `|x - y|₁ ≤ 4 |x - y|_∞`.  A copy of upstream's `WalkFamilies.d1_le_four_dinf'` (module
`CoreLean.LocalUnitsField`), kept because importing that module would add about 1,640 modules to
the closure of this file; upstream's `SeqDom.d1_le_four_dinf`, which is in the closure, is stated on
the fine lattice of a sequence of domains only. -/
theorem d1_le_four_dinf [NeZero N] (x y : Pt N) : d1 x y ≤ 4 * dinf x y :=
  (Finset.sum_le_sum fun ν _ ↦ cd_le_dinf x y ν).trans (by simp)

end Blocks

namespace Lattices

variable {L k m N : ℕ} [NeZero N]

/-- **`|x a₀ - y a₀|₁ = |x - y|₁ a₀`**: the `ℓ¹`-distance of two fine sites on the torus. -/
theorem dist1_emb (hL : 0 < L) (hN : N = 2 * L ^ (m + k)) (x y : Blocks.Pt N) :
    dist1 (emb L k m x) (emb L k m y) = Blocks.d1 x y * eta L k := by
  rw [dist1, Blocks.d1, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [← Pi.sub_apply, emb_sub_apply, norm_emb_coord hL hN]

namespace SeqDom

/-- **The weighted distance of a sequence with `Ω_{m+1} = ∅`** on the fine lattice:
`|x - x'|₁ / L^m ≤ d(x, x')` (upstream's `dist1_le_mul_wdist`). -/
theorem d1_div_pow_le_dF (S : SeqDom) {m : ℕ} (hm : S.Ω (m + 1) = ∅)
    (x x' : Site (SequenceAverages.N0 S)) :
    (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m ≤ S.dF x x' := by
  have hL : 0 < S.L := S.Lpos
  have he : 0 < eta S.L S.k := eta_pos hL
  have h := dist1_le_mul_wdist (S.toContSeq).D (n := m) (by rw [D_Ω, hm]) (S.ef x) (S.ef x')
  have hne := wdist_ne_top (S.toContSeq).D (S.ef x) (S.ef x')
  have hsp : sp S.L S.k m = (S.L : ℝ) ^ m * eta S.L S.k := rfl
  rw [D_a, ← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (by rw [hsp]; positivity),
    ENNReal.ofReal_le_ofReal_iff (by rw [hsp]; positivity),
    dist1_emb hL (SequenceAverages.N0_eq S), hsp] at h
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ he
  calc (Blocks.d1 x x' : ℝ) * eta S.L S.k ≤ _ := h
    _ = S.dF x x' * (S.L : ℝ) ^ m * eta S.L S.k := by rw [dF]; ring

end SeqDom

end Lattices

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance of a sequence whose domains above `m` are empty** is at least the
`ℓ¹`-distance in the unit `a_m` (Core, `def:distance`: the weights are at least `a_m⁻¹`), in the
units of the fine lattice: `|x - x'|₁ / L^m ≤ d(x, x')`. -/
theorem d1_div_pow_le_siteDist {m : ℕ} (hm : D.Ω (m + 1) = ∅) (x x' : Site S.size) :
    (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m ≤ D.siteDist x x' := by
  have h := D.toSeqDom.d1_div_pow_le_dF (m := m)
    (by rw [toSeqDom_Ω, hm]; exact Scales.toTorus_empty) (x.cast D.size_eq_N0)
    (x'.cast D.size_eq_N0)
  rwa [Blocks.d1_cast] at h

end DomainSeq

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **The ends of a bond of a grid are at the `ℓ¹`-distance at most the side**: the centres of
the cubes `c` and `c + e_μ` differ in the direction `μ` only. -/
theorem d1_centre_add_unit_le (c : g.Idx) (μ : Fin 4) :
    Blocks.d1 (g.centre c) (g.centre (c + unit _ μ)) ≤ g.side := by
  unfold Blocks.d1
  rw [sum_eq_single μ]
  · exact (Blocks.cd_le_dinf _ _ μ).trans (g.dinf_centre_add_unit_le c μ)
  · intro ν _ hν
    rw [g.centre_add, Pi.add_apply, sub_add_cancel_left, Blocks.cd_neg]
    simp [centre, unit, hν, blockCtr_zero, Blocks.cd_zero]
  · simp

/-- **A site is within the `ℓ¹`-distance `4 ⌊side/2⌋` of the centre of its cube.** -/
theorem d1_centre_cubeOf_le (x : Site n) :
    Blocks.d1 x (g.centre (g.cubeOf x)) ≤ 4 * ((g.side - 1) / 2) :=
  (Blocks.d1_le_four_dinf _ _).trans (Nat.mul_le_mul_left _ (g.dinf_centre_cubeOf_le x))

end CubeGrid

end WilsonLoop

end CoreLean
