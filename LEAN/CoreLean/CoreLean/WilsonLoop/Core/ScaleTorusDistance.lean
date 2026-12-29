module

public import CoreLean.SFBox
public import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The spacings as exponentials, and the fine sites on the torus

Lemmas on the scales of the lattice (`Scales`) for the estimates in the weighted distance (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:lattices`, `lem:collar-geometry`).

## Main statements

* `CoreLean.WilsonLoop.Scales.spacing_eq_exp`: `a_j = e^{(j - k) log L}`.
* `CoreLean.WilsonLoop.Scales.dist1_emb`: `|x a₀ - y a₀|₁ = |x - y|₁ a₀` on the torus; the
  `ℓ^∞`-distance is `Scales.dist_emb`.
* `CoreLean.WilsonLoop.Scales.emb_castS`: the site under a point `k` of `ℤ⁴` is at the point `k a₀`.

## References

* Core, `def:lattices`, `lem:collar-geometry`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace Scales

open Blocks SFBox

/-- `a_j = e^{(j - k) log L}`. -/
theorem spacing_eq_exp (S : Scales) (j : ℕ) :
    S.spacing j = Real.exp (Real.log S.L * ((j : ℝ) - S.k)) := by
  rw [← Real.rpow_def_of_pos (by exact_mod_cast S.L_pos), spacing, ← Real.rpow_intCast]
  push_cast
  rfl

/-- **`|x a₀ - y a₀|₁ = |x - y|₁ a₀`**: the `ℓ¹`-distance of the torus at the fine sites. -/
theorem dist1_emb {S : Scales} (x y : Site S.size) :
    dist1 (S.emb x) (S.emb y) = d1 x y * S.spacing 0 := by
  rw [← S.eta_eq_spacing_zero, d1, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ ↦ Lattices.norm_emb_coord S.L_pos rfl (x ν) (y ν)

/-- The point of `T^{(0)}` of the site under a point `k` of `ℤ⁴` is `k a₀`. -/
theorem emb_castS {S : Scales} (k : Fin 4 → ℤ) :
    S.emb (castS k) = projT (Lattices.ellT S.L S.mT) fun ν ↦ k ν * S.spacing 0 := by
  funext ν
  have hη : 0 < Lattices.eta S.L S.k := Lattices.eta_pos S.L_pos
  rw [← S.eta_eq_spacing_zero]
  simp only [emb, Lattices.emb, projT]
  rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul]
  have e : (((castS (n := S.size) k ν).val : ℝ) - k ν) =
      (((castS (n := S.size) k ν).val - k ν : ℤ) : ℝ) := by push_cast; ring
  rw [e, Lattices.coe_mul_eq_zero_iff hη (Lattices.ellT_eq_N S.L_pos rfl),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast]
  exact sub_eq_zero.2 (ZMod.natCast_zmod_val _)

end Scales

end WilsonLoop

end CoreLean
