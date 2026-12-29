module

public import CoreLean.GridOps
public import CoreLean.HolderNorm
public import CoreLean.WilsonLoop.Core.Locality

/-!
# Displacement along a bond of the torus

## Main statements

* `displacement_ofs` inverts the offset map on vectors shorter than half the period in
  every coordinate.
* `displacement_site_plus` and `d1_site_plus` give the signed unit vector and the distance
  between the ends of a bond when the period exceeds two.

## References

Core `eq:holder` and the nearest-neighbour estimates in `lem:membership-twist`(ii).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {n : ℕ} [NeZero n]

/-- The displacement from `x` to `x + z` is `z`, for a vector `z` shorter than half the period. -/
theorem displacement_ofs (x : Site n) {z : Fin 4 → ℤ} (hz : ∀ κ, 2 * |z κ| < n) :
    displacement x (ofs x z) = z := by
  funext κ
  have h := abs_lt.1 (by simpa [abs_mul] using hz κ : |2 * z κ| < (n : ℤ))
  simp only [displacement, ofs, Pi.add_apply, add_sub_cancel_left]
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> linarith [h.1, h.2]⟩

/-- The displacement along a bond is `e_μ` or `-e_μ`. -/
theorem displacement_site_plus (hn : 2 < n) (b : Bond n) :
    displacement b.site b.plus = Pi.single b.dir (if b.pos then 1 else -1) := by
  obtain ⟨x, μ, s⟩ := b
  have h (c : ℤ) (hc : |c| = 1) (κ : Fin 4) : 2 * |(Pi.single μ c : Fin 4 → ℤ) κ| < n := by
    rcases eq_or_ne κ μ with rfl | hκ
    · rw [Pi.single_eq_same, hc]
      exact_mod_cast hn
    · rw [Pi.single_eq_of_ne hκ]
      simpa using NeZero.pos n
  cases s
  · rw [show Bond.plus ⟨x, μ, false⟩ = x - unit n μ from rfl, GridMaps.sub_unit_eq_ofs]
    exact displacement_ofs x (h _ rfl)
  · rw [show Bond.plus ⟨x, μ, true⟩ = x + unit n μ from rfl, GridMaps.add_unit_eq_ofs]
    exact displacement_ofs x (h _ rfl)

/-- The ends of a bond are at the distance `1`. -/
theorem d1_site_plus (hn : 2 < n) (b : Bond n) : d1 b.site b.plus = 1 := by
  refine le_antisymm (d1_plus b) (Transports.d1_pos fun h ↦ ?_)
  have := congrFun ((displacement_site_plus hn b).symm.trans (by rw [← h, displacement_self])) b.dir
  split_ifs at this <;> simp at this

end CoreLean.WilsonLoop
