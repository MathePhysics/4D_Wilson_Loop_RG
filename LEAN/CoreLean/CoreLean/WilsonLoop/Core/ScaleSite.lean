module

public import CoreLean.LatticePaths
public import CoreLean.WilsonLoop.Sanity.Gauge

/-!
# The inclusion of a lattice in a finer one

The lattice with `n` sites per side is included in the lattice with `r n` sites per side by
multiplying the coordinates by `r` (`CoreLean.WilsonLoop.scaleSite`).  For `r > 0` the inclusion is
injective (`CoreLean.WilsonLoop.scaleSite_injective`): the translations of a coarse lattice act
freely on the bonds of a finer one.  On sites of integer coordinates it is the multiplication of
the coordinates (`CoreLean.WilsonLoop.scaleSite_intCast`), so it multiplies the integer offsets by
`r` (`CoreLean.WilsonLoop.scaleSite_ofs`).

## Main statements

* `CoreLean.WilsonLoop.scaleSite_injective`: the inclusion is injective.
* `CoreLean.WilsonLoop.scaleSite_intCast`: the image of the residue of `z ∈ ℤ⁴` is that of `r z`.
* `CoreLean.WilsonLoop.scaleSite_ofs`: the image of `x + w`, `w ∈ ℤ⁴`, is `r x + r w`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {n : ℕ}

/-- **The inclusion of a lattice in a finer one is injective.** -/
theorem scaleSite_injective [NeZero n] {r : ℕ} (hr : 0 < r) :
    Function.Injective (scaleSite r : Site n → Site (r * n)) := by
  intro x y h
  funext μ
  have h1 := congrFun h μ
  simp only [scaleSite] at h1
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have hx : r * (x μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  have hy : r * (y μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  exact ZMod.val_injective n (Nat.eq_of_mul_eq_mul_left hr h1)

/-- **The image of a site of integer coordinates on the finer lattice**: the residue of `z ∈ ℤ⁴`
modulo `n` goes to that of `r z` modulo `r n`. -/
theorem scaleSite_intCast [NeZero n] (r : ℕ) (z : Fin 4 → ℤ) :
    scaleSite r (fun μ ↦ (z μ : ZMod n)) = fun μ ↦ ((r * z μ : ℤ) : ZMod (r * n)) := by
  funext μ
  rw [scaleSite, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h : (n : ℤ) ∣ z μ - ((z μ : ZMod n).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ h

/-- **The inclusion multiplies the integer offsets by `r`**: `r (x + w) = r x + r w`, `w ∈ ℤ⁴`. -/
theorem scaleSite_ofs [NeZero n] (r : ℕ) (x : Site n) (w : Fin 4 → ℤ) :
    scaleSite r (ofs x w) = ofs (scaleSite r x) fun μ ↦ r * w μ := by
  rw [ofs, scaleSite_add, scaleSite_intCast, ofs]

/-- The sites at integer offsets from the image of a displaced site of the coarse lattice are those
from the image of the site itself: `r (x + w) + v = r x + (r w + v)`. -/
theorem ofs_scaleSite_ofs [NeZero n] (r : ℕ) [NeZero (r * n)] (x : Site n) (w v : Fin 4 → ℤ) :
    ofs (scaleSite r (ofs x w)) v = ofs (scaleSite r x) fun μ ↦ r * w μ + v μ := by
  rw [scaleSite_ofs, ofs_ofs]
  rfl

end CoreLean.WilsonLoop
