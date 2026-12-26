module

public import CoreLean.WilsonLoop.Core.BlockLineAverage

/-!
# Maps which scale the offsets, on the integer points

A map `ι : (ℤ/m)^4 → (ℤ/n)^4` scales the integer offsets by `k` (`IsScaling k ι`) when
`ι(y + w) = ι(y) + kw` for `w ∈ ℤ⁴`.  If it also fixes the origin, it is determined by its values at
the integer points: `ι(z mod m) = kz mod n` for `z ∈ ℤ⁴`, and conversely
(`IsScaling.and_map_zero_iff`).  The second form is that of the decimations of the symbols of
decimated bond-local maps (`hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main statements

* `IsScaling.apply_intCast`: `ι(z mod m) = kz mod n` when `ι` scales by `k` and fixes `0`.
* `IsScaling.and_map_zero_iff`: the two forms are equivalent.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open LatticePaths

variable {m n : ℕ} {k : ℤ} {ι : Site m → Site n}

/-- **A map which scales the offsets by `k` and fixes the origin, at the integer points**:
`ι(z mod m) = kz mod n` for `z ∈ ℤ⁴`. -/
theorem IsScaling.apply_intCast (h : IsScaling k ι) (h₀ : ι 0 = 0) (z : Fin 4 → ℤ) :
    ι (fun μ ↦ (z μ : ZMod m)) = fun μ ↦ ((k * z μ : ℤ) : ZMod n) := by
  have e := h 0 z
  simp only [ofs, h₀, zero_add] at e
  rw [e]
  funext μ
  simp

/-- **The maps which scale the offsets by `k` and fix the origin** are those with
`ι(z mod m) = kz mod n` for every `z ∈ ℤ⁴`. -/
theorem IsScaling.and_map_zero_iff :
    IsScaling k ι ∧ ι 0 = 0 ↔
      ∀ z : Fin 4 → ℤ, ι (fun μ ↦ (z μ : ZMod m)) = fun μ ↦ ((k * z μ : ℤ) : ZMod n) := by
  refine ⟨fun h ↦ h.1.apply_intCast h.2, fun h ↦ ⟨fun x v ↦ ?_, by simpa [Pi.zero_def] using h 0⟩⟩
  obtain ⟨z, rfl⟩ : ∃ z : Fin 4 → ℤ, (fun μ ↦ (z μ : ZMod m)) = x :=
    ZMod.intCast_surjective.comp_left x
  have e : ofs (fun μ ↦ (z μ : ZMod m)) v = fun μ ↦ ((z μ + v μ : ℤ) : ZMod m) :=
    funext fun μ ↦ by simp [ofs]
  rw [e, h, h, ofs]
  funext μ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

end CoreLean.WilsonLoop
