module

public import CoreLean.WilsonLoop.ForMathlib.Data.List.Range
public import CoreLean.WilsonLoop.Lattice.BondCast
public import CoreLean.WilsonLoop.Proof.Refine

/-!
# Refining a path twice

A path of the lattice with `n` sites per side read on the lattice `r` times finer
(`CoreLean.WilsonLoop.refinePath`), and then on the lattice `s` times finer than that, is the path
read once on the lattice `s r` times finer ([WL], before `def:loop-ensemble`: the loops of an
ensemble are read on the lattices of all the steps, each a refinement of the previous one).  The
two lattices have `(s r) n` and `s (r n)` sites per side, and the statement transports the
bonds along `Nat.mul_assoc` (`CoreLean.Bond.cast`).

## Main statements

* `CoreLean.WilsonLoop.scaleSite_intCast_add_zsmul_unit`: the sites of a refined bond, as residues
  of integer vectors.
* `CoreLean.WilsonLoop.refinePath_refinePath`: `refinePath s ∘ refinePath r = refinePath (s r)`.
* `CoreLean.WilsonLoop.map_cast_refinePath_refinePath`: the same, for `s r = t`, on a lattice of a
  given size.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-! ### The sites of a refined bond -/

/-- **The sites of a refined bond are residues of integer vectors**: the image `r w` of the residue
of `w ∈ ℤ⁴`, displaced by `t e_μ`, is the residue of `r w + t e_μ` modulo `r n`. -/
theorem scaleSite_intCast_add_zsmul_unit [NeZero n] (r : ℕ) (w : Fin 4 → ℤ) (t : ℤ) (μ : Fin 4) :
    scaleSite r (fun ν ↦ (w ν : ZMod n)) + t • unit (r * n) μ =
      fun ν ↦ ((r * w ν + t * (Pi.single μ 1 : Fin 4 → ℤ) ν : ℤ) : ZMod (r * n)) := by
  rw [scaleSite_intCast]
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp [unit]
  · simp [unit, Pi.single_eq_of_ne hν]

/-- **A bond refined twice is the bond refined once by the product**, transported along
`s r n = s (r n)`. -/
theorem refinePath_refineBond [NeZero n] (s r : ℕ) (b : Bond n) :
    refinePath s (refineBond r b) =
      (refineBond (s * r) b).map (Bond.cast (Nat.mul_assoc s r n)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [refineBond, refinePath]
  have : NeZero (r * n) := ⟨(Nat.mul_pos hr (NeZero.pos n)).ne'⟩
  set w : Fin 4 → ℤ := fun ν ↦ ((b.site ν).val : ℤ)
  have hw : b.site = fun ν ↦ (w ν : ZMod n) := funext fun ν ↦ by simp [w]
  rw [refineBond, refineBond,
    show List.range (s * r) = _ from Nat.mul_comm s r ▸ List.range_mul r s, refinePath,
    List.flatMap_map, List.map_map, List.map_flatMap]
  refine congrArg (List.flatMap · (List.range r)) (funext fun j ↦ ?_)
  rw [refineBond, List.map_map]
  refine List.map_congr_left fun j' _ ↦ ?_
  simp only [Function.comp_apply, Bond.cast_mk, Bond.mk.injEq, and_true]
  rw [hw, scaleSite_intCast_add_zsmul_unit, scaleSite_intCast_add_zsmul_unit,
    scaleSite_intCast_add_zsmul_unit, Site.cast_intCast]
  funext ν
  congr 1
  split_ifs <;> push_cast <;> ring

/-- **A path refined twice is the path refined once by the product**: reading a path of the lattice
with `n` sites per side on the lattice `r` times finer, and then on the lattice `s` times finer
than that, is reading it on the lattice `s r` times finer, transported along `s r n = s (r n)`. -/
theorem refinePath_refinePath [NeZero n] (s r : ℕ) (l : List (Bond n)) :
    refinePath s (refinePath r l) =
      (refinePath (s * r) l).map (Bond.cast (Nat.mul_assoc s r n)) := by
  rw [refinePath, refinePath, refinePath, List.map_flatMap, List.flatMap_assoc]
  exact congrArg (List.flatMap · l) (funext fun b ↦ refinePath_refineBond s r b)

/-- **A path refined twice, on a lattice of a given size**: for `s r = t`, the path refined `r`
and then `s` times and the path refined `t` times, both transported to a lattice with `N` sites
per side, are the same path. -/
theorem map_cast_refinePath_refinePath [NeZero n] {s r t N : ℕ} (hst : s * r = t)
    (h : s * (r * n) = N) (h' : t * n = N) (l : List (Bond n)) :
    (refinePath s (refinePath r l)).map (Bond.cast h) = (refinePath t l).map (Bond.cast h') := by
  subst hst
  rw [refinePath_refinePath, List.map_map, Bond.cast_comp_cast]

end CoreLean.WilsonLoop
