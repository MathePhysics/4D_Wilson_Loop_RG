module

public import CoreLean.WilsonLoop.Proof.ElementaryLoops
import CoreLean.Transports
import CoreLean.WilsonLoop.ForMathlib.Data.List.CyclicTurnsReverse
import CoreLean.WilsonLoop.Proof.RecoveryRefinement

/-!
# The loop with the opposite orientation

For a loop `C` with the bonds `b₁, …, b_P` the loop `C⁻¹` ([WL], before `cor:symmetries`: "`C^{-1}`
denotes the loop `C` with the opposite orientation") has the bonds `b_P⁻¹, …, b₁⁻¹`.  Its sites are
the end points of the bonds of `C`, a rotation of the sites of `C`.

## Main definitions

* `CoreLean.WilsonLoop.Loop.reverse`: the loop `C⁻¹`.
* `CoreLean.WilsonLoop.Loop.flip`: the orientation `-v` opposite to the orientation `v`.

## Main statements

* `Loop.reverse_reverse`: `(C⁻¹)⁻¹ = C`, as lists of bonds.
* `Loop.orients_reverse`, `Loop.corners_reverse_perm`: the orientations of `C⁻¹` are those of `C`,
  opposite and in the opposite order; a corner `(v, w)` of `C` is the corner `(-w, -v)` of `C⁻¹`.
* `Loop.base_reverse`, `Loop.reverse_square`: `C⁻¹` has the initial site of `C`, and the reversed
  square is the square with the two axes exchanged.
* `Loop.refine_reverse`: reading a loop on a finer lattice commutes with the reversal.
* `Loop.hol_reverse`: the holonomy of `C⁻¹` is the inverse of that of `C`.

## References

* [WL] `def:loop-ensemble`(i), `cor:symmetries`(iii), `prop:reflection-normalisation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-! ### Reversed bonds and paths -/

/-- The reversed bond ends where the bond begins.  This is `Bond.rev_plus` without the assumption
`n ≠ 0`, which a `Loop n` does not provide. -/
theorem _root_.CoreLean.Bond.plus_rev (b : Bond n) : b.rev.plus = b.site := by
  obtain ⟨x, μ, _ | _⟩ := b <;> simp [Bond.rev, Bond.plus]

/-- The bond reversed twice is the bond.  This is `BlockHolonomies.bond_rev_rev` without the
assumption `n ≠ 0`. -/
theorem _root_.CoreLean.Bond.rev_involutive : Function.Involutive (Bond.rev : Bond n → Bond n) := by
  rintro ⟨x, μ, _ | _⟩ <;> simp [Bond.rev, Bond.plus]

/-- The `r` fine bonds of a reversed bond are the reversed fine bonds of the bond, in the opposite
order. -/
theorem refineBond_rev [NeZero n] (r : ℕ) (b : Bond n) :
    refineBond r b.rev = ((refineBond r b).map Bond.rev).reverse := by
  refine List.ext_getElem (by simp [refineBond]) fun j hj _ ↦ ?_
  have hj : j < r := by simpa [refineBond] using hj
  have hc : ((r - 1 - j : ℕ) : ℤ) = r - 1 - j := by omega
  obtain ⟨x, μ, s⟩ := b
  simp only [refineBond, List.getElem_reverse, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range, Bond.rev, scaleSite_plus, Bond.mk.injEq, and_true, hc]
  cases s <;> simp only [Bond.plus, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] <;> module

/-- Reading a path on a finer lattice commutes with the reversal of paths.  The reversed path
`(γ.map Bond.rev).reverse` is `RegularAverages.rv γ`, by definition. -/
theorem refinePath_reverse_map_rev [NeZero n] (r : ℕ) (γ : List (Bond n)) :
    refinePath r (γ.map Bond.rev).reverse = ((refinePath r γ).map Bond.rev).reverse := by
  induction γ with
  | nil => rfl
  | cons b γ ih =>
    rw [List.map_cons, List.reverse_cons, refinePath_append, ih, refinePath_cons, refinePath_cons,
      refinePath_nil, List.append_nil, refineBond_rev, List.map_append, List.reverse_append]

namespace Loop

/-! ### The reversed loop -/

/-- The end points of the bonds of a loop are its sites, rotated by one. -/
theorem map_plus_bonds (C : Loop n) : C.bonds.map Bond.plus = C.sites.rotate 1 := by
  refine List.ext_getElem (by simp [sites]) fun i h _ ↦ ?_
  simpa [sites, List.getElem_rotate] using C.plus_getElem i (by simpa using h)

/-- **The loop `C⁻¹`**, the loop `C` with the opposite orientation ([WL], before `cor:symmetries`):
the reversed bonds in the opposite order. -/
def reverse (C : Loop n) : Loop n where
  bonds := (C.bonds.map Bond.rev).reverse
  three_le := by simpa using C.three_le
  closed p hp := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < C.bonds.length := by simpa using hi
    have key (a b : ℕ) (ha : a < C.bonds.length) (hb : b < C.bonds.length)
        (hab : (b + 1) % C.bonds.length = a) : C.bonds[a].site = C.bonds[b].plus := by
      subst hab
      exact (C.plus_getElem b hb).symm
    simp only [List.getElem_zip, List.getElem_rotate, List.getElem_reverse, List.getElem_map,
      List.length_reverse, List.length_map, Bond.plus_rev]
    refine key _ _ _ _ ?_
    rcases Nat.lt_or_ge (i + 1) C.bonds.length with h | h
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : i + 1 = C.bonds.length := by omega
      rw [h1, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel C.perimeter_pos, Nat.mod_self]
      omega
  nodup := by
    rw [List.map_reverse, List.nodup_reverse, List.map_map]
    change (C.bonds.map Bond.plus).Nodup
    rw [C.map_plus_bonds, List.nodup_rotate]
    exact C.nodup

@[simp]
theorem bonds_reverse (C : Loop n) : C.reverse.bonds = (C.bonds.map Bond.rev).reverse := rfl

/-- Reversing a loop twice gives the loop, with the same first bond. -/
@[simp]
theorem reverse_reverse (C : Loop n) : C.reverse.reverse = C :=
  bonds_injective <| by simp [List.map_reverse, Bond.rev_involutive.comp_self]

/-- The sites of `C⁻¹` are those of `C` in the opposite order, beginning with the first one. -/
theorem sites_reverse (C : Loop n) : C.reverse.sites = (C.sites.rotate 1).reverse := by
  rw [← C.map_plus_bonds]
  simp [sites, Function.comp_def, Bond.rev]

/-- The loop `C⁻¹` has the initial site of `C`. -/
@[simp]
theorem base_reverse (C : Loop n) : C.reverse.base = C.base := by
  have h : C.sites ≠ [] := by
    simpa [sites] using List.ne_nil_of_length_pos C.perimeter_pos
  obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil h
  simp [base, sites_reverse, hl]

/-! ### Orientations and corners -/

/-- The orientation `-v` opposite to the orientation `v` of a bond. -/
def flip (v : Fin 4 × Bool) : Fin 4 × Bool := (v.1, !v.2)

@[simp]
theorem flip_mk (μ : Fin 4) (s : Bool) : flip (μ, s) = (μ, !s) := rfl

@[simp]
theorem flip_flip (v : Fin 4 × Bool) : flip (flip v) = v := by simp [flip]

theorem flip_injective : Function.Injective flip :=
  Function.LeftInverse.injective flip_flip

/-- The orientations of `C⁻¹` are those of `C`, opposite and in the opposite order. -/
theorem orients_reverse (C : Loop n) : C.reverse.orients = (C.orients.map flip).reverse := by
  simp [orients, Function.comp_def, flip, Bond.orient, Bond.rev]

/-- **The corners of `C⁻¹`**: the corner `(v, w)` of `C` is the corner `(-w, -v)` of `C⁻¹`. -/
theorem corners_reverse_perm (C : Loop n) :
    C.reverse.corners.Perm (C.corners.map fun c ↦ (flip c.2, flip c.1)) := by
  rw [corners_eq_cyclicTurns, corners_eq_cyclicTurns, orients_reverse]
  refine (List.cyclicTurns_reverse_perm _).trans (.of_eq ?_)
  rw [List.cyclicTurns_map flip_injective, List.map_map]
  rfl

/-- **The reversed square is the square with the two axes exchanged**, with the same initial
site. -/
theorem reverse_square {μ ν : Fin 4} (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).reverse = square ν μ h.symm s hs hsn := by
  refine eq_of_base_eq_of_orients_eq ?_ ?_
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [base_reverse]
    simp [base, sites, square, squareBonds, List.range_succ_eq_map, planeSite]
  · simp [orients_reverse, orients_square]

/-! ### Finer lattices and the holonomy -/

/-- Reading a loop on a finer lattice commutes with the reversal. -/
theorem refine_reverse [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r) :
    (C.refine r hr).reverse = C.reverse.refine r hr :=
  bonds_injective (refinePath_reverse_map_rev r C.bonds).symm

/-- **The holonomy of `C⁻¹`** is the inverse of the holonomy of `C`. -/
theorem hol_reverse {N : ℕ} {G : GaugeGroup N} [NeZero n] (C : Loop n) (r : ℕ) [NeZero r]
    (V : GField G (r * n)) : C.reverse.hol r V = (C.hol r V)⁻¹ := by
  refine Subtype.ext ?_
  change V.toConfig.hol (refinePath r C.reverse.bonds) = (V.toConfig.hol (refinePath r C.bonds))⁻¹
  rw [bonds_reverse, refinePath_reverse_map_rev, Transports.hol_rev]

end Loop

end CoreLean.WilsonLoop
