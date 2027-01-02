module

public import CoreLean.WilsonLoop.Core.PathFlatten
public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.ElementaryLoops
public import CoreLean.WilsonLoop.Proof.RefineMul

/-!
# Refinements of the elementary loops and of a refined loop — [WL] `eq:recover-step`

The recovery of the step factor ([WL] `eq:recover-step`) evaluates the ratios of conditional words
on squares, on straight circuits and on the dilations `L^m C` of a loop.  The induction
`thm:inductive-step` speaks of loops given at a level `q` and read on a finer lattice
(`def:loop-ensemble`, `eq:lengths-at-step`).  To apply it to these tests one needs that they *are*
refinements of loops at level `q`, as oriented loops with their initial sites: the counts of the
bonds and corners do not determine the observable.

## Main statements

* `CoreLean.WilsonLoop.IsPathFromTo.eq_of_map_orient_eq`,
  `CoreLean.WilsonLoop.Loop.eq_of_base_eq_of_orients_eq`: a path is determined by its initial site
  and its orientations, and so is a loop.
* `CoreLean.WilsonLoop.Loop.refine_square`: the square of side `s` read on the lattice `r` times
  finer is the square of side `r s`.
* `CoreLean.WilsonLoop.Loop.refine_axis`: the axis circuit read on the lattice `r` times finer is
  the axis circuit of that lattice.
* `CoreLean.WilsonLoop.Loop.cast_refine_square`: the same for a lattice of a given size.
* `CoreLean.WilsonLoop.Loop.cast_refine_refine`, `CoreLean.WilsonLoop.Loop.refine_refine_cast`: a
  loop refined `s` and then `r` times is the loop refined `r s` times.
* `CoreLean.WilsonLoop.Loop.cast_refine_refine_comm`: two refinements commute.

## Implementation notes

The lattices with `r (s n)` and `(r s) n` sites per side are equal but not by definition, and the
loops are compared along `Loop.cast`.  The composition follows from that of the paths
(`map_cast_refinePath_refinePath`).

## References

* [WL] `def:loop-ensemble`, `eq:lengths-at-step`, `eq:recover-step`, and the proof of
  `prop:reflection-normalisation`.
-/

public section

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-- **A path is determined by its initial site and its orientations.** -/
theorem IsPathFromTo.eq_of_map_orient_eq {x y y' : Site n} {γ γ' : List (Bond n)}
    (h : IsPathFromTo x γ y) (h' : IsPathFromTo x γ' y')
    (ho : γ.map Bond.orient = γ'.map Bond.orient) : γ = γ' := by
  induction γ generalizing x γ' with
  | nil => exact (List.map_eq_nil_iff.1 ho.symm).symm
  | cons b γ ih =>
    obtain ⟨b', γ', rfl⟩ : ∃ b' δ, γ' = b' :: δ :=
      List.exists_cons_of_ne_nil fun h0 ↦ by simp [h0] at ho
    obtain ⟨hb, hγ⟩ := isPathFromTo_cons.1 h
    obtain ⟨hb', hγ'⟩ := isPathFromTo_cons.1 h'
    obtain ⟨hv, hγo⟩ := List.cons.inj ho
    obtain rfl : b = b' := by
      obtain ⟨hd, hp⟩ := Prod.mk.inj hv
      cases b
      cases b'
      simp_all
    rw [ih hγ hγ' hγo]

namespace Loop

/-- A loop is determined by its list of bonds: the other fields are proofs. -/
theorem bonds_injective : Function.Injective (bonds : Loop n → List (Bond n)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
  rfl

/-- **A loop is determined by its initial site and its orientations**
([WL] `def:loop-ensemble`(i)). -/
theorem eq_of_base_eq_of_orients_eq {C D : Loop n} (hb : C.base = D.base)
    (ho : C.orients = D.orients) : C = D :=
  bonds_injective <| C.isPathFromTo.eq_of_map_orient_eq (hb ▸ D.isPathFromTo) ho

/-- The initial site of a loop whose bonds are a path from `x` is `x`. -/
theorem base_eq_of_isPathFromTo {C : Loop n} {x y : Site n} (h : IsPathFromTo x C.bonds y) :
    C.base = x :=
  C.isPathFromTo.left_unique h (List.ne_nil_of_length_pos C.perimeter_pos)

/-! ### The elementary loops on a finer lattice -/

/-- The square begins at the origin. -/
theorem base_square (μ ν : Fin 4) (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).base = 0 :=
  (base_eq_of_isPathFromTo (isPathFromTo_squareBonds s)).trans (by simp [planeSite])

/-- The axis circuit begins at the origin. -/
theorem base_axis (μ : Fin 4) (hn : 3 ≤ n) : (axis μ n hn).base = 0 :=
  base_eq_of_isPathFromTo (isPathFromTo_axisBonds μ n)

/-- **The square of side `s` read on the lattice `r` times finer is the square of side `r s`**,
with its orientation and its initial site.  In the recovery of the step factor
([WL] `eq:recover-step`) the squares of side `m d` in traversals are the squares of side `m` at the
level whose bonds have `d` traversals. -/
theorem refine_square [NeZero n] (μ ν : Fin 4) (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n)
    {r : ℕ} (hr : 0 < r) :
    (square μ ν h s hs hsn).refine r hr =
      square μ ν h (r * s) (Nat.mul_pos hr hs) (Nat.mul_lt_mul_of_pos_left hsn hr) := by
  refine eq_of_base_eq_of_orients_eq ?_ ?_
  · rw [base_refine, base_square, base_square, scaleSite_zero]
  · rw [orients_refine, orients_square, orients_square, List.flatMap_assoc]
    simp only [List.flatMap_replicate, List.flatten_replicate_replicate, Nat.mul_comm s r]

/-- **The axis circuit read on the lattice `r` times finer is the axis circuit of that lattice**,
with its orientation and its initial site ([WL] `eq:recover-step`, the straight winding loop on the
dilated tori). -/
theorem refine_axis (μ : Fin 4) [NeZero n] (hn : 3 ≤ n) {r : ℕ} (hr : 0 < r) :
    (axis μ n hn).refine r hr = axis μ (r * n) (hn.trans (Nat.le_mul_of_pos_left n hr)) := by
  refine eq_of_base_eq_of_orients_eq ?_ ?_
  · rw [base_refine, base_axis, base_axis, scaleSite_zero]
  · rw [orients_refine, orients_axis, orients_axis, List.flatMap_replicate,
      List.flatten_replicate_replicate, Nat.mul_comm]

/-! ### A loop refined twice -/

/-- The bonds of a loop along an equality of sizes. -/
@[simp]
theorem bonds_cast {n' : ℕ} (h : n = n') (C : Loop n) :
    (C.cast h).bonds = C.bonds.map (Bond.cast h) := by
  subst h
  simp

/-- The square along an equality of sizes is the square. -/
@[simp]
theorem cast_square {n' : ℕ} (e : n = n') (μ ν : Fin 4) (h : μ ≠ ν) {s : ℕ} (hs : 0 < s)
    (hsn : s < n) : (square μ ν h s hs hsn).cast e = square μ ν h s hs (e ▸ hsn) := by
  subst e
  rfl

/-- The axis circuit along an equality of sizes is the axis circuit. -/
@[simp]
theorem cast_axis {n' : ℕ} (e : n = n') (μ : Fin 4) (hn : 3 ≤ n) :
    (axis μ n hn).cast e = axis μ n' (e ▸ hn) := by
  subst e
  rfl

/-- **A square whose side is a multiple of `r` is a refinement**, on a lattice of a given size: for
`r s = t` and `r n = N`, the square of side `t` on the torus with `N` sites per side is the square
of side `s` on the torus with `n` sites per side, read on the lattice `r` times finer.  For
[WL] `eq:recover-step` this applies to the squares of side `(m + 1) d` on the cover with `L^c p`
sites per side, with `r = d`, as soon as `d` divides `L^c p`. -/
theorem cast_refine_square [NeZero n] (μ ν : Fin 4) (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n)
    {r t N : ℕ} (hr : 0 < r) (ht : r * s = t) (hN : r * n = N) :
    ((square μ ν h s hs hsn).refine r hr).cast hN =
      square μ ν h t (ht ▸ Nat.mul_pos hr hs)
        (ht ▸ hN ▸ Nat.mul_lt_mul_of_pos_left hsn hr) := by
  subst ht hN
  rw [cast_rfl, refine_square]

/-- The bonds of a loop read on a finer lattice. -/
theorem bonds_refine [NeZero n] (C : Loop n) {r : ℕ} (hr : 0 < r) :
    (C.refine r hr).bonds = refinePath r C.bonds :=
  rfl

/-- **A loop refined twice, on a lattice of a given size**: for `r s = t`, the loop refined `s` and
then `r` times and the loop refined `t` times, both transported to the lattice with `N` sites per
side, are the same loop ([WL] `def:loop-ensemble`: a loop at level `q` is also a loop at every
finer level). -/
theorem cast_refine_refine [NeZero n] (C : Loop n) {r s t N : ℕ} [NeZero (s * n)]
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hrs : r * s = t) (h : r * (s * n) = N)
    (h' : t * n = N) :
    ((C.refine s hs).refine r hr).cast h = (C.refine t ht).cast h' :=
  bonds_injective <| by
    rw [bonds_cast, bonds_cast, bonds_refine, bonds_refine, bonds_refine]
    exact map_cast_refinePath_refinePath hrs h h' C.bonds

/-- **A loop refined `s` and then `r` times is the loop refined `r s` times**, along
`r (s n) = (r s) n` ([WL] `def:loop-ensemble`, `eq:lengths-at-step`). -/
theorem refine_refine_cast [NeZero n] (C : Loop n) {r s : ℕ} [NeZero (s * n)] (hr : 0 < r)
    (hs : 0 < s) :
    ((C.refine s hs).refine r hr).cast (Nat.mul_assoc r s n).symm =
      C.refine (r * s) (Nat.mul_pos hr hs) :=
  C.cast_refine_refine hr hs (Nat.mul_pos hr hs) rfl _ rfl

/-- **Two refinements of a loop commute**, along `r (s n) = s (r n)`.  The dilation by `r` of a loop
read on a lattice `s` times finer is the dilated loop read on the lattice `s` times finer
([WL] `eq:recover-step`, the loops `L^m C` on the tori `L^m T`). -/
theorem cast_refine_refine_comm [NeZero n] (C : Loop n) {r s : ℕ} [NeZero (s * n)]
    [NeZero (r * n)] (hr : 0 < r) (hs : 0 < s) :
    ((C.refine s hs).refine r hr).cast (Nat.mul_left_comm r s n) = (C.refine r hr).refine s hs :=
  (C.cast_refine_refine hr hs (Nat.mul_pos hs hr) (Nat.mul_comm r s) _ (Nat.mul_assoc s r n)).trans
    (C.cast_refine_refine hs hr (Nat.mul_pos hs hr) rfl rfl (Nat.mul_assoc s r n)).symm

end Loop

end CoreLean.WilsonLoop
