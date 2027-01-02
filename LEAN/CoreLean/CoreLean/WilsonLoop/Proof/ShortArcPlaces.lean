module

public import CoreLean.WilsonLoop.Proof.ShortArcHull
public import CoreLean.WilsonLoop.Proof.TermGapChoices

/-!
# Shortest arcs and gaps inside a short arc, on two ensembles — [WL] `lem:locality`(i)

`Proof/ShortArcHull.lean` compares the rules of `def:groups-of-step` on two cyclic sequences which
contain a common short arc.  This file states the comparison for the places `(c, p)` of two
ensembles of loops: `a` is an arc of the loop `c` of the first ensemble and `a'` an arc of the loop
`c'` of the second, of one length, each of fewer than half of the traversals of its loop.

## Main statements

* `CyclicArc.loopHull_move`, `CyclicArc.loopHullChoices_move`: the arc of a set of places inside
  `a`, and its choices.
* `CyclicArc.arcGap_move`, `CyclicArc.arcGapChoices_move`: the arc added between two pieces of `a`,
  and its choices.

## Implementation notes

* A set of places inside `a` is the image of a set of positions of the loop `c`.  The results on the
  first ensemble are `CyclicArc.loopHull_image_mk`, `CyclicArc.loopHullChoices_image_mk`,
  `CyclicArc.arcGap_some_some` and `CyclicArc.arcGapChoices_some_some`; the statements here give the
  results on the second in the same form, with the arcs moved by `CyclicArc.move a a'`.
* The sets `X`, `X'` of the crossing bonds are arbitrary and unrelated.

## References

* [WL] `lem:locality`(i), `def:groups-of-step`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.CyclicArc

/-- **The choices of the arc of a set of places on one sequence `c`** are the choices of `c` for its
positions. -/
theorem loopHullChoices_image_mk {κ : Type*} [DecidableEq κ] {P : κ → ℕ}
    (X : ∀ c, Finset (Fin (P c))) {c : κ} [NeZero (P c)] {S : Finset (Fin (P c))}
    (hne : S.Nonempty) :
    loopHullChoices X ((fun x ↦ (⟨c, x⟩ : Σ c, Fin (P c))) '' (S : Set (Fin (P c)))) =
      (hullArcs (X c) S).image fun b ↦ some ⟨c, b⟩ := by
  have hS : positionsOn ((fun x ↦ (⟨c, x⟩ : Σ c, Fin (P c))) '' (S : Set (Fin (P c)))) c = S := by
    ext
    simp
  have h : LiesOn ((fun x ↦ (⟨c, x⟩ : Σ c, Fin (P c))) '' (S : Set (Fin (P c)))) c :=
    ⟨hS.symm ▸ hne, Set.forall_mem_image.2 fun _ _ ↦ rfl⟩
  rw [loopHullChoices_of_liesOn h, hS]

variable {κ κ' : Type*} {P : κ → ℕ} {P' : κ' → ℕ} {c : κ} {c' : κ'} {a : CyclicArc (P c)}
  {a' : CyclicArc (P' c')} (ha : 2 * a.len < P c) (ha' : 2 * a'.len < P' c') (hl : a.len = a'.len)
include ha ha' hl

/-- **The arc of a set of places inside a short arc does not depend on the ensemble** ([WL]
`lem:locality`(i), proof: "it gives the same arc on both"). On the first ensemble it is
`⟨c, hull S⟩` (`CyclicArc.loopHull_image_mk`). -/
theorem loopHull_move [NeZero (P c)] [NeZero (P' c')] {S : Finset (Fin (P c))}
    (hS : S ⊆ a.positions) (hne : S.Nonempty) :
    loopHull ((fun x ↦ (⟨c', movePos a a' x⟩ : Σ c, Fin (P' c))) '' (S : Set (Fin (P c)))) =
      some ⟨c', move a a' (hull S)⟩ := by
  rw [← hull_image_movePos ha ha' hl hS hne, ← loopHull_image_mk (hne.image _), coe_image,
    Set.image_image]

/-- **The choices of the arc of a set of places inside a short arc do not depend on the ensemble**
([WL] `lem:locality`(i), proof), whatever the crossing bonds `X`, `X'`. On the first ensemble they
are the `⟨c, b⟩` for `b` in `hullArcs (X c) S` (`CyclicArc.loopHullChoices_image_mk`). -/
theorem loopHullChoices_move [DecidableEq κ'] [NeZero (P c)] [NeZero (P' c')]
    (X : Finset (Fin (P c))) (X' : ∀ c, Finset (Fin (P' c))) {S : Finset (Fin (P c))}
    (hS : S ⊆ a.positions) (hne : S.Nonempty) :
    loopHullChoices X'
        ((fun x ↦ (⟨c', movePos a a' x⟩ : Σ c, Fin (P' c))) '' (S : Set (Fin (P c)))) =
      (hullArcs X S).image fun b ↦ some ⟨c', move a a' b⟩ := by
  have h := loopHullChoices_image_mk X' (hne.image (movePos a a'))
  rw [coe_image, Set.image_image, hullArcs_image_movePos ha ha' hl X (X' c') hS hne,
    image_image] at h
  exact h

variable {b d : CyclicArc (P c)} (hb : b.positions ⊆ a.positions) (hd : d.positions ⊆ a.positions)
  (hb₀ : 0 < b.len) (hd₀ : 0 < d.len)
include hb hd hb₀ hd₀

/-- **The arc added between two pieces of a short arc does not depend on the ensemble** ([WL]
`lem:locality`(i), proof: "Likewise the shorter gap between two disjoint pieces is the one inside
`A`"): `CyclicArc.arcGap_some_some` with the shorter gap moved. -/
theorem arcGap_move [DecidableEq κ'] :
    arcGap (some ⟨c', move a a' b⟩) (some ⟨c', move a a' d⟩) =
      if Disjoint b.positions d.positions then places ⟨c', move a a' (shorterGap b d)⟩ else ∅ := by
  simp only [arcGap_some_some,
    disjoint_positions_move_iff (show a.len < P c by omega) hl.le hb hd hb₀ hd₀]
  split_ifs with h
  · rw [shorterGap_move ha ha' hl hb hd hb₀ hd₀ h]
  · rfl

/-- **The choices of the arc added between two pieces of a short arc do not depend on the ensemble**
([WL] `lem:locality`(i), proof), whatever the crossing bonds `X`, `X'`:
`CyclicArc.arcGapChoices_some_some` with the gaps moved. -/
theorem arcGapChoices_move [DecidableEq κ'] (X : Finset (Fin (P c)))
    (X' : ∀ c, Finset (Fin (P' c))) :
    arcGapChoices X' (some ⟨c', move a a' b⟩) (some ⟨c', move a a' d⟩) =
      if Disjoint b.positions d.positions then
        (addedGaps X b d).image fun g ↦ some ⟨c', move a a' g⟩ else {none} := by
  simp only [arcGapChoices_some_some,
    disjoint_positions_move_iff (show a.len < P c by omega) hl.le hb hd hb₀ hd₀]
  split_ifs with h
  · rw [addedGaps_move ha ha' hl X (X' c') hb hd hb₀ hd₀ h, image_image]
    rfl
  · rfl

end CoreLean.WilsonLoop.CyclicArc
