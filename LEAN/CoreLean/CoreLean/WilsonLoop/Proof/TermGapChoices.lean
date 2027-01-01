module

public import CoreLean.WilsonLoop.Proof.MatchedGapChoices
public import CoreLean.WilsonLoop.Proof.TermConstituents

/-!
# The choices of the arcs of a term, and their refinements — [WL] `def:groups-of-step`

The arc `I_i(M)` of a marked polymer on one loop and the arc added between two tied constituents are
chosen in [WL] `def:groups-of-step` by the length and the ends supplied by a cube boundary, all
remaining choices having equal weights.  `Proof/GapChoices.lean` defines these choices on one cyclic
sequence.  This file defines them on the places `(c, p)` of several loops, applies them to a marked
polymer, and proves that they correspond in two runs whose fine lattices differ by the factor `L`
(Supplement `lem:matched-intervals`).

`CyclicArc.loopHull`, `CyclicArc.arcGap` and `MarkedConstituent.loopArc` take one arc of least start
instead.  This arc need not correspond in the two runs, so the comparison of two runs uses the
choices of this file.

## Main definitions

* `CyclicArc.loopHullChoices X S`: the choices of the arc of a set `S` of places on one loop, for
  the crossing bonds `X c` of the loops; `{none}` if `S` does not lie on one loop.
* `CyclicArc.arcGapChoices X I J`: the choices of the arc added between two arcs; `{none}` if none
  is added.
* `CubeGrid.IsBondIn`, `CubeGrid.IsCrossing`: a bond lies in a union of cubes, both its sites being
  in it, and a bond crosses the boundary of a cube.
* `MarkedConstituent.occupiedBonds`, `MarkedConstituent.loopArcChoices`: the places occupied by the
  groups of a marked polymer, the bonds read as segments, and the choices of its arc `I_i(M)`.
* `CyclicArc.refinePlaces`, `CyclicArc.refineCrossings`, `CyclicArc.refineLoopArc`,
  `CyclicArc.refineLoopGap`: the refinements of `Proof/MatchedGapChoices.lean` on several loops.

## Main statements

* `CyclicArc.loopHullChoices_refinePlaces`, `CyclicArc.arcGapChoices_refineLoopArc`: the choices on
  the refined loops are the refinements of the choices.
* `MarkedConstituent.loopArcChoices_refine`: the same for the arcs of two marked polymers with
  corresponding occupied places.
* `CyclicArc.refineSet_bondsBetween`: the bonds with both sites in a union of cubes correspond.

## Implementation notes

* **The bonds in a component.**  Supplement `lem:matched-intervals` uses the bonds which lie in a
  union of cubes from the first to the last site there: a bond is in `Y` if both its sites are.
  `MarkedConstituent.occupied` assigns a bond to the cube of the initial site of the positive bond
  carrying it.  With that reading an interval can contain a bond which crosses the boundary, and the
  intervals of the two runs do not satisfy the relations of the lemma; `occupiedBonds` has the
  reading of the lemma.  The two readings agree on the bonds which cross no boundary.
* **A site alone.**  If a loop has one site in a union of cubes and leaves it at both sides, no bond
  of the coarser run lies in it, but `L - 1` bonds of the finer run do.  `refineSet_bondsBetween`
  excludes this by a hypothesis.  It holds for loops which turn only at sites of a coarser lattice,
  since a site next to a boundary is then inside a straight part of the loop.

## References

* [WL] `def:groups-of-step`; Supplement `lem:matched-intervals`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace CyclicArc

open Fin.NatCast Fin.CommRing

/-! ### The choices on several loops -/

section Places

variable {κ : Type*} {P : κ → ℕ} (X : ∀ c, Finset (Fin (P c)))

open Classical in
/-- The positions of a set of places on the loop `c`. -/
def positionsOn (S : Set (Σ c, Fin (P c))) (c : κ) : Finset (Fin (P c)) :=
  univ.filter fun i ↦ ⟨c, i⟩ ∈ S

@[simp]
theorem mem_positionsOn {S : Set (Σ c, Fin (P c))} {c : κ} {i : Fin (P c)} :
    i ∈ positionsOn S c ↔ ⟨c, i⟩ ∈ S := by
  simp [positionsOn]

/-- A set of places lies on the loop `c`: it has a place there and no other places. -/
def LiesOn (S : Set (Σ c, Fin (P c))) (c : κ) : Prop :=
  (positionsOn S c).Nonempty ∧ ∀ p ∈ S, p.1 = c

theorem LiesOn.unique {S : Set (Σ c, Fin (P c))} {c c' : κ} (h : LiesOn S c) (h' : LiesOn S c') :
    c = c' := by
  obtain ⟨i, hi⟩ := h.1
  exact h'.2 _ (mem_positionsOn.1 hi)

variable [DecidableEq κ]

open Classical in
/-- **The choices of the arc of a set of places on one loop** ([WL] `def:groups-of-step`, the arc
`I_i(M)`): if the set lies on one loop `c`, the arcs `CyclicArc.hullArcs` of `c` around it, for the
bonds `X c` which cross the boundary of a cube; otherwise there is no arc. -/
def loopHullChoices (S : Set (Σ c, Fin (P c))) : Finset (Option (Σ c, CyclicArc (P c))) :=
  if h : ∃ c, LiesOn S c then
    haveI : NeZero (P h.choose) := ⟨h.choose_spec.1.choose.pos.ne'⟩
    (hullArcs (X h.choose) (positionsOn S h.choose)).image fun a ↦ some ⟨h.choose, a⟩
  else {none}

variable {X}

theorem loopHullChoices_of_liesOn {S : Set (Σ c, Fin (P c))} {c : κ} [NeZero (P c)]
    (h : LiesOn S c) :
    loopHullChoices X S = (hullArcs (X c) (positionsOn S c)).image fun a ↦ some ⟨c, a⟩ := by
  have hex : ∃ c, LiesOn S c := ⟨c, h⟩
  obtain rfl := h.unique hex.choose_spec
  rw [loopHullChoices, dite_eq_left hex]

theorem loopHullChoices_of_forall_not {S : Set (Σ c, Fin (P c))} (h : ∀ c, ¬LiesOn S c) :
    loopHullChoices X S = {none} :=
  dite_eq_right (not_exists.2 h)

theorem loopHullChoices_nonempty (S : Set (Σ c, Fin (P c))) : (loopHullChoices X S).Nonempty := by
  by_cases h : ∃ c, LiesOn S c
  · obtain ⟨c, hc⟩ := h
    have : NeZero (P c) := ⟨hc.1.choose.pos.ne'⟩
    rw [loopHullChoices_of_liesOn hc]
    exact (hullArcs_nonempty hc.1).image _
  · rw [loopHullChoices_of_forall_not (not_exists.1 h)]
    exact singleton_nonempty _

/-- **A set on one loop lies in each chosen arc.** -/
theorem subset_places_of_mem_loopHullChoices {S : Set (Σ c, Fin (P c))} {I : Σ c, CyclicArc (P c)}
    (h : some I ∈ loopHullChoices X S) : S ⊆ places I := by
  by_cases hS : ∃ c, LiesOn S c
  · obtain ⟨c, hc⟩ := hS
    have : NeZero (P c) := ⟨hc.1.choose.pos.ne'⟩
    rw [loopHullChoices_of_liesOn hc] at h
    obtain ⟨a, ha, hI⟩ := mem_image.1 h
    obtain rfl := Option.some_injective _ hI
    rintro ⟨c', i⟩ hp
    obtain rfl : c' = c := hc.2 _ hp
    exact mem_places_mk.2 (subset_positions_of_mem_hullArcs ha (mem_positionsOn.2 hp))
  · simp [loopHullChoices_of_forall_not (not_exists.1 hS)] at h

variable (X) in
/-- **The choices of the arc added between two arcs** ([WL] `def:groups-of-step`): if both are arcs
of one loop and disjoint, the gaps `CyclicArc.addedGaps` between them; no arc otherwise
(`CyclicArc.arcGap`). -/
def arcGapChoices : Option (Σ c, CyclicArc (P c)) → Option (Σ c, CyclicArc (P c)) →
    Finset (Option (Σ c, CyclicArc (P c)))
  | some ⟨c, a⟩, some ⟨c', b⟩ =>
    if h : c = c' then
      if Disjoint (h ▸ a).positions b.positions then
        (addedGaps (X c') (h ▸ a) b).image fun g ↦ some ⟨c', g⟩
      else {none}
    else {none}
  | _, _ => {none}

@[simp]
theorem arcGapChoices_none_left (J : Option (Σ c, CyclicArc (P c))) :
    arcGapChoices X none J = {none} :=
  rfl

@[simp]
theorem arcGapChoices_none_right (I : Option (Σ c, CyclicArc (P c))) :
    arcGapChoices X I none = {none} := by
  rcases I with _ | ⟨c, a⟩ <;> rfl

theorem arcGapChoices_some_some {c : κ} (a b : CyclicArc (P c)) :
    arcGapChoices X (some ⟨c, a⟩) (some ⟨c, b⟩) =
      if Disjoint a.positions b.positions then
        (addedGaps (X c) a b).image fun g ↦ some ⟨c, g⟩ else {none} := by
  simp [arcGapChoices]

theorem arcGapChoices_of_ne {c c' : κ} (h : c ≠ c') (a : CyclicArc (P c)) (b : CyclicArc (P c')) :
    arcGapChoices X (some ⟨c, a⟩) (some ⟨c', b⟩) = {none} := by
  simp [arcGapChoices, h]

theorem arcGapChoices_nonempty (I J : Option (Σ c, CyclicArc (P c))) :
    (arcGapChoices X I J).Nonempty := by
  rcases I with _ | ⟨c, a⟩
  · simp
  rcases J with _ | ⟨c', b⟩
  · simp
  obtain rfl | h := eq_or_ne c c'
  · rw [arcGapChoices_some_some]
    split_ifs
    · exact (addedGaps_nonempty a b).image _
    · exact singleton_nonempty _
  · simp [arcGapChoices_of_ne h]

/-- **The choices do not depend on the order of the pair.** -/
theorem arcGapChoices_comm (I J : Option (Σ c, CyclicArc (P c))) :
    arcGapChoices X I J = arcGapChoices X J I := by
  rcases I with _ | ⟨c, a⟩
  · simp
  rcases J with _ | ⟨c', b⟩
  · simp
  obtain rfl | h := eq_or_ne c c'
  · simp [arcGapChoices_some_some, addedGaps_comm a b, disjoint_comm]
  · rw [arcGapChoices_of_ne h, arcGapChoices_of_ne h.symm]

end Places

/-! ### The refinement on several loops -/

section Refine

variable {κ : Type*} {P Q : κ → ℕ} (L : ℕ) [NeZero L] (hQ : ∀ c, Q c = P c * L)
  (X : ∀ c, Finset (Fin (P c)))

/-- An arc read on a cyclic sequence of the same length. -/
def castLen {m n : ℕ} (h : m = n) (a : CyclicArc m) : CyclicArc n :=
  ⟨Fin.cast h a.start, a.len, h ▸ a.len_le⟩

@[simp]
theorem castLen_rfl {m : ℕ} (a : CyclicArc m) : a.castLen rfl = a :=
  rfl

/-- The crossing bonds of the refined loops (`CyclicArc.refineCrossing`), for loops of
`Q c = P c * L` bonds. -/
def refineCrossings (c : κ) : Finset (Fin (Q c)) :=
  univ.filter fun i ↦ Fin.cast (hQ c) i ∈ refineCrossing L (X c)

/-- The refined set of places (`CyclicArc.refineSet`). -/
def refinePlaces [∀ c, NeZero (P c)] (S : Set (Σ c, Fin (P c))) : Set (Σ c, Fin (Q c)) :=
  {q | Fin.cast (hQ q.1) q.2 ∈ refineSet L (X q.1) (positionsOn S q.1)}

/-- The refined arc (`CyclicArc.refineArc`) on its loop. -/
def refineLoopArc : Option (Σ c, CyclicArc (P c)) → Option (Σ c, CyclicArc (Q c)) :=
  Option.map fun I ↦ ⟨I.1, (refineArc L (X I.1) I.2).castLen (hQ I.1).symm⟩

/-- The refined gap (`CyclicArc.refineGap`) on its loop. -/
def refineLoopGap : Option (Σ c, CyclicArc (P c)) → Option (Σ c, CyclicArc (Q c)) :=
  Option.map fun I ↦ ⟨I.1, (refineGap L (X I.1) I.2).castLen (hQ I.1).symm⟩

variable {L X}

variable [DecidableEq κ]

/-- **The choices of the arc of a set of places on the refined loops are the refinements of the
choices** (Supplement `lem:matched-intervals`, proof). -/
theorem loopHullChoices_refinePlaces [∀ c, NeZero (P c)] (hL : Odd L) (S : Set (Σ c, Fin (P c))) :
    loopHullChoices (refineCrossings L hQ X) (refinePlaces L hQ X S) =
      (loopHullChoices X S).image (refineLoopArc L hQ X) := by
  obtain rfl : Q = fun c ↦ P c * L := funext hQ
  have hX : refineCrossings L hQ X = fun c ↦ refineCrossing L (X c) := by
    funext c; ext; simp [refineCrossings]
  have hS (c : κ) : positionsOn (refinePlaces L hQ X S) c =
      refineSet L (X c) (positionsOn S c) := by
    ext; simp [refinePlaces]
  have hlies (c : κ) : LiesOn (refinePlaces L hQ X S) c ↔ LiesOn S c := by
    have hne (c : κ) : (positionsOn (refinePlaces L hQ X S) c).Nonempty ↔
        (positionsOn S c).Nonempty := by
      rw [hS]
      refine ⟨fun ⟨y, hy⟩ ↦ nonempty_of_mem_refineSet hy, fun ⟨p, hp⟩ ↦
        ⟨Fin.mkDivMod p 0, mkDivMod_mem_refineSet.2 (Or.inl hp)⟩⟩
    refine and_congr (hne c) ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (hne p.1).2 ⟨p.2, mem_positionsOn.2 hp⟩
      exact h _ (mem_positionsOn.1 hy)
    · obtain ⟨y, hy⟩ := (hne p.1).1 ⟨p.2, mem_positionsOn.2 hp⟩
      exact h _ (mem_positionsOn.1 hy)
  by_cases h : ∃ c, LiesOn S c
  · obtain ⟨c, hc⟩ := h
    rw [loopHullChoices_of_liesOn hc, loopHullChoices_of_liesOn ((hlies c).2 hc), hS, hX,
      hullArcs_refineSet hL, image_image, image_image]
    rfl
  · rw [not_exists] at h
    rw [loopHullChoices_of_forall_not h,
      loopHullChoices_of_forall_not fun c ↦ mt (hlies c).1 (h c), image_singleton]
    rfl

/-- **The choices of the added arc on the refined loops are the refinements of the choices**
(Supplement `lem:matched-intervals`, proof), for two arcs which are not empty and which, if they
are disjoint arcs of one loop, touch at most off the boundaries of the cubes. -/
theorem arcGapChoices_refineLoopArc (hL : Odd L) {I J : Option (Σ c, CyclicArc (P c))}
    (hI : ∀ I' ∈ I, 0 < I'.2.len) (hJ : ∀ J' ∈ J, 0 < J'.2.len)
    (htouch : ∀ c a b, I = some ⟨c, a⟩ → J = some ⟨c, b⟩ → Disjoint a.positions b.positions →
      TouchesOffBoundary (X c) a b ∧ TouchesOffBoundary (X c) b a) :
    arcGapChoices (refineCrossings L hQ X) (refineLoopArc L hQ X I) (refineLoopArc L hQ X J) =
      (arcGapChoices X I J).image (refineLoopGap L hQ X) := by
  obtain rfl : Q = fun c ↦ P c * L := funext hQ
  have hX : refineCrossings L hQ X = fun c ↦ refineCrossing L (X c) := by
    funext c; ext; simp [refineCrossings]
  rcases I with _ | ⟨c, a⟩
  · simp [refineLoopArc, refineLoopGap]
  rcases J with _ | ⟨c', b⟩
  · simp [refineLoopArc, refineLoopGap]
  have ha : 0 < a.len := hI _ rfl
  have hb : 0 < b.len := hJ _ rfl
  simp only [refineLoopArc, Option.map_some, castLen_rfl, hX]
  obtain rfl | h := eq_or_ne c c'
  · rw [arcGapChoices_some_some, arcGapChoices_some_some]
    by_cases hd : Disjoint a.positions b.positions
    · obtain ⟨hab, hba⟩ := htouch c a b rfl rfl hd
      rw [ite_eq_left hd, ite_eq_left ((disjoint_refineArc_iff ha hb hab hba).2 hd),
        addedGaps_refineArc hL ha hb hd hab hba, image_image, image_image]
      rfl
    · have hd' : ¬Disjoint (refineArc L (X c) a).positions (refineArc L (X c) b).positions := by
        have : NeZero (P c) := ⟨a.start.pos.ne'⟩
        rw [← refineSet_positions hL ha, ← refineSet_positions hL hb]
        obtain ⟨p, hpa, hpb⟩ := not_disjoint_iff.1 hd
        exact not_disjoint_iff.2 ⟨Fin.mkDivMod p 0, mkDivMod_mem_refineSet.2 (Or.inl hpa),
          mkDivMod_mem_refineSet.2 (Or.inl hpb)⟩
      rw [ite_eq_right hd, ite_eq_right hd', image_singleton]
      rfl
  · rw [arcGapChoices_of_ne h, arcGapChoices_of_ne h, image_singleton]
    rfl

end Refine

/-! ### The bonds in a union of cubes -/

section BondsBetween

variable {P L : ℕ} [NeZero P] [NeZero L] {X : Finset (Fin P)}

open Classical in
/-- The bonds of a loop with both sites in a set of sites, given by the numbers `i` of the sites
of the loop in it; the bond `i` runs from the site `i` to the site `i + 1`. -/
def bondsBetween (Z : Set (Fin P)) : Finset (Fin P) :=
  univ.filter fun i ↦ i ∈ Z ∧ i + 1 ∈ Z

@[simp]
theorem mem_bondsBetween {Z : Set (Fin P)} {i : Fin P} :
    i ∈ bondsBetween Z ↔ i ∈ Z ∧ i + 1 ∈ Z := by
  simp [bondsBetween]

/-- **The bonds in a union of cubes correspond in the two runs** (Supplement
`lem:matched-intervals`, proof: "the bonds of a loop which lie in a union of cubes run, in each run,
from the first to the last site of its fine lattice there").  The sites of the refined loop in the
first half of the bond `p`, up to the boundary at its midpoint, are in the union of cubes iff the
first site of `p` is, the others iff its last site is (`hZ`).  A bond with one site in the union
crosses its boundary (`hX`), and no site of the loop in the union is alone (`halone`). -/
theorem refineSet_bondsBetween {Z : Set (Fin P)} {Z' : Set (Fin (P * L))}
    (hZ : ∀ p (t : Fin L), Fin.mkDivMod p t ∈ Z' ↔ if t ≤ half L then p ∈ Z else p + 1 ∈ Z)
    (hX : ∀ p, ¬(p ∈ Z ↔ p + 1 ∈ Z) → p ∈ X) (halone : ∀ p ∈ Z, p - 1 ∈ Z ∨ p + 1 ∈ Z) :
    refineSet L X (bondsBetween Z) = bondsBetween Z' := by
  have hsucc (p : Fin P) (t : Fin L) :
      Fin.mkDivMod p t + 1 ∈ Z' ↔ if t < half L then p ∈ Z else p + 1 ∈ Z := by
    let a : CyclicArc P := ⟨p, 0, Nat.zero_le _⟩
    let A : CyclicArc (P * L) := ⟨Fin.mkDivMod p 0, 0, Nat.zero_le _⟩
    have h (i : ℕ) (s : Fin L) : A.pos (i * L + s) = Fin.mkDivMod (a.pos i) s := by
      simpa using pos_mul_add_sub (a := a) (A := A) (s := 0) rfl i s (by simp)
    have h₀ := h 0 t
    rw [show a.pos 0 = p from a.pos_zero, zero_mul, zero_add] at h₀
    rw [← h₀, ← pos_succ]
    have hhalf := (half L).isLt
    obtain ht | ht := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt t.isLt)
    · have h₁ := h 0 ⟨t + 1, ht⟩
      rw [show a.pos 0 = p from a.pos_zero, zero_mul, zero_add] at h₁
      rw [h₁, hZ]
      simp only [Fin.le_def, Fin.lt_def, Nat.succ_le_iff]
    · have h₁ := h 1 0
      rw [show a.pos 1 = p + 1 by rw [pos_succ, pos_zero], Fin.val_zero, one_mul, add_zero] at h₁
      rw [show (t : ℕ) + 1 = L from ht, h₁, hZ, ite_eq_left (Fin.zero_le _),
        ite_eq_right (by rw [Fin.lt_def]; omega)]
  ext y
  rw [← Fin.divNat_mkDivMod_modNat y]
  generalize y.divNat = p, y.modNat = t
  have hp := hX p
  have h₁ := halone p
  have h₂ := halone (p + 1)
  rw [add_sub_cancel_right] at h₂
  simp only [mkDivMod_mem_refineSet, mem_bondsBetween, hZ, hsucc, sub_add_cancel]
  rcases lt_trichotomy t (half L) with ht | ht | ht
  · simp only [ht, ht.le, ht.not_gt, ↓reduceIte]
    tauto
  · simp only [ht, le_refl, lt_irrefl, ↓reduceIte]
    tauto
  · simp only [ht, ht.not_ge, ht.not_gt, ↓reduceIte]
    tauto

end BondsBetween

end CyclicArc

/-! ### The bonds in a component -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **A bond lies in a union of cubes** (Supplement `lem:matched-intervals`): both its sites are in
it. -/
def IsBondIn (Y : Finset g.Idx) (b : Bond n) : Prop :=
  g.cubeOf b.site ∈ Y ∧ g.cubeOf b.plus ∈ Y

/-- **A bond crosses the boundary of a cube**: its sites are in different cubes. -/
def IsCrossing (b : Bond n) : Prop :=
  g.cubeOf b.site ≠ g.cubeOf b.plus

variable {g} {Y : Finset g.Idx} {b : Bond n}

omit [NeZero n] in
/-- A bond with one site in a union of cubes crosses the boundary of a cube. -/
theorem isCrossing_of_not_iff (h : ¬(g.cubeOf b.site ∈ Y ↔ g.cubeOf b.plus ∈ Y)) :
    g.IsCrossing b := fun e ↦ h (by rw [e])

omit [NeZero n] in
/-- The initial site of the positive bond carrying a bond is one of its two sites. -/
theorem posCoord_snd_eq_or (b : Bond n) : b.posCoord.2 = b.site ∨ b.posCoord.2 = b.plus := by
  obtain ⟨x, μ, s⟩ := b
  cases s <;> simp [Bond.plus]

omit [NeZero n] in
/-- A bond in a union of cubes is in it for the reading by the initial site of the positive bond. -/
theorem IsBondIn.cubeOf_posCoord_mem (h : g.IsBondIn Y b) : g.cubeOf b.posCoord.2 ∈ Y := by
  rcases posCoord_snd_eq_or b with e | e <;> rw [e]
  exacts [h.1, h.2]

omit [NeZero n] in
/-- **The two readings agree on the bonds which cross no boundary.** -/
theorem isBondIn_iff_of_not_isCrossing (h : ¬g.IsCrossing b) :
    g.IsBondIn Y b ↔ g.cubeOf b.posCoord.2 ∈ Y := by
  have h : g.cubeOf b.site = g.cubeOf b.plus := not_not.1 h
  refine ⟨IsBondIn.cubeOf_posCoord_mem, fun hY ↦ ?_⟩
  rcases posCoord_snd_eq_or b with e | e <;> rw [e] at hY
  exacts [⟨hY, h ▸ hY⟩, ⟨h ▸ hY, hY⟩]

end CubeGrid

/-! ### The arc of a marked polymer -/

namespace MarkedConstituent

section Choices

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k} (X : ∀ c, Finset (Fin (γ c).length))
  (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- **The places occupied by the groups of a marked polymer**, the bonds read as segments
(Supplement `lem:matched-intervals`): the fine bonds of the loops with both sites in a component,
and the intervals of the touched members ([WL] `sec:localisation-expansion`, the sets `S′ᵢ(Y)`).
`MarkedConstituent.occupied` reads a bond by one of its sites. -/
def occupiedBonds : Set (Σ c, Fin (γ c).length) :=
  {p | ∃ Y ∈ M.components, (C.pi k hk).IsBondIn Y ((γ p.1).get p.2)} ∪
    ⋃ W ∈ M.touched, (W.2.places : Set (Σ c, Fin (γ c).length))

/-- The places of the bonds in a component are occupied for both readings. -/
theorem occupiedBonds_subset_occupied : M.occupiedBonds ⊆ M.occupied :=
  Set.union_subset_union_left _ fun _ ⟨Y, hY, h⟩ ↦ ⟨Y, hY, h.cubeOf_posCoord_mem⟩

/-- **The choices of the arc `I_i(M)` of a marked polymer** ([WL] `def:groups-of-step`): if the
places occupied by its groups lie on one loop, the loop with a longest run of unoccupied bonds
removed, at equal lengths one with the fewest ends supplied by a cube boundary, for the crossing
bonds `X c` of the loops.  Each of them has the weight `1 / #(M.loopArcChoices X)`. -/
def loopArcChoices : Finset (Option (Σ c, CyclicArc (γ c).length)) :=
  CyclicArc.loopHullChoices X M.occupiedBonds

theorem loopArcChoices_nonempty : (M.loopArcChoices X).Nonempty :=
  CyclicArc.loopHullChoices_nonempty _

variable {X M}

/-- The places occupied by the groups of a marked polymer lie in each choice of its arc. -/
theorem occupiedBonds_subset_of_mem_loopArcChoices {I : Σ c, CyclicArc (γ c).length}
    (h : some I ∈ M.loopArcChoices X) : M.occupiedBonds ⊆ CyclicArc.places I :=
  CyclicArc.subset_places_of_mem_loopHullChoices h

/-- **The choices of the arc of a marked polymer correspond in the two runs** (Supplement
`lem:matched-intervals`, proof: "exactly the same alternatives and weights").  The loops `γ'` of the
finer run have `L` bonds for each bond of the loops `γ`, and the places occupied by the groups of
`M'` are the refinement of those occupied by the groups of `M`. -/
theorem loopArcChoices_refine {C' : CubeSystem} {γ' : κ → List (Bond C'.size)} {k' : ℕ}
    {hk₁ : k' ≤ C'.k} {hk₁' : k' + 1 ≤ C'.k}
    {M' : MarkedConstituent (C'.pi k' hk₁) (C'.pi (k' + 1) hk₁') (TermGroup C' γ' hk₁)}
    {L : ℕ} [NeZero L] [∀ c, NeZero (γ c).length] (hL : Odd L)
    (hγ : ∀ c, (γ' c).length = (γ c).length * L)
    (hM : M'.occupiedBonds = CyclicArc.refinePlaces L hγ X M.occupiedBonds) :
    M'.loopArcChoices (CyclicArc.refineCrossings L hγ X) =
      (M.loopArcChoices X).image (CyclicArc.refineLoopArc L hγ X) := by
  rw [loopArcChoices, hM, CyclicArc.loopHullChoices_refinePlaces hγ hL, loopArcChoices]

end Choices

end MarkedConstituent

end CoreLean.WilsonLoop
