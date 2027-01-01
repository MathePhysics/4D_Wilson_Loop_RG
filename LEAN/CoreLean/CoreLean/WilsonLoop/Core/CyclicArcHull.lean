module

public import CoreLean.WilsonLoop.Core.Filling
public import CoreLean.WilsonLoop.Core.FamilyPlaces
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.FinEquiv

/-!
# The shortest arc around a set of positions, and the arcs between two arcs

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:groups-of-step` and the
paragraph before it) gives a marked polymer whose groups occupy positions of one loop `C_i` one
piece, the arc `I_i(M)` "obtained by removing the longest maximal run of bonds which are not in
these arc sets", and adds between the pieces of two tied constituents on one loop "the shorter of
the two arcs of `C_i` between these pieces".  This file defines both on a cyclic sequence of `P`
positions (`CoreLean.WilsonLoop.CyclicArc`), and on the places `(c, p)` of several sequences.

## Main definitions

* `CyclicArc.hull S`: the shortest arc around a set `S` of positions, at equal lengths the one
  with the least start: the arc of `ZMod P` given by `Cubes.arcLen` and `Cubes.arcStart` (the sides
  of the hull of a set of cubes, `Core/Filling.lean`), read in `Fin P`.  For nonempty `S` it is the
  complement of a longest gap of `S`.
* `CyclicArc.tail a`, `CyclicArc.dropLast a`: the arc without its first, resp. last, position.
* `CyclicArc.gapAfter a b`: the positions after the end of `a` and before the start of `b`.
* `CyclicArc.shorterGap a b`: the shorter of `gapAfter a b` and `gapAfter b a`, at equal lengths
  the one with the least start.
* `CyclicArc.loopHull S`: for a set of places which lies on one sequence `c`, the arc
  `⟨c, hull⟩`; `CyclicArc.hullPlaces S`: its places, or `S` itself if `S` does not lie on one
  sequence.
* `CyclicArc.arcGap I J`: for two disjoint arcs of one sequence, the places of their shorter gap;
  `∅` otherwise.
* `InsertionGroup.loopArc W`: the interval of a group which lies on one loop.

## Main statements

* `CyclicArc.mem_positions_iff_val_sub_lt`: a position lies in an arc iff its offset from the start
  is less than the length; `CyclicArc.mem_positions_iff_finEquiv_mem_arc`: the positions of an arc
  are those of the arc `Cubes.arc` of `ZMod P` with the same start and length.
* `CyclicArc.positions_tail`, `CyclicArc.positions_dropLast`.
* `CyclicArc.subset_positions_hull`, `CyclicArc.start_hull_mem`,
  `CyclicArc.pos_pred_len_hull_mem`, `CyclicArc.len_hull_le`: the hull contains `S`, begins and ends
  at positions of `S`, and is a shortest arc containing `S` ([WL] `lem:arcs-around-set`(ii): "the
  unique shortest arc which contains `S`").
* `CyclicArc.start_gapAfter`, `CyclicArc.pos_len_gapAfter`: the gap begins right after the end of
  `a` and ends right before the start of `b` ([WL] `lem:group-covering`(ii): the added arc "begins
  at an end of `p`, ends at an end of `p'`").
* `CyclicArc.disjoint_positions_iff`, `CyclicArc.len_gapAfter_add_len`: two nonempty arcs are
  disjoint iff, read from the start of the one, the other begins after its end and ends within one
  turn; the gap is then the offset of the starts less the length of the first arc.
* `CyclicArc.shorterGap_comm`, `CyclicArc.arcGap_comm`: the added arc does not depend on the order
  of the pair.
* `CyclicArc.len_shorterGap_lt`, `CyclicArc.card_arcGap_lt`: the added arc is shorter than the
  cyclic distance between any position of the one arc and any position of the other (the
  combinatorial step of [WL] `lem:group-covering`(ii): "the shorter of the two arcs of `C_i`
  between `x` and `x'` … Its part between these two ends is one of the two arcs between the
  pieces, and the shorter of the two … is not longer").

## Implementation notes

* **One shortest arc.**  The hull is not a second definition of the shortest arc around a set of
  a circle: it is `Cubes.arcLen` and `Cubes.arcStart` on `ZMod P`, transported by
  `ZMod.finEquiv`.  That it begins and ends at positions of `S` follows from minimality: otherwise
  `tail` or `dropLast` would be a shorter arc containing `S`.  The arcs of `ZMod P` live in
  `Core/Filling.lean` (with the boxes of cubes); moving them into a file of their own, imported by
  both, is left for a change of that file, which nearly every module of the folder imports.
* **Ties are broken by the least start.**  [WL] breaks ties at equal lengths by the ends supplied
  by a cube boundary and gives the remaining choices equal weights of sum one, kept in the index
  of the term.  Here both choices are deterministic: the least start among the arcs of least
  length.  The choice depends only on the two arcs (`shorterGap`), resp. on the places occupied
  by a marked polymer (`hull`): it is local to the pair or the polymer, so the groups of a union
  of compatible groups are those groups, which is what [WL] `prop:regrouping` uses; and a weight
  `1` on one choice has sum one, which is all that the regrouping uses of the weights.  No lattice
  symmetry of the grouping is used (the symmetries of the flat values, [WL] `lem:flat-values`, are
  proved on the densities).  The comparison of two runs does use the cube-boundary preference
  (Supplement `lem:matched-intervals`): the arcs of least start need not correspond in the two runs.
  The choices of [WL] with all remaining ties are `CyclicArc.hullArcs` and `CyclicArc.addedGaps`
  (`Proof/GapChoices.lean`), and they correspond (`Proof/MatchedGapChoices.lean`).
* Positions are `Fin P`, and `x - s` is the subtraction of `Fin P`, modulo `P`.

## References

* [WL] `def:groups-of-step` and the paragraph before it, `lem:arcs-around-set`,
  `lem:group-covering`(i)–(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace CyclicArc

-- The offsets of the positions are computed in the ring `Fin P`, with the cast `ℕ → Fin P`.
open Fin.NatCast Fin.CommRing

variable {P : ℕ}

/-! ### Offsets -/

section Offsets

variable (a : CyclicArc P)

/-- The `i`-th position of an arc is its start moved by `i`. -/
theorem pos_eq_add [NeZero P] (i : ℕ) : a.pos i = a.start + (i : Fin P) := by
  ext
  simp [pos, Fin.val_add]

/-- The position `x` is the position of the arc at its offset from the start. -/
theorem pos_val_sub_start (x : Fin P) : a.pos ((x - a.start : Fin P) : ℕ) = x := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [pos_eq_add, Fin.cast_val_eq_self, add_sub_cancel]

variable {a}

/-- **A position lies in an arc iff its offset from the start is less than the length.** -/
theorem mem_positions_iff_val_sub_lt {x : Fin P} :
    x ∈ a.positions ↔ ((x - a.start : Fin P) : ℕ) < a.len := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  rw [mem_positions]
  refine ⟨?_, fun h ↦ ⟨_, h, a.pos_val_sub_start x⟩⟩
  rintro ⟨i, hi, rfl⟩
  rwa [pos_eq_add, add_sub_cancel_left, Fin.val_natCast,
    Nat.mod_eq_of_lt (hi.trans_le a.len_le)]

/-- An arc with a position has positive length. -/
theorem len_pos_of_mem {x : Fin P} (hx : x ∈ a.positions) : 0 < a.len :=
  (Nat.zero_le _).trans_lt (mem_positions_iff_val_sub_lt.1 hx)

end Offsets

/-! ### The first and the last position removed -/

section TailDropLast

variable (a : CyclicArc P)

/-- **The arc with its first position removed**: from the second position, one shorter. -/
def tail : CyclicArc P where
  start := a.pos 1
  len := a.len - 1
  len_le := (Nat.sub_le _ _).trans a.len_le

/-- **The arc with its last position removed**: from the same start, one shorter. -/
def dropLast : CyclicArc P where
  start := a.start
  len := a.len - 1
  len_le := (Nat.sub_le _ _).trans a.len_le

@[simp]
theorem len_tail : a.tail.len = a.len - 1 :=
  rfl

@[simp]
theorem len_dropLast : a.dropLast.len = a.len - 1 :=
  rfl

/-- The `i`-th position of the tail is the `(i + 1)`-th position of the arc. -/
theorem pos_tail (i : ℕ) : a.tail.pos i = a.pos (i + 1) := by
  ext
  simp only [tail, pos]
  rw [Nat.mod_add_mod, add_assoc, add_comm 1 i]

@[simp]
theorem pos_dropLast (i : ℕ) : a.dropLast.pos i = a.pos i :=
  rfl

/-- **The positions of the tail are those of the arc but the start.** -/
theorem positions_tail : a.tail.positions = a.positions.erase a.start := by
  ext x
  simp only [mem_positions, mem_erase, len_tail, pos_tail]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨fun h ↦ ?_, i + 1, by omega, rfl⟩
    have := injOn_pos (a := a) (mem_range.2 (show i + 1 < a.len by omega))
      (mem_range.2 (show 0 < a.len by omega)) (h.trans a.pos_zero.symm)
    omega
  · rintro ⟨hx, i, hi, rfl⟩
    obtain _ | i := i
    · exact absurd a.pos_zero hx
    · exact ⟨i, by omega, rfl⟩

/-- **The positions of the arc with its last position removed** are those of the arc but the
last one. -/
theorem positions_dropLast : a.dropLast.positions = a.positions.erase (a.pos (a.len - 1)) := by
  ext x
  simp only [mem_positions, mem_erase, len_dropLast, pos_dropLast]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨fun h ↦ ?_, i, by omega, rfl⟩
    have := injOn_pos (a := a) (mem_range.2 (show i < a.len by omega))
      (mem_range.2 (show a.len - 1 < a.len by omega)) h
    omega
  · rintro ⟨hx, i, hi, rfl⟩
    exact ⟨i, by grind, rfl⟩

end TailDropLast

/-! ### The shortest arc around a set -/

section Hull

variable [NeZero P]

/-- **The positions of an arc are those of the arc of `ZMod P` with the same start and length**
(`Cubes.arc`), through `ZMod.finEquiv`. -/
theorem mem_positions_iff_finEquiv_mem_arc {a : CyclicArc P} {x : Fin P} :
    x ∈ a.positions ↔ ZMod.finEquiv P x ∈ Cubes.arc (ZMod.finEquiv P a.start) a.len := by
  rw [mem_positions_iff_val_sub_lt, Cubes.mem_arc, ← map_sub, ZMod.val_finEquiv]

variable (S : Finset (Fin P))

/-- **The shortest arc around a set of positions** ([WL] the arc `I_i(M)` of a marked polymer, and
`I(S)` of `lem:arcs-around-set`(ii)): the shortest arc of `ZMod P` which contains `S`, with the
least start among the shortest ones (`Cubes.arcLen`, `Cubes.arcStart`, the arcs of the hull of a
set of cubes), read in `Fin P`.  For nonempty `S` it begins and ends at positions of `S`
(`start_hull_mem`, `pos_pred_len_hull_mem`): it is the complement of a longest run of positions
not in `S`.  For the choices of [WL] among several longest runs, by the ends supplied by a cube
boundary, see `CyclicArc.hullArcs` (`Proof/GapChoices.lean`). -/
def hull : CyclicArc P where
  start := (ZMod.finEquiv P).symm (Cubes.arcStart (S.map (ZMod.finEquiv P).toEquiv.toEmbedding))
  len := Cubes.arcLen (S.map (ZMod.finEquiv P).toEquiv.toEmbedding)
  len_le := Cubes.arcLen_le (a := 0) (by rw [Cubes.arc_full]; exact subset_univ _)

@[simp]
theorem len_hull : (hull S).len = Cubes.arcLen (S.map (ZMod.finEquiv P).toEquiv.toEmbedding) :=
  rfl

/-- The start of the hull is that of the hull of the residues. -/
@[simp]
theorem finEquiv_start_hull :
    ZMod.finEquiv P (hull S).start = Cubes.arcStart (S.map (ZMod.finEquiv P).toEquiv.toEmbedding) :=
  RingEquiv.apply_symm_apply _ _

/-- **The hull contains `S`.** -/
theorem subset_positions_hull : S ⊆ (hull S).positions := fun x hx ↦
  mem_positions_iff_finEquiv_mem_arc.2 <| by
    rw [finEquiv_start_hull]
    exact Cubes.subset_arc_arcStart _ (mem_map_of_mem _ hx)

variable {S}

/-- **The hull is a shortest arc containing `S`** ([WL] `lem:arcs-around-set`(ii)): an arc which
contains `S` has at least as many positions. -/
theorem len_hull_le {a : CyclicArc P} (hSa : S ⊆ a.positions) : (hull S).len ≤ a.len :=
  Cubes.arcLen_le (a := ZMod.finEquiv P a.start) fun z hz ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hz
    exact mem_positions_iff_finEquiv_mem_arc.1 (hSa hx)

theorem len_hull_pos (hS : S.Nonempty) : 0 < (hull S).len :=
  len_pos_of_mem (subset_positions_hull S hS.choose_spec)

/-- **The hull of a nonempty set begins at a position of the set**: otherwise its tail would be a
shorter arc containing the set. -/
theorem start_hull_mem (hS : S.Nonempty) : (hull S).start ∈ S := by
  by_contra h
  have hle := len_hull_le (a := (hull S).tail) fun x hx ↦ by
    rw [positions_tail]
    exact mem_erase.2 ⟨fun e ↦ h (e ▸ hx), subset_positions_hull S hx⟩
  have := len_hull_pos hS
  rw [len_tail] at hle
  omega

/-- **The hull of a nonempty set ends at a position of the set**: otherwise the hull with its last
position removed would be a shorter arc containing the set. -/
theorem pos_pred_len_hull_mem (hS : S.Nonempty) : (hull S).pos ((hull S).len - 1) ∈ S := by
  by_contra h
  have hle := len_hull_le (a := (hull S).dropLast) fun x hx ↦ by
    rw [positions_dropLast]
    exact mem_erase.2 ⟨fun e ↦ h (e ▸ hx), subset_positions_hull S hx⟩
  have := len_hull_pos hS
  rw [len_dropLast] at hle
  omega

end Hull

/-! ### The arcs between two arcs -/

section Gaps

variable (a b : CyclicArc P)

/-- **The gap from `a` to `b`**: the positions after the end of `a` and before the start of `b`,
read forward. -/
def gapAfter : CyclicArc P where
  start := a.pos a.len
  len := ((b.start - a.pos a.len : Fin P) : ℕ)
  len_le := (Fin.is_lt _).le

@[simp]
theorem start_gapAfter : (gapAfter a b).start = a.pos a.len :=
  rfl

@[simp]
theorem len_gapAfter : (gapAfter a b).len = ((b.start - a.pos a.len : Fin P) : ℕ) :=
  rfl

/-- **The gap from `a` to `b` ends right before the start of `b`.** -/
theorem pos_len_gapAfter : (gapAfter a b).pos (gapAfter a b).len = b.start :=
  pos_val_sub_start (gapAfter a b) b.start

/-- **The shorter gap between two arcs** ([WL] `def:groups-of-step`, "the shorter of the two arcs
of `C_i` between these pieces"): the shorter of `gapAfter a b` and `gapAfter b a`, at equal lengths
the one with the least start.  For the choices of [WL] at equal lengths, by the ends supplied by a
cube boundary, see `CyclicArc.addedGaps` (`Proof/GapChoices.lean`). -/
def shorterGap : CyclicArc P :=
  if toLex ((gapAfter a b).len, (gapAfter a b).start) ≤
      toLex ((gapAfter b a).len, (gapAfter b a).start) then
    gapAfter a b
  else gapAfter b a

theorem shorterGap_eq_or : shorterGap a b = gapAfter a b ∨ shorterGap a b = gapAfter b a := by
  unfold shorterGap
  split_ifs <;> simp

/-- **The shorter gap does not depend on the order of the two arcs.** -/
theorem shorterGap_comm : shorterGap a b = shorterGap b a := by
  unfold shorterGap
  split_ifs with h₁ h₂ h₂
  · obtain ⟨hl, hs⟩ := Prod.ext_iff.1 (toLex.injective (le_antisymm h₁ h₂))
    cases hab : gapAfter a b
    cases hba : gapAfter b a
    simp_all
  · rfl
  · rfl
  · exact absurd (le_total _ _) (by tauto)

/-- The shorter gap has the length of the shorter of the two gaps. -/
theorem len_shorterGap :
    (shorterGap a b).len = min (gapAfter a b).len (gapAfter b a).len := by
  unfold shorterGap
  split_ifs with h
  · exact (min_eq_left (Prod.Lex.le_iff.1 h |>.elim le_of_lt fun h ↦ h.1.le)).symm
  · refine (min_eq_right ?_).symm
    rw [not_le] at h
    exact Prod.Lex.lt_iff.1 h |>.elim le_of_lt fun h ↦ h.1.le

variable {a b}

/-- **Two nonempty arcs are disjoint iff, read from the start of `a`, the arc `b` begins after the
end of `a` and ends within one turn.** -/
theorem disjoint_positions_iff (ha : 0 < a.len) (hb : 0 < b.len) :
    Disjoint a.positions b.positions ↔
      a.len ≤ ((b.start - a.start : Fin P) : ℕ) ∧
        ((b.start - a.start : Fin P) : ℕ) + b.len ≤ P := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  constructor
  · intro h
    have h₁ : a.len ≤ ((b.start - a.start : Fin P) : ℕ) := not_lt.1 fun hlt ↦
      disjoint_left.1 h (mem_positions_iff_val_sub_lt.2 hlt) (start_mem_positions hb)
    have h₂ : b.len ≤ ((a.start - b.start : Fin P) : ℕ) := not_lt.1 fun hlt ↦
      disjoint_left.1 h (start_mem_positions ha) (mem_positions_iff_val_sub_lt.2 hlt)
    have hrev : ((a.start - b.start : Fin P) : ℕ) = P - ((b.start - a.start : Fin P) : ℕ) := by
      rw [← neg_sub b.start a.start, Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨h₁, h₂⟩
    refine disjoint_left.2 fun x hxa hxb ↦ ?_
    rw [mem_positions_iff_val_sub_lt] at hxa hxb
    rw [← sub_add_sub_cancel x b.start a.start, Fin.val_add, Nat.mod_eq_of_lt (by omega)] at hxa
    omega

/-- **The gap from `a` to `b` is the offset of the start of `b` less the length of `a`**, if `b`
begins after the end of `a`. -/
theorem len_gapAfter_add_len (h : a.len ≤ ((b.start - a.start : Fin P) : ℕ)) :
    (gapAfter a b).len + a.len = ((b.start - a.start : Fin P) : ℕ) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  have hlen : ((a.len : Fin P) : ℕ) = a.len := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (h.trans_lt (Fin.is_lt _))]
  rw [len_gapAfter, pos_eq_add, sub_add_eq_sub_sub,
    (Fin.coe_sub_iff_le).2 (Fin.le_iff_val_le_val.2 (hlen.trans_le h)), hlen, Nat.sub_add_cancel h]

/-- **The gap from `a` to `b` is shorter than the forward distance from any position of `a` to
any position of `b`**, for disjoint arcs: going forward from `u ∈ a` to `v ∈ b` one runs through
the rest of `a`, the whole gap, and the beginning of `b`. -/
theorem len_gapAfter_lt_val_sub (hab : Disjoint a.positions b.positions) {u v : Fin P}
    (hu : u ∈ a.positions) (hv : v ∈ b.positions) :
    (gapAfter a b).len < ((v - u : Fin P) : ℕ) := by
  have : NeZero P := ⟨a.start.pos.ne'⟩
  obtain ⟨h₁, h₂⟩ := (disjoint_positions_iff (len_pos_of_mem hu) (len_pos_of_mem hv)).1 hab
  have hgap := len_gapAfter_add_len h₁
  rw [mem_positions_iff_val_sub_lt] at hu hv
  have hva : ((v - a.start : Fin P) : ℕ) =
      ((v - b.start : Fin P) : ℕ) + ((b.start - a.start : Fin P) : ℕ) := by
    rw [← sub_add_sub_cancel v b.start a.start, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  rw [← sub_sub_sub_cancel_right v u a.start,
    (Fin.coe_sub_iff_le).2 (Fin.le_iff_val_le_val.2 (by omega)), hva]
  omega

/-- **The shorter gap between two disjoint arcs is shorter than the cyclic distance between any
position of the one and any position of the other**, in either direction (the combinatorial step
of [WL] `lem:group-covering`(ii)). -/
theorem len_shorterGap_lt (hab : Disjoint a.positions b.positions) {u v : Fin P}
    (hu : u ∈ a.positions) (hv : v ∈ b.positions) :
    (shorterGap a b).len < min ((v - u : Fin P) : ℕ) ((u - v : Fin P) : ℕ) := by
  rw [len_shorterGap]
  exact lt_min ((min_le_left _ _).trans_lt (len_gapAfter_lt_val_sub hab hu hv))
    ((min_le_right _ _).trans_lt (len_gapAfter_lt_val_sub hab.symm hv hu))

end Gaps

/-! ### Arcs on several sequences -/

section Places

variable {κ : Type*} {P : κ → ℕ}

section LoopHull

open Classical in
/-- **The arc of a set of places on one sequence** ([WL] the arc `I_i(M)`): if the set is
nonempty and lies on one sequence `c`, the shortest arc of `c` around it (`CyclicArc.hull`);
otherwise `none`. -/
def loopHull (S : Set (Σ c, Fin (P c))) : Option (Σ c, CyclicArc (P c)) :=
  if h : ∃ c, (∃ i, ⟨c, i⟩ ∈ S) ∧ ∀ p ∈ S, p.1 = c then
    haveI : NeZero (P h.choose) := ⟨h.choose_spec.1.choose.pos.ne'⟩
    some ⟨h.choose, hull (univ.filter fun i ↦ ⟨h.choose, i⟩ ∈ S)⟩
  else none

variable {S : Set (Σ c, Fin (P c))} {I : Σ c, CyclicArc (P c)}

theorem isSome_loopHull_iff :
    (loopHull S).isSome ↔ ∃ c, (∃ i, ⟨c, i⟩ ∈ S) ∧ ∀ p ∈ S, p.1 = c := by
  unfold loopHull
  split_ifs with h <;> simp [h]

open Classical in
/-- **The arc of a set on one sequence is the hull of its positions there**: `S` lies on the
sequence of the arc, and has a position there. -/
theorem fst_eq_and_eq_hull_of_loopHull_eq_some (h : loopHull S = some I) :
    (∀ p ∈ S, p.1 = I.1) ∧ ∃ _ : NeZero (P I.1),
      (univ.filter fun i ↦ (⟨I.1, i⟩ : Σ c, Fin (P c)) ∈ S).Nonempty ∧
        I.2 = hull (univ.filter fun i ↦ (⟨I.1, i⟩ : Σ c, Fin (P c)) ∈ S) := by
  unfold loopHull at h
  split_ifs at h with hc
  obtain rfl := Option.some_injective _ h
  obtain ⟨i, hi⟩ := hc.choose_spec.1
  exact ⟨hc.choose_spec.2, _, ⟨i, by simpa using hi⟩, rfl⟩

/-- **A set on one sequence lies in its arc.** -/
theorem subset_places_of_loopHull_eq_some (h : loopHull S = some I) : S ⊆ CyclicArc.places I := by
  rcases I with ⟨c, a⟩
  obtain ⟨hfst, _, -, hI⟩ := fst_eq_and_eq_hull_of_loopHull_eq_some h
  dsimp only at hfst hI
  rw [hI]
  rintro ⟨c', i⟩ hp
  obtain rfl : c' = c := hfst _ hp
  exact mem_places_mk.2 (subset_positions_hull _ (by simpa using hp))

/-- **The arc of a set on one sequence begins at a place of the set** ([WL]
`lem:group-covering`(i): "its piece `I_i(M)` begins and ends with such bonds"). -/
theorem start_mem_of_loopHull_eq_some (h : loopHull S = some I) :
    (⟨I.1, I.2.start⟩ : Σ c, Fin (P c)) ∈ S := by
  rcases I with ⟨c, a⟩
  obtain ⟨-, _, hS, hI⟩ := fst_eq_and_eq_hull_of_loopHull_eq_some h
  dsimp only at hS hI ⊢
  rw [hI]
  simpa using start_hull_mem hS

/-- **The arc of a set on one sequence ends at a place of the set** ([WL] `lem:group-covering`(i):
"its piece `I_i(M)` begins and ends with such bonds"). -/
theorem pos_pred_len_mem_of_loopHull_eq_some (h : loopHull S = some I) :
    (⟨I.1, I.2.pos (I.2.len - 1)⟩ : Σ c, Fin (P c)) ∈ S := by
  rcases I with ⟨c, a⟩
  obtain ⟨-, _, hS, hI⟩ := fst_eq_and_eq_hull_of_loopHull_eq_some h
  dsimp only at hS hI ⊢
  rw [hI]
  simpa using pos_pred_len_hull_mem hS

/-- **The arc of a set on one sequence is a shortest arc containing it.** -/
theorem len_le_of_loopHull_eq_some (h : loopHull S = some I) {a : CyclicArc (P I.1)}
    (hSa : S ⊆ CyclicArc.places ⟨I.1, a⟩) : I.2.len ≤ a.len := by
  obtain ⟨-, _, -, hI⟩ := fst_eq_and_eq_hull_of_loopHull_eq_some h
  rw [hI]
  exact len_hull_le fun i hi ↦ mem_places_mk.1 (hSa (by simpa using hi))

/-- **The pieces of a set of places** ([WL] `def:groups-of-step`, the pieces of a marked polymer):
its arc if it lies on one sequence (`loopHull`), the set itself otherwise. -/
def hullPlaces (S : Set (Σ c, Fin (P c))) : Set (Σ c, Fin (P c)) :=
  (loopHull S).elim S fun I ↦ ↑(CyclicArc.places I)

theorem hullPlaces_of_loopHull_eq_some (h : loopHull S = some I) :
    hullPlaces S = ↑(CyclicArc.places I) := by
  simp [hullPlaces, h]

theorem hullPlaces_of_loopHull_eq_none (h : loopHull S = none) : hullPlaces S = S := by
  simp [hullPlaces, h]

/-- **A set lies in its pieces.** -/
theorem subset_hullPlaces (S : Set (Σ c, Fin (P c))) : S ⊆ hullPlaces S := by
  cases h : loopHull S with
  | none => exact (hullPlaces_of_loopHull_eq_none h).symm.subset
  | some I => exact (hullPlaces_of_loopHull_eq_some h).symm ▸ subset_places_of_loopHull_eq_some h

end LoopHull

section ArcGap

variable [DecidableEq κ]

/-- **The arc added between two arcs** ([WL] `def:groups-of-step`): if both are arcs of one
sequence and disjoint, the places of their shorter gap (`CyclicArc.shorterGap`); `∅` if they lie
on different sequences, meet, or one of them is not an arc of one sequence (`none`, "no arc is
added for a tied pair one of whose members has pieces on several loops"). -/
def arcGap : Option (Σ c, CyclicArc (P c)) → Option (Σ c, CyclicArc (P c)) →
    Finset (Σ c, Fin (P c))
  | some ⟨c, a⟩, some ⟨c', b⟩ =>
    if h : c = c' then
      if Disjoint (h ▸ a).positions b.positions then places ⟨c', shorterGap (h ▸ a) b⟩ else ∅
    else ∅
  | _, _ => ∅

@[simp]
theorem arcGap_none_left (J : Option (Σ c, CyclicArc (P c))) : arcGap none J = ∅ :=
  rfl

@[simp]
theorem arcGap_none_right (I : Option (Σ c, CyclicArc (P c))) : arcGap I none = ∅ := by
  rcases I with _ | ⟨c, a⟩ <;> rfl

@[simp]
theorem arcGap_some_some {c : κ} (a b : CyclicArc (P c)) :
    arcGap (some ⟨c, a⟩) (some ⟨c, b⟩) =
      if Disjoint a.positions b.positions then places ⟨c, shorterGap a b⟩ else ∅ := by
  simp [arcGap]

theorem arcGap_of_ne {c c' : κ} (h : c ≠ c') (a : CyclicArc (P c)) (b : CyclicArc (P c')) :
    arcGap (some ⟨c, a⟩) (some ⟨c', b⟩) = ∅ := by
  simp [arcGap, h]

/-- **The added arc does not depend on the order of the pair.** -/
theorem arcGap_comm (I J : Option (Σ c, CyclicArc (P c))) : arcGap I J = arcGap J I := by
  rcases I with _ | ⟨c, a⟩ <;> rcases J with _ | ⟨c', b⟩
  · rfl
  · simp
  · simp
  · obtain rfl | h := eq_or_ne c c'
    · simp [shorterGap_comm a b, disjoint_comm]
    · rw [arcGap_of_ne h, arcGap_of_ne h.symm]

/-- **The added arc is a gap between the two arcs**: it is empty, or the arcs lie on one sequence,
are disjoint, and the added arc is the gap from the one to the other in one of the two orders
(so that it begins right after the end of the one and ends right before the start of the other,
`CyclicArc.start_gapAfter`, `CyclicArc.pos_len_gapAfter`). -/
theorem arcGap_eq_empty_or (I J : Option (Σ c, CyclicArc (P c))) :
    arcGap I J = ∅ ∨ ∃ c, ∃ a b : CyclicArc (P c), I = some ⟨c, a⟩ ∧ J = some ⟨c, b⟩ ∧
      Disjoint a.positions b.positions ∧
        (arcGap I J = places ⟨c, gapAfter a b⟩ ∨ arcGap I J = places ⟨c, gapAfter b a⟩) := by
  rcases I with _ | ⟨c, a⟩
  · simp
  rcases J with _ | ⟨c', b⟩
  · simp
  obtain rfl | h := eq_or_ne c c'
  · by_cases hab : Disjoint a.positions b.positions
    · refine Or.inr ⟨c, a, b, rfl, rfl, hab, ?_⟩
      simp only [arcGap_some_some, hab, ↓reduceIte]
      exact (shorterGap_eq_or a b).imp (congrArg fun x ↦ places ⟨c, x⟩)
        (congrArg fun x ↦ places ⟨c, x⟩)
    · simp [hab]
  · exact Or.inl (arcGap_of_ne h a b)

/-- **The added arc is shorter than the cyclic distance between any two distinct places of the two
arcs** (the combinatorial step of [WL] `lem:group-covering`(ii): with the chord–arc constant it
bounds the added arc by `Λ̄ (d(c) + d(c'))`). -/
theorem card_arcGap_lt {c : κ} {a b : CyclicArc (P c)} {u v : Fin (P c)} (hu : u ∈ a.positions)
    (hv : v ∈ b.positions) (huv : u ≠ v) :
    #(arcGap (some ⟨c, a⟩) (some ⟨c, b⟩)) <
      min ((v - u : Fin (P c)) : ℕ) ((u - v : Fin (P c)) : ℕ) := by
  have : NeZero (P c) := ⟨u.pos.ne'⟩
  rw [arcGap_some_some]
  split_ifs with hab
  · rw [card_places]
    exact len_shorterGap_lt hab hu hv
  · have h₁ : v - u ≠ 0 := sub_ne_zero.2 huv.symm
    have h₂ : u - v ≠ 0 := sub_ne_zero.2 huv
    simp only [card_empty, lt_min_iff]
    exact ⟨Nat.pos_of_ne_zero (Fin.val_ne_iff.2 h₁), Nat.pos_of_ne_zero (Fin.val_ne_iff.2 h₂)⟩

end ArcGap

end Places

end CyclicArc

/-! ### The arc of a group on one loop -/

namespace InsertionGroup

variable {n : ℕ} {g : CubeGrid n} {κ : Type*} {γ : κ → List (Bond n)}

open Classical in
/-- **The arc of a group which lies on one loop** ([WL] `sec:dressed-loops`(a): "a group whose
intervals lie on one loop has one interval"): its interval if it has exactly one, `none`
otherwise.  [WL] l.1791 says a constituent lies on a loop if all its pieces are arcs of that loop,
and that it then has a single piece "since a group which is not a cross group has one interval";
the two readings agree unless a cross group has two intervals on one loop, which is then treated
as not lying on a loop (no arc is added for it). -/
def loopArc (W : InsertionGroup g γ) : Option (Σ c, CyclicArc (γ c).length) :=
  if h : W.intervals.card = 1 then some (card_eq_one.1 h).choose else none

theorem loopArc_eq_some_iff {W : InsertionGroup g γ} {I : Σ c, CyclicArc (γ c).length} :
    W.loopArc = some I ↔ W.intervals = {I} := by
  unfold loopArc
  split_ifs with h
  · have hI := (card_eq_one.1 h).choose_spec
    refine ⟨fun h' ↦ Option.some_injective _ h' ▸ hI, fun h' ↦ ?_⟩
    exact congrArg some (singleton_injective (hI.symm.trans h'))
  · simp only [false_iff]
    rintro h'
    exact h (by rw [h', card_singleton])

/-- The places of a group with an arc are those of the arc. -/
theorem places_eq_of_loopArc_eq_some [DecidableEq κ] {W : InsertionGroup g γ}
    {I : Σ c, CyclicArc (γ c).length} (h : W.loopArc = some I) : W.places = CyclicArc.places I := by
  rw [places, loopArc_eq_some_iff.1 h, singleton_biUnion]

end InsertionGroup

end CoreLean.WilsonLoop
