module

public import CoreLean.WilsonLoop.Sanity.Square
public import CoreLean.WilsonLoop.Proof.Corners

/-!
# The segments of a loop whose corners lie in a coarse lattice

This file proves the first assertion of [WL] `lem:separation`(i) for the loops of
`CoreLean.WilsonLoop.Loop`: if all corners of a loop lie in `x_* + a ℤ⁴`, then every segment has
a number of bonds which is a positive multiple of `a`.  The corners are read on the lift of the
loop to `ℤ⁴` (`CoreLean.WilsonLoop.Loop.liftSite`).

## Main results

* `CoreLean.WilsonLoop.Loop.orientAt_eq_of_forall_not_isCornerAt`,
  `CoreLean.WilsonLoop.Loop.liftSite_eq_of_forall_not_isCornerAt`: a run of bonds without corner
  has one orientation and is straight.
* `CoreLean.WilsonLoop.Loop.IsSegment.orientAt_eq`: the bonds of a segment have one orientation.
* `CoreLean.WilsonLoop.Loop.IsSegment.liftSite_eq`: a segment is straight.
* `CoreLean.WilsonLoop.Loop.IsSegment.dvd_sub`, `CoreLean.WilsonLoop.Loop.IsSegment.le_sub`:
  the number of bonds of a segment is a positive multiple of `a`, hence at least `a`.
* `CoreLean.WilsonLoop.Loop.segmentLengths_nonempty`: a loop has a segment.
* `CoreLean.WilsonLoop.Loop.shortestSegment_pos`: `s(C) ≥ 1`.
* `CoreLean.WilsonLoop.Loop.le_shortestSegment`: `s(C) ≥ a`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The displacement of an orientation vanishes in the other directions. -/
theorem orientVec_apply_ne (o : Fin 4 × Bool) {μ : Fin 4} (h : μ ≠ o.1) : orientVec o μ = 0 := by
  unfold orientVec
  cases o.2 <;> simp [h]

namespace Loop

attribute [simp] orientAt_add_perimeter orientAt_mod_perimeter point_natCast

variable {C : Loop n} {i j : ℕ}

/-! ### Corners and segments: the parts of the definitions -/

/-- A corner has an index `i ≥ 1`. -/
theorem IsCornerAt.one_le (h : C.IsCornerAt i) : 1 ≤ i := h.1

/-- At a corner the incoming and the outgoing orientation differ. -/
theorem IsCornerAt.orientAt_ne (h : C.IsCornerAt i) : C.orientAt (i - 1) ≠ C.orientAt i := h.2

/-- The lifted site `x̃_{i+1}` lies over a corner if and only if the orientations of the bonds
`i` and `i + 1` differ. -/
theorem isCornerAt_succ_iff : C.IsCornerAt (i + 1) ↔ C.orientAt i ≠ C.orientAt (i + 1) := by
  simp [IsCornerAt]

/-- Whether a lifted site lies over a corner is decidable. -/
instance decidablePredIsCornerAt (C : Loop n) : DecidablePred C.IsCornerAt := fun i ↦
  inferInstanceAs (Decidable (1 ≤ i ∧ C.orientAt (i - 1) ≠ C.orientAt i))

/-- A segment has at least one bond. -/
theorem IsSegment.lt (h : C.IsSegment i j) : i < j := h.1

/-- A segment begins at a corner. -/
theorem IsSegment.isCornerAt_left (h : C.IsSegment i j) : C.IsCornerAt i := h.2.1

/-- A segment ends at a corner. -/
theorem IsSegment.isCornerAt_right (h : C.IsSegment i j) : C.IsCornerAt j := h.2.2.1

/-- A segment has no corner in its interior. -/
theorem IsSegment.not_isCornerAt (h : C.IsSegment i j) {m : ℕ} (him : i < m) (hmj : m < j) :
    ¬ C.IsCornerAt m := h.2.2.2 m him hmj

/-- A segment begins at an index `i ≥ 1`. -/
theorem IsSegment.one_le (h : C.IsSegment i j) : 1 ≤ i := h.isCornerAt_left.one_le

/-- **A run of bonds without corner has one orientation**: if no lifted site `x̃_l`,
`i < l < j`, lies over a corner, the bonds `i, …, j - 1` have the orientation of the bond `i`. -/
theorem orientAt_eq_of_forall_not_isCornerAt (h : ∀ l, i < l → l < j → ¬ C.IsCornerAt l)
    {m : ℕ} (him : i ≤ m) (hmj : m < j) : C.orientAt m = C.orientAt i := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    have heq : C.orientAt m = C.orientAt (m + 1) := by
      by_contra hne
      exact h (m + 1) (Nat.lt_succ_of_le him) hmj ⟨Nat.succ_le_succ (Nat.zero_le m), by simpa⟩
    rw [← heq]
    exact ih (Nat.lt_of_succ_lt hmj)

/-- **A run of bonds without corner is straight**: if no lifted site `x̃_l`, `i < l < j`, lies
over a corner, then `x̃_m`, `i ≤ m ≤ j`, is `x̃_i` displaced by `m - i` times the orientation of
the bond `i`. -/
theorem liftSite_eq_of_forall_not_isCornerAt (h : ∀ l, i < l → l < j → ¬ C.IsCornerAt l)
    {m : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    C.liftSite m = C.liftSite i + ((m - i : ℕ) : ℤ) • orientVec (C.orientAt i) := by
  induction m, him using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    rw [C.liftSite_succ, ih (Nat.le_of_succ_le hmj),
      orientAt_eq_of_forall_not_isCornerAt h him hmj, Nat.succ_sub him, Nat.cast_succ, add_smul,
      one_smul, add_assoc]

/-- The bonds of a segment have the orientation of its first bond. -/
theorem IsSegment.orientAt_eq (h : C.IsSegment i j) {m : ℕ} (him : i ≤ m) (hmj : m < j) :
    C.orientAt m = C.orientAt i :=
  orientAt_eq_of_forall_not_isCornerAt (fun _ ↦ h.not_isCornerAt) him hmj

/-- A segment is straight: the lifted site `x̃_m` of a segment from `x̃_i` to `x̃_j` is `x̃_i`
displaced by `m - i` times the orientation of the segment. -/
theorem IsSegment.liftSite_eq (h : C.IsSegment i j) {m : ℕ} (him : i ≤ m) (hmj : m ≤ j) :
    C.liftSite m = C.liftSite i + ((m - i : ℕ) : ℤ) • orientVec (C.orientAt i) :=
  liftSite_eq_of_forall_not_isCornerAt (fun _ ↦ h.not_isCornerAt) him hmj

/-- The displacement of an orientation in its own direction is `±1`. -/
theorem orientVec_apply_self (o : Fin 4 × Bool) :
    orientVec o o.1 = 1 ∨ orientVec o o.1 = -1 := by
  unfold orientVec
  cases o.2 <;> simp

/-- **[WL] `lem:separation`(i), first assertion**: if all corners of a loop lie in
`x_* + a ℤ⁴`, then the number of bonds of every segment is a multiple of `a`. -/
theorem IsSegment.dvd_sub (h : C.IsSegment i j) (a : ℕ) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) :
    a ∣ j - i := by
  have hi := hcorner i h.isCornerAt_left (C.orientAt i).1
  have hj := hcorner j h.isCornerAt_right (C.orientAt i).1
  have hlift := congrFun (h.liftSite_eq h.lt.le le_rfl) (C.orientAt i).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlift
  have hdvd : (a : ℤ) ∣ ((j - i : ℕ) : ℤ) * orientVec (C.orientAt i) (C.orientAt i).1 := by
    have := _root_.dvd_sub hj hi
    rwa [show C.liftSite j (C.orientAt i).1 - xs (C.orientAt i).1 -
        (C.liftSite i (C.orientAt i).1 - xs (C.orientAt i).1) =
        ((j - i : ℕ) : ℤ) * orientVec (C.orientAt i) (C.orientAt i).1 by rw [hlift]; ring] at this
  rcases orientVec_apply_self (C.orientAt i) with h1 | h1
  · rw [h1, mul_one] at hdvd
    exact Int.natCast_dvd_natCast.1 hdvd
  · rw [h1, mul_neg, mul_one, dvd_neg] at hdvd
    exact Int.natCast_dvd_natCast.1 hdvd

/-- If all corners of a loop lie in `x_* + a ℤ⁴`, then every segment has at least `a` bonds
([WL] `lem:separation`(i): `s(C) ≥ a`, for a loop with corners). -/
theorem IsSegment.le_sub (h : C.IsSegment i j) (a : ℕ) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) :
    a ≤ j - i :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt h.lt) (h.dvd_sub a xs hcorner)

/-- The corners are periodic in the index, the period being the perimeter. -/
theorem IsCornerAt.add_perimeter (h : C.IsCornerAt i) : C.IsCornerAt (i + C.perimeter) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.trans (Nat.le_add_right _ _), ?_⟩
  have e : i + C.perimeter - 1 = (i - 1) + C.perimeter := by omega
  rwa [e, C.orientAt_add_perimeter, C.orientAt_add_perimeter]

/-- A corner is followed by a segment. -/
theorem IsCornerAt.exists_isSegment (h : C.IsCornerAt i) : ∃ j, C.IsSegment i j := by
  classical
  have hex : ∃ j, i < j ∧ C.IsCornerAt j :=
    ⟨i + C.perimeter, Nat.lt_add_of_pos_right (lt_of_lt_of_le (by norm_num) C.three_le),
      h.add_perimeter⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, h, (Nat.find_spec hex).2, fun m him hmj hm ↦ ?_⟩
  exact Nat.find_min hex hmj ⟨him, hm⟩

/-- A loop has a segment in the sense of `Loop.segmentLengths`. -/
theorem segmentLengths_nonempty (C : Loop n) : C.segmentLengths.Nonempty := by
  by_cases h : ∃ i, C.IsCornerAt i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := hi.exists_isSegment
    exact ⟨j - i, Or.inl ⟨i, j, hj, rfl⟩⟩
  · exact ⟨C.perimeter, Or.inr ⟨h, rfl⟩⟩

/-- The number of bonds of a segment is positive. -/
theorem pos_of_mem_segmentLengths (C : Loop n) {l : ℕ} (hl : l ∈ C.segmentLengths) : 0 < l := by
  rcases hl with ⟨i, j, hseg, rfl⟩ | ⟨-, rfl⟩
  · exact Nat.sub_pos_of_lt hseg.lt
  · exact C.perimeter_pos

/-- The shortest segment is a segment: `s(C)` is the number of bonds of one. -/
theorem shortestSegment_mem (C : Loop n) : C.shortestSegment ∈ C.segmentLengths :=
  Nat.sInf_mem C.segmentLengths_nonempty

/-- The shortest segment is at most every segment. -/
theorem shortestSegment_le (C : Loop n) {l : ℕ} (hl : l ∈ C.segmentLengths) :
    C.shortestSegment ≤ l :=
  Nat.sInf_le hl

/-- The shortest segment has at least one bond: `s(C) ≥ 1`. -/
theorem shortestSegment_pos (C : Loop n) : 0 < C.shortestSegment :=
  C.pos_of_mem_segmentLengths C.shortestSegment_mem

/-- **[WL] `lem:separation`(i)**, `s(C) ≥ a`: if all corners of a loop lie in `x_* + a ℤ⁴`, then
its shortest segment has at least `a` bonds.  For a loop without corners, which is a closed line
around the torus and its own single segment, the bound is the hypothesis `a ≤ P(C)`. -/
theorem le_shortestSegment (C : Loop n) (a : ℕ) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hline : (∃ i, C.IsCornerAt i) ∨ a ≤ C.perimeter) : a ≤ C.shortestSegment := by
  refine le_csInf C.segmentLengths_nonempty fun l hl ↦ ?_
  rcases hl with ⟨i, j, hseg, rfl⟩ | ⟨hno, rfl⟩
  · exact hseg.le_sub a xs hcorner
  · exact hline.resolve_left hno

end Loop

end WilsonLoop

end CoreLean
