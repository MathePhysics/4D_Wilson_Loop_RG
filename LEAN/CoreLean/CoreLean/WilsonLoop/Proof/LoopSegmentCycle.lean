module

public import Mathlib.Data.Nat.Nth
public import CoreLean.WilsonLoop.Proof.CornerCount
public import CoreLean.WilsonLoop.Proof.Separation

/-!
# The cycle of segments of a loop

A loop with corners is a cycle of segments, one for each corner: the segment which begins there.
This file numbers the corners of the lift of a loop in increasing order and reads off the cycle,
indexed by `ℤ / |𝒦(C)|`, with the lengths and the orientations of the segments. The list of the
bonds may begin inside a segment; the cycle begins at the first corner.

## Main definitions

* `Loop.cornerIndex`: the index of the `i`-th corner of the lift.
* `Loop.segmentStart`, `Loop.segmentLength`, `Loop.segmentOrient`: the first bond, the number of
  bonds and the orientation of the segments of the cycle.

## Main statements

* `Loop.isSegment_segmentStart`: the bonds of a member of the cycle form a segment.
* `Loop.cornerIndex_add_length_corners`: after `|𝒦(C)|` corners the lift has made one turn.
* `Loop.sum_range_perimeter_eq_sum_segments`: a sum over the bonds of a loop, by its segments.
* `Loop.count_orients_eq_sum_segmentLength`: `N_v(C)` is the sum of the lengths of the segments of
  orientation `v`.
* `Loop.corners_perm_segmentOrient`: the corners of the loop are the pairs of the orientations of
  consecutive segments, with multiplicities.

## Implementation notes

The definitions have their meaning for a loop with a corner, which the statements assume as
`[NeZero C.corners.length]`. For a loop without corner see
`Loop.count_orients_of_corners_eq_nil`.

## References

[WL] `sec:segments-corners`, `lem:corners`, `def:torus-lengths`, `thm:flat-part`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.Loop

variable {n : ℕ} (C : Loop n)

/-! ### Loops with and without corners -/

/-- The list of the corners is empty if and only if no site of the lift lies over a corner. -/
theorem corners_eq_nil_iff : C.corners = [] ↔ ¬ ∃ i, C.IsCornerAt i := by
  rw [← List.length_eq_zero_iff, C.length_corners, card_eq_zero, eq_empty_iff_forall_notMem]
  refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h i hi ↦ h ⟨i, (mem_cornerIndices.1 hi).2⟩⟩
  have hP := C.perimeter_pos
  have hlt := Nat.mod_lt (i - 1) hP
  refine h ((i - 1) % C.perimeter + 1) (mem_cornerIndices.2 ⟨hlt, ?_⟩)
  refine IsCornerAt.of_add_mul_perimeter (c := (i - 1) / C.perimeter) (by omega) ?_
  have hdiv := Nat.mod_add_div' (i - 1) C.perimeter
  have h1 := hi.one_le
  rwa [show (i - 1) % C.perimeter + 1 + (i - 1) / C.perimeter * C.perimeter = i by omega]

/-- The orientations of the bonds, by their indices. -/
theorem orients_eq_map_range : C.orients = (List.range C.perimeter).map C.orientAt := by
  have h := congrArg (List.map Prod.fst) C.zip_orients_rotate
  rwa [List.map_fst_zip (by simp), List.map_map] at h

/-- A loop without corner has one orientation, that of all its bonds
([WL] `sec:segments-corners`). -/
theorem count_orients_of_corners_eq_nil (h : C.corners = []) (v : Fin 4 × Bool) :
    C.orients.count v = if C.orientAt 0 = v then C.perimeter else 0 := by
  have hr : C.orients = List.replicate C.perimeter (C.orientAt 0) := by
    rw [C.orients_eq_map_range, List.eq_replicate_iff]
    refine ⟨by simp, fun w hw ↦ ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
    exact C.orientAt_of_no_corner (C.corners_eq_nil_iff.1 h) i
  rw [hr, List.count_replicate]
  simp

/-! ### The corners of the lift in increasing order -/

/-- The index `c_i` of the `i`-th corner, `i ≥ 0`, of the lift of a loop, in increasing order. It
has this meaning for a loop with a corner. -/
def cornerIndex (i : ℕ) : ℕ := Nat.nth C.IsCornerAt i

section Corner

variable [NeZero C.corners.length]

/-- A loop with a corner has infinitely many corners on its lift. -/
theorem infinite_isCornerAt : (Set.ofPred C.IsCornerAt).Infinite := by
  have h : ∃ i, C.IsCornerAt i := by
    by_contra h
    exact NeZero.ne C.corners.length (List.length_eq_zero_iff.2 (C.corners_eq_nil_iff.2 h))
  obtain ⟨i, hi⟩ := h
  refine Set.infinite_of_forall_exists_gt fun a ↦
    ⟨i + (a + 1) * C.perimeter, hi.add_mul_perimeter (a + 1), ?_⟩
  have : a + 1 ≤ (a + 1) * C.perimeter := Nat.le_mul_of_pos_right _ C.perimeter_pos
  omega

theorem isCornerAt_cornerIndex (i : ℕ) : C.IsCornerAt (C.cornerIndex i) :=
  Nat.nth_mem_of_infinite C.infinite_isCornerAt i

theorem strictMono_cornerIndex : StrictMono C.cornerIndex :=
  Nat.nth_strictMono C.infinite_isCornerAt

/-- Two consecutive corners of the lift bound a segment. -/
theorem isSegment_cornerIndex (i : ℕ) :
    C.IsSegment (C.cornerIndex i) (C.cornerIndex (i + 1)) := by
  refine ⟨C.strictMono_cornerIndex i.lt_succ_self, C.isCornerAt_cornerIndex i,
    C.isCornerAt_cornerIndex (i + 1), fun m him hmi hm ↦ ?_⟩
  have h : C.cornerIndex (Nat.count C.IsCornerAt m) = m := Nat.nth_count hm
  rw [← h, C.strictMono_cornerIndex.lt_iff_lt] at him hmi
  omega

omit [NeZero C.corners.length] in
/-- There are `|𝒦(C)|` corners of the lift with the indices `1, …, P(C)`. -/
theorem count_isCornerAt_perimeter_succ :
    Nat.count C.IsCornerAt (C.perimeter + 1) = C.corners.length := by
  rw [C.length_corners, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  rw [mem_filter, mem_range, Nat.lt_succ_iff, mem_cornerIndices]

omit [NeZero C.corners.length] in
/-- One turn of the lift has `|𝒦(C)|` corners. -/
theorem count_isCornerAt_add_perimeter {x : ℕ} (hx : 1 ≤ x) :
    Nat.count C.IsCornerAt (x + C.perimeter) =
      Nat.count C.IsCornerAt x + C.corners.length := by
  induction x, hx using Nat.le_induction with
  | base =>
    have h0 : ¬ C.IsCornerAt 0 := fun h ↦ absurd h.one_le (by omega)
    rw [Nat.add_comm 1, C.count_isCornerAt_perimeter_succ, Nat.count_one, ite_eq_right h0,
      Nat.zero_add]
  | succ x hx ih =>
    have h : C.IsCornerAt (x + C.perimeter) ↔ C.IsCornerAt x :=
      ⟨fun h ↦ IsCornerAt.of_add_mul_perimeter (c := 1) hx (by rwa [one_mul]),
        IsCornerAt.add_perimeter⟩
    rw [Nat.add_right_comm, Nat.count_succ, Nat.count_succ, ih]
    simp only [h]
    omega

/-- After `|𝒦(C)|` corners the lift has made one turn. -/
theorem cornerIndex_add_length_corners (i : ℕ) :
    C.cornerIndex (i + C.corners.length) = C.cornerIndex i + C.perimeter := by
  have hc := C.isCornerAt_cornerIndex i
  have h : Nat.count C.IsCornerAt (C.cornerIndex i) = i :=
    Nat.count_nth_of_infinite C.infinite_isCornerAt i
  have h' := C.count_isCornerAt_add_perimeter hc.one_le
  rw [h] at h'
  rw [← h']
  exact Nat.nth_count hc.add_perimeter

/-- The corners of the lift, by the corners of the first turn. -/
theorem cornerIndex_eq_mod_add (i : ℕ) :
    C.cornerIndex i =
      C.cornerIndex (i % C.corners.length) + i / C.corners.length * C.perimeter := by
  have h (c j : ℕ) : C.cornerIndex (j + c * C.corners.length) =
      C.cornerIndex j + c * C.perimeter := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, C.cornerIndex_add_length_corners, ih, Nat.succ_mul,
        Nat.add_assoc]
  rw [← h, Nat.mod_add_div']

omit [NeZero C.corners.length] in
/-- The first `|𝒦(C)|` corners have the indices `1, …, P(C)`. -/
theorem cornerIndex_le_perimeter {i : ℕ} (hi : i < C.corners.length) :
    C.cornerIndex i ≤ C.perimeter := by
  rw [← C.count_isCornerAt_perimeter_succ] at hi
  exact Nat.lt_succ_iff.1 (Nat.nth_lt_of_lt_count hi)

end Corner

/-! ### The cycle of segments -/

/-- The index of the first bond of the `i`-th segment of a loop. -/
def segmentStart (i : ZMod C.corners.length) : ℕ := C.cornerIndex i.val

/-- The number of bonds of the `i`-th segment of a loop ([WL] `def:torus-lengths`). -/
def segmentLength (i : ZMod C.corners.length) : ℕ :=
  C.cornerIndex (i.val + 1) - C.cornerIndex i.val

/-- The orientation of the `i`-th segment of a loop ([WL] `sec:segments-corners`). -/
def segmentOrient (i : ZMod C.corners.length) : Fin 4 × Bool := C.orientAt (C.segmentStart i)

variable [NeZero C.corners.length]

/-- The bonds of the `i`-th segment form a segment of the loop. -/
theorem isSegment_segmentStart (i : ZMod C.corners.length) :
    C.IsSegment (C.segmentStart i) (C.segmentStart i + C.segmentLength i) := by
  have h := C.isSegment_cornerIndex i.val
  rwa [segmentStart, segmentLength, Nat.add_sub_cancel' h.lt.le]

theorem segmentLength_mem (i : ZMod C.corners.length) : C.segmentLength i ∈ C.segmentLengths :=
  Or.inl ⟨_, _, C.isSegment_cornerIndex i.val, rfl⟩

theorem shortestSegment_le_segmentLength (i : ZMod C.corners.length) :
    C.shortestSegment ≤ C.segmentLength i :=
  C.shortestSegment_le (C.segmentLength_mem i)

/-- The end of a segment is the beginning of the next one, after a number of turns of the lift. -/
theorem exists_segmentStart_add_segmentLength (i : ZMod C.corners.length) :
    ∃ c, C.segmentStart i + C.segmentLength i = C.segmentStart (i + 1) + c * C.perimeter := by
  refine ⟨(i.val + 1) / C.corners.length, ?_⟩
  rw [segmentStart, segmentLength, Nat.add_sub_cancel' (C.isSegment_cornerIndex i.val).lt.le,
    segmentStart, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
    ← C.cornerIndex_eq_mod_add]

/-- The bond after a segment has the orientation of the next segment. -/
theorem orientAt_segmentStart_add_segmentLength (i : ZMod C.corners.length) :
    C.orientAt (C.segmentStart i + C.segmentLength i) = C.segmentOrient (i + 1) := by
  obtain ⟨c, hc⟩ := C.exists_segmentStart_add_segmentLength i
  rw [hc, C.orientAt_add_mul_perimeter, segmentOrient]

/-- The bond before a segment has the orientation of the preceding segment. -/
theorem orientAt_segmentStart_add_one_sub_one (i : ZMod C.corners.length) :
    C.orientAt (C.segmentStart (i + 1) - 1) = C.segmentOrient i := by
  obtain ⟨c, hc⟩ := C.exists_segmentStart_add_segmentLength i
  have hs := C.isSegment_segmentStart i
  have h1 := (C.isSegment_segmentStart (i + 1)).one_le
  have hlt := hs.lt
  rw [segmentOrient, ← hs.orientAt_eq (m := C.segmentStart i + C.segmentLength i - 1)
    (by omega) (by omega), hc, Nat.sub_add_comm h1, C.orientAt_add_mul_perimeter]

/-- Consecutive segments have different orientations. -/
theorem segmentOrient_ne (i : ZMod C.corners.length) :
    C.segmentOrient i ≠ C.segmentOrient (i + 1) := by
  rw [← C.orientAt_segmentStart_add_one_sub_one i]
  exact (C.isSegment_segmentStart (i + 1)).isCornerAt_left.orientAt_ne

/-! ### Sums over the bonds and over the corners -/

/-- **A sum over the bonds of a loop, by its segments** ([WL] `thm:flat-part`): the bonds have the
indices `0, …, P(C) - 1`, and the bond `b` of the `i`-th segment is the bond `c_i + b` of the lift,
read modulo the perimeter. -/
theorem sum_range_perimeter_eq_sum_segments {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ b ∈ range C.perimeter, f b =
      ∑ i, ∑ b ∈ range (C.segmentLength i), f ((C.segmentStart i + b) % C.perimeter) := by
  have hturn (k : ℕ) : ∑ i ∈ range k, ∑ b ∈ range (C.cornerIndex (i + 1) - C.cornerIndex i),
      f ((C.cornerIndex i + b) % C.perimeter) =
        ∑ b ∈ Ico (C.cornerIndex 0) (C.cornerIndex k), f (b % C.perimeter) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, ← sum_Ico_eq_sum_range (fun b ↦ f (b % C.perimeter)),
        sum_Ico_consecutive _ (C.strictMono_cornerIndex.monotone k.zero_le)
          (C.strictMono_cornerIndex.monotone k.le_succ)]
  have hcycle : ∑ i : ZMod C.corners.length, ∑ b ∈ range (C.segmentLength i),
      f ((C.segmentStart i + b) % C.perimeter) =
        ∑ i ∈ range C.corners.length, ∑ b ∈ range (C.cornerIndex (i + 1) - C.cornerIndex i),
          f ((C.cornerIndex i + b) % C.perimeter) :=
    sum_bij' (fun i _ ↦ i.val) (fun i _ ↦ (i : ZMod C.corners.length))
      (fun i _ ↦ mem_range.2 (ZMod.val_lt i)) (fun _ _ ↦ mem_univ _)
      (fun i _ ↦ ZMod.natCast_zmod_val i)
      (fun i hi ↦ ZMod.val_cast_of_lt (mem_range.1 hi)) (fun _ _ ↦ rfl)
  have hone := C.cornerIndex_add_length_corners 0
  rw [Nat.zero_add] at hone
  rw [hcycle, hturn, hone, ← Nat.image_Ico_mod (C.cornerIndex 0) C.perimeter,
    sum_image (Nat.mod_injOn_Ico _ _)]

/-- The segments make up the loop ([WL] `sec:segments-corners`). -/
theorem sum_segmentLength : ∑ i, C.segmentLength i = C.perimeter := by
  simpa using (C.sum_range_perimeter_eq_sum_segments fun _ ↦ (1 : ℕ)).symm

/-- **The number of the bonds of an orientation is the sum of the lengths of its segments**:
`N_v(C) = Σ_{σ of orientation v} ℓ_σ` ([WL] `thm:flat-part`, the segment sums). -/
theorem count_orients_eq_sum_segmentLength (v : Fin 4 × Bool) :
    C.orients.count v = ∑ i with C.segmentOrient i = v, C.segmentLength i := by
  have h : C.orients.count v = ∑ b ∈ range C.perimeter, if C.orientAt b = v then 1 else 0 := by
    rw [C.orients_eq_map_range, List.count, List.countP_map, sum_boole, Nat.cast_id,
      ← Nat.count_eq_card_filter_range, Nat.count]
    exact List.countP_congr fun b _ ↦ by simp
  rw [h, C.sum_range_perimeter_eq_sum_segments, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  have horient : ∀ b ∈ range (C.segmentLength i),
      C.orientAt ((C.segmentStart i + b) % C.perimeter) = C.segmentOrient i := fun b hb ↦ by
    rw [C.orientAt_mod_perimeter]
    exact (C.isSegment_segmentStart i).orientAt_eq (Nat.le_add_right _ _)
      (Nat.add_lt_add_left (mem_range.1 hb) _)
  rw [sum_congr rfl fun b hb ↦ by rw [horient b hb]]
  simp

/-- **The corners of a loop are the turns of its cycle of segments** ([WL]
`sec:segments-corners`): up to the order, `Loop.corners` has the entry `(v_σ, v_{σ'})` for each
segment `σ` and the next segment `σ'`. -/
theorem corners_perm_segmentOrient :
    C.corners.Perm
      (univ.toList.map fun i ↦ (C.segmentOrient i, C.segmentOrient (i + 1))) := by
  have hcorners : (C.corners : Multiset _) =
      ({b ∈ range C.perimeter | C.orientAt b ≠ C.orientAt (b + 1)}).val.map
        fun b ↦ (C.orientAt b, C.orientAt (b + 1)) := by
    rw [corners, C.zip_orients_rotate, List.filter_map]
    rfl
  rw [← Multiset.coe_eq_coe, hcorners, ← Multiset.map_coe, coe_toList]
  have hsucc (i : ZMod C.corners.length) :
      C.segmentStart (i + 1) - 1 + 1 = C.segmentStart (i + 1) :=
    Nat.sub_add_cancel (C.isSegment_segmentStart (i + 1)).one_le
  refine (Multiset.map_eq_map_of_bij_of_nodup _ _ univ.nodup (Finset.nodup _)
    (fun i _ ↦ C.segmentStart (i + 1) - 1) (fun i _ ↦ ?_) (fun i _ j _ hij ↦ ?_)
    (fun b hb ↦ ?_) fun i _ ↦ ?_).symm
  · have hle : C.segmentStart (i + 1) ≤ C.perimeter := C.cornerIndex_le_perimeter (ZMod.val_lt _)
    have := hsucc i
    refine mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩
    rw [hsucc]
    exact (C.isSegment_segmentStart (i + 1)).isCornerAt_left.orientAt_ne
  · have h : C.segmentStart (i + 1) = C.segmentStart (j + 1) := by
      rw [← hsucc i, ← hsucc j, hij]
    exact add_right_cancel (ZMod.val_injective _ (C.strictMono_cornerIndex.injective h))
  · obtain ⟨hb, hne⟩ := mem_filter.1 (mem_def.2 hb)
    have hc : C.IsCornerAt (b + 1) := isCornerAt_succ_iff.2 hne
    have hlt : Nat.count C.IsCornerAt (b + 1) < C.corners.length := by
      rw [← C.count_isCornerAt_perimeter_succ]
      exact Nat.count_strict_mono hc (Nat.succ_lt_succ (mem_range.1 hb))
    refine ⟨(Nat.count C.IsCornerAt (b + 1) : ZMod C.corners.length) - 1, mem_univ _, ?_⟩
    rw [sub_add_cancel, segmentStart, ZMod.val_cast_of_lt hlt, cornerIndex, Nat.nth_count hc,
      Nat.add_sub_cancel]
  · rw [hsucc, C.orientAt_segmentStart_add_one_sub_one, ← segmentOrient]

end CoreLean.WilsonLoop.Loop
