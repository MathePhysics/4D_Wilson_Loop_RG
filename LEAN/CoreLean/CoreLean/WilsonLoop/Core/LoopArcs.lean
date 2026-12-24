module

public import CoreLean.WilsonLoop.ForMathlib.Data.List.Rotate
public import CoreLean.WilsonLoop.ForMathlib.Data.List.Runs
public import CoreLean.WilsonLoop.ForMathlib.Data.List.SplitLengths
public import CoreLean.WilsonLoop.Proof.Refine

@[expose] public section

/-!
# The arcs of a loop between its intervals

The data of the words of [WL] Section `sec:dressed-loops`: an *arc* of a loop is a set of
consecutive bonds of it, and the intervals of the insertions on a loop are pairwise disjoint arcs;
along the loop they alternate with the *arcs outside the intervals*, whose transports enter the
word.  For `k` intervals, read in the order of the loop from a bond of it, a loop `γ` is the
concatenation

  `J_0 I_1 J_1 I_2 ⋯ I_k J_k`

of `k + 1` arcs `J_j` outside the intervals and the `k` intervals `I_j`
(`CoreLean.WilsonLoop.ArcSplitting`).  The reading may begin at any bond of the loop: the cyclic
rotation of the loop which begins there is the concatenation, so an interval may contain the base
point of the loop, and `J_k J_0` is then the arc outside the intervals through the bond
`start`.  The parallel transport along the loop, read from that bond, is the ordered product of
the transports along the pieces (`CoreLean.WilsonLoop.ArcSplitting.prod_map_rotate`), and the
character of the transport does not depend on where the reading begins
(`CoreLean.WilsonLoop.Irrep.character_hol_eq_of_isRotated`).

A splitting is given by the interleaved list `[J_0, I_1, J_1, …, I_k, J_k]` of its arcs and
intervals (`CoreLean.WilsonLoop.ArcSplitting.toList`, `CoreLean.WilsonLoop.ArcSplitting.ofList`),
or by their lengths, the positions of the cuts (`CoreLean.WilsonLoop.ArcSplitting.ofLengths`);
every splitting is of this form (`CoreLean.WilsonLoop.ArcSplitting.eq_ofLengths`).  A splitting of
a path on a coarser lattice gives one of the path read on a finer lattice
(`CoreLean.WilsonLoop.ArcSplitting.refine`, the case `f = refineBond r` of
`CoreLean.WilsonLoop.ArcSplitting.flatMap`).  Applied to the bonds `C.bonds` of a loop, it gives
the splittings cut at the bonds of the lattice of the loop; the arcs of traversals of [WL], bonds
of the lattice of a step, come from the loop read at the lattice of the step, and composing with
that reading needs the identification of `Bond (r * (s * n))` with `Bond ((r * s) * n)` (not
done here).

## Main definitions

* `CoreLean.WilsonLoop.ArcSplitting γ k`: a splitting of the cyclic path `γ`, read from its bond
  number `start`, into `k` intervals and the `k + 1` arcs between them.
* `CoreLean.WilsonLoop.ArcSplitting.whole`: the splitting without intervals, read from the first
  bond: the one arc is the whole path.
* `CoreLean.WilsonLoop.ArcSplitting.pieces`: the pieces `J_0, I_1 J_1, …, I_k J_k`, whose
  concatenation is the path read from `start`.
* `CoreLean.WilsonLoop.ArcSplitting.toList`: the interleaved list `[J_0, I_1, J_1, …, I_k, J_k]`.
* `CoreLean.WilsonLoop.ArcSplitting.ofList`, `CoreLean.WilsonLoop.ArcSplitting.ofLengths`: the
  splitting with the interleaved list `[J_0, I_1, J_1, …, I_k, J_k]`, or with pieces of given
  lengths.
* `CoreLean.WilsonLoop.ArcSplitting.arcTransport`: the ordered product `f(J)` of the values in a
  monoid along an arc outside the intervals; in [WL] the transports `π_i(U(J))`.
* `CoreLean.WilsonLoop.ArcSplitting.copy`: the splitting of a path equal to the given one.
* `CoreLean.WilsonLoop.ArcSplitting.ofTokens`: the splitting of a path read as a sequence of
  tokens, bonds outside the intervals and intervals; the arcs are the runs of bonds between the
  intervals (`List.splitAtInr`).
* `CoreLean.WilsonLoop.ArcSplitting.flatMap`, `CoreLean.WilsonLoop.ArcSplitting.refine`: the
  splitting of the image of a path under `List.flatMap f`, and of a path read on a finer lattice.

## Main statements

* `CoreLean.WilsonLoop.ArcSplitting.length_add_sum`: the lengths of the pieces add up to the
  length of the path.
* `CoreLean.WilsonLoop.ArcSplitting.arc_infix`, `CoreLean.WilsonLoop.ArcSplitting.interval_infix`:
  the pieces are arcs, that is, consecutive bonds, of the path read from `start`.
* `CoreLean.WilsonLoop.ArcSplitting.pairwise_disjoint_pieces`: on a path which does not repeat a
  bond, the pieces `J_0, I_1 J_1, …, I_k J_k` are pairwise disjoint; hence the intervals are
  pairwise disjoint (`CoreLean.WilsonLoop.ArcSplitting.disjoint_interval`, [WL]
  `sec:dressed-loops`(a)), and so are the arcs outside them, and each arc and each interval.
* `CoreLean.WilsonLoop.Loop.nodup_refinePath_bonds`: a loop read on a finer lattice does not
  repeat a bond, so the above holds for the splittings of the loops
  (`CoreLean.WilsonLoop.ArcSplitting.disjoint_interval_refinePath`).
* `CoreLean.WilsonLoop.GField.hol_flatten`: the transport along a concatenation of paths is the
  product of the transports.
* `CoreLean.WilsonLoop.ArcSplitting.prod_map_rotate`: `f(γ) = f(J_0) f(I_1) f(J_1) ⋯ f(I_k) f(J_k)`
  for the path read from `start`, with the transports along the arcs (for a gauge field,
  `CoreLean.WilsonLoop.ArcSplitting.hol_rotate` in `LoopWordIrrep`:
  `U(γ) = U(J_0) U(I_1) U(J_1) ⋯ U(I_k) U(J_k)`).
* `CoreLean.WilsonLoop.Irrep.character_hol_eq_of_isRotated`,
  `CoreLean.WilsonLoop.Irrep.character_hol_rotate`: `χ(U(γ))` does not depend on where the
  reading of `γ` begins.
* `CoreLean.WilsonLoop.refinePath_rotate`, `List.IsRotated.refinePath`: reading a rotated path on
  a finer lattice is rotating the path read there.
* `CoreLean.WilsonLoop.ArcSplitting.prod_map_ofTokens`: the product along the tokens is the
  product `f(J_0) g(I_1) f(J_1) ⋯ g(I_k) f(J_k)` along the splitting.
* `CoreLean.WilsonLoop.ArcSplitting.ofList_toList`,
  `CoreLean.WilsonLoop.ArcSplitting.eq_ofLengths`: every splitting is the splitting with its
  interleaved list, and with the lengths of its pieces.
* `CoreLean.WilsonLoop.ArcSplitting.ofLengths_arc`,
  `CoreLean.WilsonLoop.ArcSplitting.ofLengths_interval`: the pieces of the splitting at given
  positions; `CoreLean.WilsonLoop.ArcSplitting.length_ofLengths_arc`,
  `CoreLean.WilsonLoop.ArcSplitting.length_ofLengths_interval`: they have the given lengths.

## Implementation notes

* The splitting is a structure of lists, not of positions: the pieces are the lists of their
  bonds and the only condition is the equation of the concatenation, which is what the products
  of the transports use.  The positions of the cuts are determined by the lengths of the pieces.
* The pieces may be empty: two intervals may be adjacent, and an interval of [WL], an arc of
  traversals, is nonempty, but nothing here needs that.
* The paths are any lists; for the loop `C` of an ensemble read on the lattice of the step, the
  path is `CoreLean.WilsonLoop.refinePath r C.bonds`, whose holonomy is `C.hol r`.  The arcs of
  [WL] consist of traversals, bonds of the scale of the step; here the cuts may be at any fine
  bond, which is more general.
* `start` is a natural number, read modulo the length of the path as in `List.rotate`; for
  `start = 0` the reading begins at the first bond of the path, which on a loop begins at its
  base point.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops` (traversals, arcs,
  (a) the intervals of a group, (c) the words) and `def:dressed-loop`; `eq:pre-grouping` (the
  cyclic order of each loop).
-/

namespace CoreLean.WilsonLoop

variable {β : Type*}

/-- The concatenation of `2k + 1` lists, grouped in pairs after the first:
`l_0 ++ (l_1 ++ l_2) ++ ⋯ ++ (l_{2k-1} ++ l_{2k})`. -/
private theorem flatten_eq_head_append_flatten_pairs {k : ℕ} (L : List (List β))
    (h : L.length = 2 * k + 1) :
    L.flatten = L[0] ++ (List.ofFn fun j : Fin k ↦
      L[2 * j.1 + 1]'(by omega) ++ L[2 * j.1 + 2]'(by omega)).flatten := by
  induction k generalizing L with
  | zero =>
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 h
    simp
  | succ k ih =>
    match L, h with
    | l₀ :: l₁ :: L, h =>
      simp only [List.length_cons] at h
      rw [List.flatten_cons, List.flatten_cons, ih L (by omega), List.ofFn_succ]
      simp [Nat.mul_succ, List.append_assoc]

/-- **A splitting of a cyclic path at `k` intervals** ([WL] Section `sec:dressed-loops`): the
path `γ`, read from its bond number `start` (modulo its length), is the concatenation
`J_0 I_1 J_1 ⋯ I_k J_k` of the `k + 1` arcs `J_j = arc j` outside the intervals and the `k`
intervals `I_j = interval j`, in the order of the path.  On a loop the intervals are those of the
insertions of a family, and the word is formed with the transports along the arcs. -/
@[ext]
structure ArcSplitting (γ : List β) (k : ℕ) where
  /-- The number of the bond of the path at which the reading begins. -/
  start : ℕ
  /-- The arcs outside the intervals: `arc 0` from the bond `start` to the first interval,
  `arc j.succ` from the interval `j` to the next one, and `arc (Fin.last k)` from the last
  interval back to the bond `start`. -/
  arc : Fin (k + 1) → List β
  /-- The intervals, in the order of the path. -/
  interval : Fin k → List β
  /-- The path read from `start` is `J_0 I_1 J_1 ⋯ I_k J_k`. -/
  rotate_eq : γ.rotate start = arc 0 ++ (List.ofFn fun j ↦ interval j ++ arc j.succ).flatten

/-- **A loop read on a finer lattice does not repeat a bond**: for `r ≥ 1` the path
`refinePath r C.bonds` has no repeated bond, since it visits no site twice
(`CoreLean.WilsonLoop.Loop.nodup_refinePath`). -/
theorem Loop.nodup_refinePath_bonds {n r : ℕ} [NeZero n] (C : Loop n) (hr : 0 < r) :
    (refinePath r C.bonds).Nodup :=
  (C.nodup_refinePath hr).of_map _

/-- **Reading a rotated path on a finer lattice** is rotating the path read there by `r` times as
many bonds. -/
theorem refinePath_rotate {n : ℕ} (r : ℕ) (γ : List (Bond n)) (s : ℕ) :
    refinePath r (γ.rotate s) = (refinePath r γ).rotate (r * (s % γ.length)) := by
  rcases eq_or_ne γ [] with rfl | hγ
  · simp [refinePath]
  · rw [refinePath, List.flatMap_rotate, ← refinePath, ← refinePath, length_refinePath,
      List.length_take_of_le (Nat.mod_lt _ (List.length_pos_iff.2 hγ)).le]

/-- Reading two rotations of a path on a finer lattice gives two rotations of a path. -/
theorem _root_.List.IsRotated.refinePath {n : ℕ} {γ γ' : List (Bond n)} (h : γ ~r γ') (r : ℕ) :
    refinePath r γ ~r refinePath r γ' :=
  h.flatMap _

namespace ArcSplitting

section Generic

variable {γ : List β} {k : ℕ}

/-- The splitting without intervals, read from the first bond: the one arc is the whole path. -/
def whole (γ : List β) : ArcSplitting γ 0 where
  start := 0
  arc _ := γ
  interval := Fin.elim0
  rotate_eq := by simp

@[simp] theorem whole_start (γ : List β) : (whole γ).start = 0 := rfl

@[simp] theorem whole_arc (γ : List β) (j : Fin 1) : (whole γ).arc j = γ := rfl

/-- Without intervals, the one arc is the whole path read from `start`. -/
theorem arc_zero_eq_rotate (S : ArcSplitting γ 0) : S.arc 0 = γ.rotate S.start := by
  simp [S.rotate_eq]

/-- The lengths of the arcs and the intervals add up to the length of the path. -/
theorem length_add_sum (S : ArcSplitting γ k) :
    (S.arc 0).length + ∑ j, ((S.interval j).length + (S.arc j.succ).length) = γ.length := by
  rw [← List.length_rotate γ S.start, S.rotate_eq, List.length_append, List.length_flatten,
    List.map_ofFn, List.sum_ofFn]
  simp

/-- The piece `I_j J_{j+1}` is an arc of the path read from `start`. -/
theorem interval_append_arc_infix (S : ArcSplitting γ k) (j : Fin k) :
    S.interval j ++ S.arc j.succ <:+: γ.rotate S.start := by
  rw [S.rotate_eq]
  have hmem : S.interval j ++ S.arc j.succ ∈ List.ofFn fun j ↦ S.interval j ++ S.arc j.succ :=
    List.mem_ofFn.2 ⟨j, rfl⟩
  exact (List.infix_of_mem_flatten hmem).trans (List.suffix_append _ _).isInfix

/-- An interval is an arc, a list of consecutive bonds, of the path read from `start`. -/
theorem interval_infix (S : ArcSplitting γ k) (j : Fin k) :
    S.interval j <:+: γ.rotate S.start :=
  (List.prefix_append _ _).isInfix.trans (S.interval_append_arc_infix j)

/-- An arc outside the intervals is an arc of the path read from `start`. -/
theorem arc_infix (S : ArcSplitting γ k) (j : Fin (k + 1)) : S.arc j <:+: γ.rotate S.start := by
  cases j using Fin.cases with
  | zero => rw [S.rotate_eq]; exact (List.prefix_append _ _).isInfix
  | succ j => exact (List.suffix_append _ _).isInfix.trans (S.interval_append_arc_infix j)

/-- The pieces `J_0, I_1 J_1, …, I_k J_k` of the splitting, in the order of the path. -/
def pieces (S : ArcSplitting γ k) : List (List β) :=
  S.arc 0 :: List.ofFn fun j ↦ S.interval j ++ S.arc j.succ

/-- The concatenation of the pieces is the path read from `start`. -/
theorem flatten_pieces (S : ArcSplitting γ k) : S.pieces.flatten = γ.rotate S.start := by
  rw [pieces, List.flatten_cons, S.rotate_eq]

/-- On a path which does not repeat a bond, the concatenation of the pieces repeats no bond. -/
theorem nodup_flatten_pieces (S : ArcSplitting γ k) (h : γ.Nodup) : S.pieces.flatten.Nodup := by
  rw [S.flatten_pieces]
  exact List.nodup_rotate.2 h

/-- On a path which does not repeat a bond, no piece repeats a bond. -/
theorem nodup_of_mem_pieces (S : ArcSplitting γ k) (h : γ.Nodup) {l : List β}
    (hl : l ∈ S.pieces) : l.Nodup :=
  (List.nodup_flatten.1 (S.nodup_flatten_pieces h)).1 l hl

/-- **The pieces are pairwise disjoint** on a path which does not repeat a bond, such as a loop
([WL] Section `sec:dressed-loops`(a)). -/
theorem pairwise_disjoint_pieces (S : ArcSplitting γ k) (h : γ.Nodup) :
    S.pieces.Pairwise List.Disjoint :=
  (List.nodup_flatten.1 (S.nodup_flatten_pieces h)).2

section Disjoint

variable (S : ArcSplitting γ k) (h : γ.Nodup)
include h

/-- The first arc is disjoint from the later pieces. -/
theorem disjoint_arc_zero (j : Fin k) :
    (S.arc 0).Disjoint (S.interval j ++ S.arc j.succ) := by
  have := S.pairwise_disjoint_pieces h
  rw [pieces, List.pairwise_cons] at this
  exact this.1 _ (List.mem_ofFn.2 ⟨j, rfl⟩)

/-- Two of the later pieces `I_i J_{i+1}`, `I_j J_{j+1}` are disjoint. -/
theorem disjoint_interval_append_arc {i j : Fin k} (hij : i ≠ j) :
    (S.interval i ++ S.arc i.succ).Disjoint (S.interval j ++ S.arc j.succ) := by
  have := S.pairwise_disjoint_pieces h
  rw [pieces, List.pairwise_cons, List.pairwise_ofFn] at this
  rcases hij.lt_or_gt with hlt | hlt
  · exact this.2 hlt
  · exact (this.2 hlt).symm

/-- An interval is disjoint from the arc which follows it. -/
theorem disjoint_interval_arc_succ (j : Fin k) : (S.interval j).Disjoint (S.arc j.succ) :=
  (S.nodup_of_mem_pieces h (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩))).disjoint

/-- **The intervals are pairwise disjoint** on a path which does not repeat a bond, such as a
loop ([WL] Section `sec:dressed-loops`(a)). -/
theorem disjoint_interval {i j : Fin k} (hij : i ≠ j) :
    (S.interval i).Disjoint (S.interval j) :=
  fun _ hi hj ↦ S.disjoint_interval_append_arc h hij (List.mem_append_left _ hi)
    (List.mem_append_left _ hj)

/-- An arc outside the intervals is disjoint from every interval. -/
theorem disjoint_arc_interval (i : Fin (k + 1)) (j : Fin k) :
    (S.arc i).Disjoint (S.interval j) := by
  cases i using Fin.cases with
  | zero => exact fun _ hi hj ↦ S.disjoint_arc_zero h j hi (List.mem_append_left _ hj)
  | succ i =>
    rcases eq_or_ne i j with rfl | hij
    · exact (S.disjoint_interval_arc_succ h i).symm
    · exact fun _ hi hj ↦ S.disjoint_interval_append_arc h hij (List.mem_append_right _ hi)
        (List.mem_append_left _ hj)

/-- The arcs outside the intervals are pairwise disjoint. -/
theorem disjoint_arc {i j : Fin (k + 1)} (hij : i ≠ j) : (S.arc i).Disjoint (S.arc j) := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact fun _ hi hj ↦ S.disjoint_arc_zero h j hi (List.mem_append_right _ hj)
  | succ i =>
    cases j using Fin.cases with
    | zero => exact fun _ hi hj ↦ S.disjoint_arc_zero h i hj (List.mem_append_right _ hi)
    | succ j =>
      exact fun _ hi hj ↦ S.disjoint_interval_append_arc h (fun e ↦ hij (congrArg _ e))
        (List.mem_append_right _ hi) (List.mem_append_right _ hj)

end Disjoint

/-! ### The transports along the arcs -/

section Transport

variable {M : Type*} [Monoid M]

/-- **The transport along an arc of a splitting** ([WL] Section `sec:dressed-loops`(c): the
transport `π_i(U(J))` along an arc `J` outside the intervals, `U(J)` the product of the transports
along its bonds): for values `f b` of the elements of the path in a monoid, the ordered product
`f(J_j) = f(b₁) ⋯ f(b_l)` of the values along the arc `J_j = S.arc j`. -/
def arcTransport (S : ArcSplitting γ k) (f : β → M) (j : Fin (k + 1)) : M :=
  ((S.arc j).map f).prod

/-- The transport along the arc of the splitting without intervals is the product along the
path. -/
@[simp]
theorem whole_arcTransport (γ : List β) (f : β → M) (j : Fin 1) :
    (whole γ).arcTransport f j = (γ.map f).prod :=
  rfl

/-- Without intervals, the transport along the one arc is the product along the path read from
`start`. -/
theorem arcTransport_zero_eq_rotate (S : ArcSplitting γ 0) (f : β → M) :
    S.arcTransport f 0 = ((γ.rotate S.start).map f).prod := by
  rw [arcTransport, S.arc_zero_eq_rotate]

/-- **The transports along the arcs commute with monoid homomorphisms**: `φ(f(J)) = (φ ∘ f)(J)`. -/
theorem map_arcTransport {N F : Type*} [Monoid N] [FunLike F M N] [MonoidHomClass F M N]
    (φ : F) (S : ArcSplitting γ k) (f : β → M) (j : Fin (k + 1)) :
    φ (S.arcTransport f j) = S.arcTransport (φ ∘ f) j := by
  rw [arcTransport, arcTransport, map_list_prod, List.map_map]

/-- **The product along the path is the ordered product along the splitting**: for the path read
from `start`, `f(γ) = f(J_0) f(I_1) f(J_1) ⋯ f(I_k) f(J_k)`, with the transports `f(J)` along the
arcs outside the intervals and the products `f(I)` along the intervals. -/
theorem prod_map_rotate (S : ArcSplitting γ k) (f : β → M) :
    ((γ.rotate S.start).map f).prod =
      S.arcTransport f 0 *
        (List.ofFn fun j ↦ ((S.interval j).map f).prod * S.arcTransport f j.succ).prod := by
  rw [S.rotate_eq, List.map_append, List.prod_append, List.map_flatten, List.prod_flatten,
    List.map_ofFn, List.map_ofFn]
  simp [Function.comp_def, arcTransport]

end Transport

/-! ### Constructions -/

section Constructions

/-- **The interleaved list** `[J_0, I_1, J_1, …, I_k, J_k]` of the arcs outside the intervals
and the intervals, in the order of the path read from `start`. -/
def toList (S : ArcSplitting γ k) : List (List β) :=
  List.ofFn fun i : Fin (2 * k + 1) ↦
    if h : i.1 % 2 = 0 then S.arc ⟨i.1 / 2, by omega⟩ else S.interval ⟨i.1 / 2, by omega⟩

@[simp] theorem length_toList (S : ArcSplitting γ k) : S.toList.length = 2 * k + 1 := by
  simp [toList]

/-- The entry `2 j` of the interleaved list is the arc `J_j`. -/
@[simp] theorem getElem_toList_two_mul (S : ArcSplitting γ k) (j : Fin (k + 1)) :
    S.toList[2 * j.1]'(by rw [length_toList]; omega) = S.arc j := by
  simp only [toList, List.getElem_ofFn, show 2 * j.1 % 2 = 0 by omega, ↓reduceDIte]
  congr
  omega

/-- The entry `2 j + 1` of the interleaved list is the interval `I_{j+1}`. -/
@[simp] theorem getElem_toList_two_mul_add_one (S : ArcSplitting γ k) (j : Fin k) :
    S.toList[2 * j.1 + 1]'(by rw [length_toList]; omega) = S.interval j := by
  simp only [toList, List.getElem_ofFn, show (2 * j.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
  congr
  omega

/-- The concatenation of the interleaved list is the path read from `start`. -/
theorem flatten_toList (S : ArcSplitting γ k) : S.toList.flatten = γ.rotate S.start := by
  rw [flatten_eq_head_append_flatten_pairs _ S.length_toList, S.rotate_eq]
  have h0 := S.getElem_toList_two_mul 0
  simp only [Fin.val_zero, Nat.mul_zero] at h0
  simp only [h0, getElem_toList_two_mul_add_one]
  congr
  funext j
  simpa [Nat.mul_succ] using S.getElem_toList_two_mul j.succ

/-- The lengths of the pieces of the interleaved list add up to the length of the path. -/
theorem sum_map_length_toList (S : ArcSplitting γ k) :
    (S.toList.map List.length).sum = γ.length := by
  rw [← List.length_flatten, S.flatten_toList, List.length_rotate]

/-- **The splitting with a given interleaved list**: a list `[J_0, I_1, J_1, …, I_k, J_k]` of
`2k + 1` lists whose concatenation is the path read from `s`. -/
def ofList (s : ℕ) (L : List (List β)) (hlen : L.length = 2 * k + 1)
    (hL : L.flatten = γ.rotate s) : ArcSplitting γ k where
  start := s
  arc j := L[2 * j.1]'(by omega)
  interval j := L[2 * j.1 + 1]'(by omega)
  rotate_eq := by
    rw [← hL, flatten_eq_head_append_flatten_pairs L hlen]
    simp [Nat.mul_succ]

@[simp] theorem ofList_start (s : ℕ) (L : List (List β)) (hlen : L.length = 2 * k + 1)
    (hL : L.flatten = γ.rotate s) : (ofList s L hlen hL).start = s := rfl

@[simp] theorem ofList_arc (s : ℕ) (L : List (List β)) (hlen : L.length = 2 * k + 1)
    (hL : L.flatten = γ.rotate s) (j : Fin (k + 1)) :
    (ofList s L hlen hL).arc j = L[2 * j.1]'(by omega) := rfl

@[simp] theorem ofList_interval (s : ℕ) (L : List (List β)) (hlen : L.length = 2 * k + 1)
    (hL : L.flatten = γ.rotate s) (j : Fin k) :
    (ofList s L hlen hL).interval j = L[2 * j.1 + 1]'(by omega) := rfl

/-- **Every splitting is the splitting with its interleaved list.** -/
@[simp] theorem ofList_toList (S : ArcSplitting γ k) :
    ofList S.start S.toList S.length_toList S.flatten_toList = S := by
  ext <;> simp

variable (γ) in
/-- **The splitting at given positions**: reading the path from its bond `s`, the pieces
`J_0, I_1, J_1, …, I_k, J_k` have the lengths `sz = [|J_0|, |I_1|, …, |J_k|]`, which add up to
the length of the path (`List.splitLengths`). -/
def ofLengths (s : ℕ) (sz : List ℕ) (h : sz.length = 2 * k + 1) (hsum : sz.sum = γ.length) :
    ArcSplitting γ k :=
  ofList s (sz.splitLengths (γ.rotate s)) (by rw [List.length_splitLengths, h])
    (List.flatten_splitLengths _ _ (by rw [List.length_rotate, hsum]))

section OfLengths

variable (s : ℕ) (sz : List ℕ) (h : sz.length = 2 * k + 1) (hsum : sz.sum = γ.length)

@[simp] theorem ofLengths_start : (ofLengths γ s sz h hsum).start = s := rfl

/-- The arc `J_j` of the splitting at given positions: the `sz[2 j]` bonds after the first
`sz[0] + ⋯ + sz[2 j - 1]` of the path read from `s`. -/
theorem ofLengths_arc (j : Fin (k + 1)) :
    (ofLengths γ s sz h hsum).arc j =
      ((γ.rotate s).drop (sz.take (2 * j.1)).sum).take (sz[2 * j.1]'(by omega)) :=
  List.getElem_splitLengths _ _ _ _

/-- The interval `I_{j+1}` of the splitting at given positions: the `sz[2 j + 1]` bonds after
the first `sz[0] + ⋯ + sz[2 j]` of the path read from `s`. -/
theorem ofLengths_interval (j : Fin k) :
    (ofLengths γ s sz h hsum).interval j =
      ((γ.rotate s).drop (sz.take (2 * j.1 + 1)).sum).take (sz[2 * j.1 + 1]'(by omega)) :=
  List.getElem_splitLengths _ _ _ _

/-- The arc `j` of the splitting at given positions has the length `sz[2 j]`. -/
@[simp] theorem length_ofLengths_arc (j : Fin (k + 1)) :
    ((ofLengths γ s sz h hsum).arc j).length = sz[2 * j.1]'(by omega) :=
  List.splitLengths_length_getElem _ _ (by rw [List.length_rotate, hsum]) _ _

/-- The interval `j` of the splitting at given positions has the length `sz[2 j + 1]`. -/
@[simp] theorem length_ofLengths_interval (j : Fin k) :
    ((ofLengths γ s sz h hsum).interval j).length = sz[2 * j.1 + 1]'(by omega) :=
  List.splitLengths_length_getElem _ _ (by rw [List.length_rotate, hsum]) _ _

end OfLengths

/-- **Every splitting is the splitting at the positions of its cuts**: the splitting read from
`start` with the lengths of its pieces. -/
theorem eq_ofLengths (S : ArcSplitting γ k) :
    S = ofLengths γ S.start (S.toList.map List.length) (by simp) S.sum_map_length_toList := by
  have hsplit : (S.toList.map List.length).splitLengths (γ.rotate S.start) = S.toList := by
    rw [← S.flatten_toList, List.splitLengths_map_length_flatten]
  conv_lhs => rw [← S.ofList_toList]
  unfold ofLengths
  congr 1
  exact hsplit.symm

/-- The splitting without intervals is the splitting at the positions `[|γ|]`. -/
theorem whole_eq_ofLengths (γ : List β) :
    whole γ = ofLengths γ 0 [γ.length] rfl (by simp) := by
  ext j
  · rfl
  · simp [ofLengths_arc, Fin.fin_one_eq_zero j]
  · exact j.elim0

/-- **The splitting of an equal path**, with the same arcs and intervals. -/
def copy (S : ArcSplitting γ k) {γ' : List β} (h : γ = γ') : ArcSplitting γ' k where
  start := S.start
  arc := S.arc
  interval := S.interval
  rotate_eq := h ▸ S.rotate_eq

@[simp] theorem copy_start (S : ArcSplitting γ k) {γ' : List β} (h : γ = γ') :
    (S.copy h).start = S.start := rfl

@[simp] theorem copy_arc (S : ArcSplitting γ k) {γ' : List β} (h : γ = γ') :
    (S.copy h).arc = S.arc := rfl

@[simp] theorem copy_interval (S : ArcSplitting γ k) {γ' : List β} (h : γ = γ') :
    (S.copy h).interval = S.interval := rfl

/-- **The splitting of the images**: replacing each element of the path by a list, the images of
the arcs and the intervals split the image of the path, read from the image of the bond
`start`.  For a path read on a finer lattice see `CoreLean.WilsonLoop.ArcSplitting.refine`. -/
def flatMap {β' : Type*} (S : ArcSplitting γ k) (f : β → List β') :
    ArcSplitting (γ.flatMap f) k where
  start := ((γ.take (S.start % γ.length)).flatMap f).length
  arc j := (S.arc j).flatMap f
  interval j := (S.interval j).flatMap f
  rotate_eq := by
    rw [← List.flatMap_rotate, S.rotate_eq, List.flatMap_append, List.flatMap_flatten,
      List.map_ofFn]
    simp [Function.comp_def]

variable {β' : Type*} (S : ArcSplitting γ k) (f : β → List β')

@[simp] theorem flatMap_start :
    (S.flatMap f).start = ((γ.take (S.start % γ.length)).flatMap f).length := rfl

@[simp] theorem flatMap_arc (j : Fin (k + 1)) : (S.flatMap f).arc j = (S.arc j).flatMap f := rfl

@[simp] theorem flatMap_interval (j : Fin k) :
    (S.flatMap f).interval j = (S.interval j).flatMap f := rfl

end Constructions

/-! ### The splitting of a sequence of tokens -/

section Tokens

variable {α δ : Type*} (s : ℕ) (t : List (α ⊕ δ)) (F : α → List β) (G : δ → List β)
  (ht : t.flatMap (Sum.elim F G) = γ.rotate s)

/-- **The splitting of a sequence of tokens**: the path `γ`, read from its bond `s`, is a
sequence `t` of tokens, `inl a` standing for the bonds `F a` outside the intervals and `inr d`
for an interval with the bonds `G d`.  The intervals are the `inr`s of `t` in order, and the arcs
outside them are the runs of `inl`s between them (`List.splitAtInr`).  In [WL] a loop with the
intervals of a family collapsed is such a sequence, of fine bonds and of intervals. -/
def ofTokens : ArcSplitting γ (t.filterMap Sum.getRight?).length where
  start := s
  arc := Fin.cases (t.splitAtInr.1.flatMap F) fun j ↦ (t.splitAtInr.2[j.1]'(by simp)).2.flatMap F
  interval j := G (t.filterMap Sum.getRight?)[j]
  rotate_eq := by
    rw [← ht, List.flatMap_elim_eq_splitAtInr, List.flatMap_def (l := t.splitAtInr.2),
      List.map_splitAtInr_snd_eq_ofFn (H := fun d r ↦ G d ++ r.flatMap F)]
    rfl

@[simp] theorem ofTokens_start : (ofTokens s t F G ht).start = s := rfl

@[simp] theorem ofTokens_arc_zero : (ofTokens s t F G ht).arc 0 = t.splitAtInr.1.flatMap F := rfl

@[simp] theorem ofTokens_arc_succ (j : Fin (t.filterMap Sum.getRight?).length) :
    (ofTokens s t F G ht).arc j.succ = (t.splitAtInr.2[j.1]'(by simp)).2.flatMap F := rfl

/-- The intervals of the splitting of a sequence of tokens are those of its `inr`s, in order. -/
@[simp] theorem ofTokens_interval (j : Fin (t.filterMap Sum.getRight?).length) :
    (ofTokens s t F G ht).interval j = G (t.filterMap Sum.getRight?)[j] := rfl

/-- **The product along the tokens is the product along the splitting**: for values `f` of the
bonds and `g` of the intervals in a monoid, the product of the values of the tokens, an `inl a`
having the product of the values along `F a`, is `f(J_0) g(I_1) f(J_1) ⋯ g(I_k) f(J_k)`, with the
products `f(J)` of the values along the arcs. -/
theorem prod_map_ofTokens {M : Type*} [Monoid M] (f : β → M) (g : δ → M) :
    (t.map (Sum.elim (fun a ↦ ((F a).map f).prod) g)).prod =
      (ofTokens s t F G ht).arcTransport f 0 *
        (List.ofFn fun j ↦ g (t.filterMap Sum.getRight?)[j] *
          (ofTokens s t F G ht).arcTransport f j.succ).prod := by
  rw [List.prod_map_elim_eq_splitAtInr,
    List.map_splitAtInr_snd_eq_ofFn (H := fun d r ↦ g d * (r.map fun a ↦ ((F a).map f).prod).prod)]
  simp [List.flatMap_def, List.prod_flatten, Function.comp_def, arcTransport]

end Tokens

end Generic

section Refine

variable {k n : ℕ} {γ : List (Bond n)}

/-- **A splitting of a path read on a finer lattice**: a splitting of a path of the lattice with
`n` sites per side gives one of the path read on the lattice with `r n` sites per side, whose
arcs and intervals are those of the splitting read on that lattice.  Applied to the bonds of a
loop it gives the splittings cut at the bonds of the lattice of the loop; the arcs of traversals
of a step of [WL] Section `sec:dressed-loops` need the loop read at the lattice of the step and
the identification of `Bond (r * (s * n))` with `Bond ((r * s) * n)` (not done here). -/
def refine (S : ArcSplitting γ k) (r : ℕ) : ArcSplitting (refinePath r γ) k :=
  S.flatMap (refineBond r)

@[simp] theorem refine_arc (S : ArcSplitting γ k) (r : ℕ) (j : Fin (k + 1)) :
    (S.refine r).arc j = refinePath r (S.arc j) := rfl

@[simp] theorem refine_interval (S : ArcSplitting γ k) (r : ℕ) (j : Fin k) :
    (S.refine r).interval j = refinePath r (S.interval j) := rfl

/-- The reading of the refined path begins at the bond `r · m`, for the bond `m` of the path
at which its reading begins (`start` modulo the length of the path, and `0` on the empty path). -/
@[simp] theorem refine_start_eq (S : ArcSplitting γ k) (r : ℕ) :
    (S.refine r).start = r * (γ.take (S.start % γ.length)).length :=
  length_refinePath r _

/-- The reading of the refined path of a nonempty path begins at the bond
`r · (start % length)`. -/
theorem refine_start (S : ArcSplitting γ k) (r : ℕ) (hγ : γ ≠ []) :
    (S.refine r).start = r * (S.start % γ.length) := by
  rw [refine_start_eq, List.length_take_of_le (Nat.mod_lt _ (List.length_pos_iff.2 hγ)).le]

variable {r : ℕ} [NeZero n] {C : Loop n}

/-- **The intervals of a splitting of a loop are pairwise disjoint** ([WL] Section
`sec:dressed-loops`(a)): for a loop read on a lattice with `r ≥ 1` times as many sites per
side. -/
theorem disjoint_interval_refinePath (S : ArcSplitting (refinePath r C.bonds) k) (hr : 0 < r)
    {i j : Fin k} (hij : i ≠ j) : (S.interval i).Disjoint (S.interval j) :=
  S.disjoint_interval (C.nodup_refinePath_bonds hr) hij

end Refine

end ArcSplitting

/-! ### The transports along the pieces -/

section GField

variable {N m : ℕ} {G : GaugeGroup N}

/-- The parallel transport along a concatenation of paths is the ordered product of the
transports along the paths ([WL], the transport `U(γ) = U(b₁) ⋯ U(b_k)` before
`eq:lattice-measure`). -/
theorem GField.hol_flatten (V : GField G m) (L : List (List (Bond m))) :
    V.hol L.flatten = (L.map V.hol).prod := by
  induction L with
  | nil => rfl
  | cons γ L ih => rw [List.flatten_cons, GField.hol_append, ih, List.map_cons, List.prod_cons]

/-- **The character of the transport along a cyclic path does not depend on where the reading
begins**: for a rotation `γ'` of `γ` (`γ ~r γ'`), `χ(U(γ)) = χ(U(γ'))` ([WL] Section
`sec:dressed-loops`(c) and `eq:pre-grouping`: the words are formed in the cyclic order of each
loop). -/
theorem Irrep.character_hol_eq_of_isRotated (π : Irrep G) (V : GField G m) {γ γ' : List (Bond m)}
    (h : γ ~r γ') : π.character (V.hol γ) = π.character (V.hol γ') := by
  obtain ⟨s, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, GField.hol_append, π.character_mul_comm,
    ← GField.hol_append, List.take_append_drop]

/-- **The character of the transport along a cyclic path does not depend on the bond at which the
reading begins**: `χ(U(γ))` is unchanged when `γ` is rotated ([WL] Section `sec:dressed-loops`(c)
and `eq:pre-grouping`: the words are formed in the cyclic order of each loop). -/
theorem Irrep.character_hol_rotate (π : Irrep G) (V : GField G m) (γ : List (Bond m)) (s : ℕ) :
    π.character (V.hol (γ.rotate s)) = π.character (V.hol γ) :=
  π.character_hol_eq_of_isRotated V (List.IsRotated.forall γ s)

end GField

end CoreLean.WilsonLoop
