module

public import CoreLean.WilsonLoop.Core.FamilyPlaces
public import CoreLean.WilsonLoop.Core.LoopWordIrrep

/-!
# The word of a family at the transports: the collapsed loops and the splitting of the loops

The word of a family `𝔅` of groups has two forms.  In [WL] `sec:dressed-loops`(c) it is the
product over the loops of the traces of the ordered products in which the transports `π_i(U(J))`
along the arcs `J` outside the intervals of `𝔅` alternate with the operators `A_{W,I}` at the
intervals `I` (`CoreLean.WilsonLoop.loopsWord` at the transports `Ensemble.arcTransport` of a
splitting of the loops, `CoreLean.WilsonLoop.ArcSplitting`).  In the expansion of the word
(`Core/LoopWordExpansion.lean`, `Core/FamilyPlaces.lean`) it is the word of the loops with the
intervals collapsed, at the transports `1` between the places: a fine bond outside the intervals
is one place, carrying its transport, and an interval is one place, carrying its operator.  This
file shows that the two agree.

The collapsed sequence `c` lists the leading positions of `c` (`CyclicArc.heads`); a leading
position stands for one position, if it is free, or for the arc which begins there
(`CyclicArc.collapsedToken`, `CyclicArc.leadArc`).  Read from its first leading position
(`CyclicArc.firstHead`), the sequence is the concatenation of the arcs which the leading positions
stand for (`CyclicArc.IsDisjointArcs.flatMap_toList_leadArc_heads`).  So the tokens split the loop
`γ c` at the arcs of `𝓘` on it (`CyclicArc.IsDisjointArcs.arcSplitting`, an instance of the
general `ArcSplitting.ofTokens`): its intervals are the bonds along the arcs of `𝓘`
(`CyclicArc.elems`), in the order of the loop, and its arcs outside the intervals are the runs of
free bonds between them.  The ordered product along the collapsed loop is then the ordered product
along the splitting (`ArcSplitting.prod_map_ofTokens`), and the two words agree
(`CyclicArc.IsDisjointArcs.loopsWord_one_collapsedFactor`).

## Main definitions

* `CoreLean.WilsonLoop.CyclicArc.collapsedToken`, `CoreLean.WilsonLoop.CyclicArc.leadArc`: a leading
  position stands for itself or for the arc which begins there.
* `CoreLean.WilsonLoop.CyclicArc.firstHead`: the first leading position of a sequence.
* `CoreLean.WilsonLoop.CyclicArc.arcsOn`: the arcs on a sequence, in the order of the sequence.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.arcSplitting`: the splitting of a loop at the arcs
  of a set of disjoint arcs; `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.arcTransport`: the
  transports `u(J)` along its arcs outside the arcs of the set.
* `CoreLean.WilsonLoop.CyclicArc.collapsedFactor`: the operators at the places of the collapsed
  loops: the transport of the bond at a free place, the operator of the arc at its first place.

## Main statements

* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.flatMap_toList_leadArc_heads`: the collapsed
  sequence, with each leading position replaced by the positions of its arc, is the sequence read
  from its first leading position;
  `CyclicArc.IsDisjointArcs.flatMap_collapsedToken_heads_elems`: the same
  for the elements of the loop.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.arcSplitting_interval`: the intervals of the
  splitting are the bonds along the arcs; `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.mem_arcsOn`:
  they are the arcs of `𝓘` on the loop.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.arcTransport_of_eq_empty`: without arcs, the
  transport along the one arc is the transport around the loop.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.prod_ofFn_collapsedFactor`: the product along a
  collapsed loop is the product along the splitting.
* `CoreLean.WilsonLoop.CyclicArc.IsDisjointArcs.loopsWord_one_collapsedFactor`: the word of the
  collapsed loops at the transports `1` is the word at the transports along the arcs of the
  splitting ([WL] `sec:dressed-loops`(c)).
* `CoreLean.WilsonLoop.IsArcFamily.familyLoopsWord_one_tprod_collapsedFactor`: the same for the
  word of the factors of a family, at elementary tensors.
* `CoreLean.WilsonLoop.Ensemble.loopsWord_one_collapsedFactor_eq_arcTransport`: for the loops of an
  ensemble, the word of the collapsed loops is the word at `Ensemble.arcTransport`;
  `CoreLean.WilsonLoop.Ensemble.loopsWord_one_collapsedFactor_hol`: with the transports along the
  intervals, it is the observable `W_𝒞`.

## Implementation notes

* The operators at the arcs are indexed by all the arcs, `B : ∀ I, 𝒜 I.1`; for a family with
  elementary insertions `Y_W = ⨂_I A_{W,I}`, `B I = A_{W,I}` for the member `W` of the interval
  `I`.  The word of a family with arbitrary insertions follows by multilinearity
  (`CoreLean.WilsonLoop.eq_familyLoopsWord_of_tprod`): the insertions are moved from the places of
  the splitting to the collapsed loops in `Core/FamilyInsertions.lean`
  (`CoreLean.WilsonLoop.IsArcFamily.familyLoopsWord_one_factorTensor`).
* The splitting reads the loop from its first leading position, so that no arc of `𝓘` contains
  the first bond of the reading.  [WL]'s words are normalised traces of the cyclic product,
  which do not depend on where the reading starts (for the observable,
  `CoreLean.WilsonLoop.Irrep.character_hol_rotate`); the results on words (`LoopWordIntegral`,
  `LoopWordContinuity`, the norm bounds) hold for every splitting, so this reading needs no
  comparison with another.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(a)–(c); Section
  `sec:localisation-expansion`, the expansion of the word, `lem:word-expansion`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

namespace CyclicArc

/-! ### The tokens of the collapsed sequences -/

section Tokens

variable {κ : Type*} {P : κ → ℕ} (𝓘 : Finset (Σ c, CyclicArc (P c)))

open scoped Classical in
/-- **The token of a position** `p` of the sequence `c`: the arc of `𝓘` which begins at `p`, if
there is one, and `p` itself otherwise.  At a leading position, it is what the position stands
for in the collapsed sequence. -/
noncomputable def collapsedToken (c : κ) (p : Fin (P c)) : Fin (P c) ⊕ CyclicArc (P c) :=
  if h : ∃ a, ⟨c, a⟩ ∈ 𝓘 ∧ a.start = p then .inr h.choose else .inl p

/-- **The arc of a position** `p` of the sequence `c`: the arc of `𝓘` which begins at `p`, if
there is one, and the arc of `p` alone otherwise. -/
noncomputable def leadArc (c : κ) (p : Fin (P c)) : CyclicArc (P c) :=
  (collapsedToken 𝓘 c p).elim (fun q ↦ ⟨q, 1, q.pos⟩) id

variable {𝓘} {c : κ}

/-- The token of a position is an arc of `𝓘` which begins there, or the position, at which no arc
of `𝓘` begins. -/
theorem collapsedToken_cases (p : Fin (P c)) :
    (∃ a, collapsedToken 𝓘 c p = .inr a ∧ ⟨c, a⟩ ∈ 𝓘 ∧ a.start = p) ∨
      (collapsedToken 𝓘 c p = .inl p ∧ ∀ a, ⟨c, a⟩ ∈ 𝓘 → a.start ≠ p) := by
  unfold collapsedToken
  split_ifs with h
  · exact .inl ⟨_, rfl, h.choose_spec⟩
  · exact .inr ⟨rfl, fun a ha he ↦ h ⟨a, ha, he⟩⟩

/-- The arc of a position begins there. -/
@[simp]
theorem leadArc_start (p : Fin (P c)) : (leadArc 𝓘 c p).start = p := by
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨a, ha, -, rfl⟩ | ⟨ha, -⟩ <;> simp [leadArc, ha]

/-- The positions which a position stands for are those of its arc. -/
theorem elim_collapsedToken (p : Fin (P c)) :
    (collapsedToken 𝓘 c p).elim (fun q ↦ [q]) toList = (leadArc 𝓘 c p).toList := by
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨a, ha, -⟩ | ⟨ha, -⟩
  · simp [leadArc, ha]
  · simp [leadArc, ha, toList]

/-- The arc of a position is nonempty. -/
theorem IsDisjointArcs.len_pos_leadArc (h : IsDisjointArcs 𝓘) (p : Fin (P c)) :
    0 < (leadArc 𝓘 c p).len := by
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨a, ha, haI, -⟩ | ⟨ha, -⟩
  · simpa [leadArc, ha] using h.len_pos _ haI
  · simp [leadArc, ha]

/-- Distinct positions have distinct tokens. -/
theorem collapsedToken_injective : Function.Injective (collapsedToken 𝓘 c) := fun p p' he ↦ by
  rw [← leadArc_start (𝓘 := 𝓘) p, ← leadArc_start (𝓘 := 𝓘) p', leadArc, leadArc, he]

/-- **The token of the first position of an arc** of a set of disjoint arcs is the arc. -/
theorem IsDisjointArcs.collapsedToken_start (h : IsDisjointArcs 𝓘) {a : CyclicArc (P c)}
    (ha : ⟨c, a⟩ ∈ 𝓘) :
    collapsedToken 𝓘 c a.start = .inr a := by
  rcases collapsedToken_cases (𝓘 := 𝓘) a.start with ⟨b, hb, hbI, hbs⟩ | ⟨-, hfree⟩
  · rw [hb, eq_of_heq (Sigma.mk.inj_iff.1 (h.eq_of_mem_places hbI ha
      (mem_places_mk.2 (hbs ▸ start_mem_positions (h.len_pos _ hbI)))
      (mem_places_mk.2 (start_mem_positions (h.len_pos _ ha))))).2]
  · exact absurd rfl (hfree a ha)

end Tokens

section FirstHead

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ} (𝓘 : Finset (Σ c, CyclicArc (P c)))

/-- **The first leading position** of the sequence `c`, and `P c` if it has none. -/
def firstHead (c : κ) : ℕ :=
  (List.finRange (P c)).findIdx fun p ↦ IsHead 𝓘 ⟨c, p⟩

/-- **The arcs on the sequence `c`**, in the order of their first positions. -/
noncomputable def arcsOn (c : κ) : List (CyclicArc (P c)) :=
  ((heads 𝓘 c).map (collapsedToken 𝓘 c)).filterMap Sum.getRight?

variable {𝓘} {c : κ}

theorem firstHead_le : firstHead 𝓘 c ≤ P c :=
  List.findIdx_le_length.trans_eq (List.length_finRange ..)

/-- The positions before the first leading position do not lead. -/
theorem not_isHead_of_lt_firstHead {p : Fin (P c)} (hp : p.1 < firstHead 𝓘 c) :
    ¬IsHead 𝓘 ⟨c, p⟩ := by
  simpa using List.not_of_lt_findIdx (p := fun p : Fin (P c) ↦ decide (IsHead 𝓘 ⟨c, p⟩)) hp

/-- **A nonempty sequence has a first leading position.** -/
theorem firstHead_lt (hP : 0 < P c) : firstHead 𝓘 c < P c := by
  refine (firstHead_le.lt_or_eq).resolve_right fun he ↦ ?_
  have : heads 𝓘 c = [] := List.filter_eq_nil_iff.2 fun p _ ↦ by
    simpa using not_isHead_of_lt_firstHead (𝓘 := 𝓘) (p := p) (by have := p.isLt; omega)
  exact hP.ne' (heads_eq_nil_iff.1 this)

/-- The first leading position leads. -/
theorem isHead_firstHead (h : firstHead 𝓘 c < P c) : IsHead 𝓘 ⟨c, ⟨firstHead 𝓘 c, h⟩⟩ := by
  have hw : firstHead 𝓘 c < (List.finRange (P c)).length := by simpa using h
  have := List.findIdx_getElem (p := fun p : Fin (P c) ↦ decide (IsHead 𝓘 ⟨c, p⟩)) (w := hw)
  change decide (IsHead 𝓘 ⟨c, (List.finRange (P c))[firstHead 𝓘 c]⟩) = true at this
  rw [List.getElem_finRange] at this
  exact of_decide_eq_true this

/-- Read from the first leading position, the leading positions are those of the sequence. -/
theorem filter_rotate_firstHead :
    ((List.finRange (P c)).rotate (firstHead 𝓘 c)).filter (fun p ↦ IsHead 𝓘 ⟨c, p⟩) =
      heads 𝓘 c := by
  have hnil : ((List.finRange (P c)).take (firstHead 𝓘 c)).filter
      (fun p ↦ IsHead 𝓘 ⟨c, p⟩) = [] := List.filter_eq_nil_iff.2 fun p hp ↦ by
    have : p.1 < firstHead 𝓘 c := by
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hp
      simp only [List.getElem_finRange, Fin.val_cast]
      omega
    simpa using not_isHead_of_lt_firstHead this
  rw [List.rotate_eq_drop_append_take (firstHead_le.trans_eq (List.length_finRange ..).symm),
    List.filter_append, hnil, List.append_nil, heads,
    ← List.take_append_drop (firstHead 𝓘 c) (List.finRange (P c)), List.filter_append, hnil,
    List.nil_append, List.take_append_drop]

/-- The token of a position which no arc covers is the position. -/
theorem IsDisjointArcs.collapsedToken_of_notMem (h : IsDisjointArcs 𝓘) {p : Fin (P c)}
    (hp : (⟨c, p⟩ : Σ c, Fin (P c)) ∉ 𝓘.biUnion places) : collapsedToken 𝓘 c p = .inl p := by
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨a, -, haI, rfl⟩ | ⟨hb, -⟩
  · exact absurd (mem_biUnion.2 ⟨_, haI, mem_places_mk.2 (start_mem_positions (h.len_pos _ haI))⟩)
      hp
  · exact hb

/-- Without arcs, the first leading position is `0`. -/
@[simp]
theorem firstHead_empty (c : κ) : firstHead (∅ : Finset (Σ c, CyclicArc (P c))) c = 0 :=
  Nat.eq_zero_of_not_pos fun h ↦ not_isHead_of_lt_firstHead (p := ⟨0, h.trans_le firstHead_le⟩) h
    (isHead_of_notMem (by simp))

/-- Without arcs, there is no arc on a sequence. -/
@[simp]
theorem arcsOn_empty (c : κ) : arcsOn (∅ : Finset (Σ c, CyclicArc (P c))) c = [] :=
  List.filterMap_eq_nil_iff.2 fun x hx ↦ by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    simp [collapsedToken]

/-- Each arc of `𝓘` on a sequence is listed once. -/
theorem nodup_arcsOn (c : κ) : (arcsOn 𝓘 c).Nodup :=
  ((nodup_heads 𝓘 c).map collapsedToken_injective).filterMap fun x x' _ hx hx' ↦ by
    cases x <;> cases x' <;> simp_all

end FirstHead

/-! ### The collapsed sequence is the sequence -/

section Flatten

variable {κ : Type*} [DecidableEq κ] {P : κ → ℕ} {𝓘 : Finset (Σ c, CyclicArc (P c))}
  (h : IsDisjointArcs 𝓘) {c : κ}
include h

/-- **Inside the arc of a position no position leads**: the positions `p + j`, `0 < j < len`, of
the arc of `p` are covered by an arc of `𝓘` which does not begin there. -/
theorem IsDisjointArcs.not_isHead_pos_leadArc (p : Fin (P c)) {j : ℕ} (hj₀ : 0 < j)
    (hj : j < (leadArc 𝓘 c p).len) : ¬IsHead 𝓘 ⟨c, (leadArc 𝓘 c p).pos j⟩ := by
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨a, ha, haI, -⟩ | ⟨ha, -⟩
  · simp only [leadArc, ha, Sum.elim_inr, id] at hj ⊢
    rw [h.isHead_iff haI (mem_places_mk.2 (pos_mem_positions hj)), head_mk]
    intro he
    have := injOn_pos (a := a) (mem_range.2 (hj₀.trans hj)) (mem_range.2 hj)
      ((pos_zero a).trans (Sigma.mk.inj_iff.1 he).2.eq)
    omega
  · simp [leadArc, ha] at hj
    omega

/-- **The position after the arc of a leading position leads**: if it is covered by an arc of
`𝓘`, that arc begins there, the arcs being disjoint. -/
theorem IsDisjointArcs.isHead_pos_len_leadArc {p : Fin (P c)} (hp : IsHead 𝓘 ⟨c, p⟩) :
    IsHead 𝓘 ⟨c, (leadArc 𝓘 c p).pos (leadArc 𝓘 c p).len⟩ := by
  set A := leadArc 𝓘 c p with hA
  have hℓ : 0 < A.len := h.len_pos_leadArc p
  by_cases hq : (⟨c, A.pos A.len⟩ : Σ c, Fin (P c)) ∈ 𝓘.biUnion places
  swap
  · exact isHead_of_notMem hq
  obtain ⟨⟨c', b⟩, hbI, hqb⟩ := mem_biUnion.1 hq
  obtain rfl : c = c' := fst_eq_of_mem_places hqb
  obtain ⟨i, hi, hbi⟩ := mem_positions.1 (mem_places_mk.1 hqb)
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · exact (h.isHead_iff hbI hqb).2 (by rw [head_mk, ← pos_zero, hbi])
  exfalso
  -- the position before is in `b` and in the arc of `p`
  have hmod : (b.start + (i - 1)) % P c = (A.start + (A.len - 1)) % P c := by
    have := Fin.ext_iff.1 hbi
    simp only [pos] at this
    refine Nat.ModEq.add_right_cancel' 1 ?_
    rw [Nat.ModEq, show b.start + (i - 1) + 1 = b.start + i by omega,
      show A.start.1 + (A.len - 1) + 1 = A.start + A.len by omega, this]
  have hqA : (⟨c, A.pos (A.len - 1)⟩ : Σ c, Fin (P c)) ∈ places ⟨c, b⟩ :=
    mem_places_mk.2 (mem_positions.2 ⟨i - 1, by omega, Fin.ext hmod⟩)
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨a, ha, haI, -⟩ | ⟨ha, hfree⟩
  · have hAa : A = a := by simp [hA, leadArc, ha]
    rw [hAa] at hqA hbi hℓ
    obtain rfl : a = b := eq_of_heq (Sigma.mk.inj_iff.1 (h.eq_of_mem_places haI hbI
      (mem_places_mk.2 (pos_mem_positions (by omega))) hqA)).2
    -- `a.pos i = a.pos a.len` with `0 < i < a.len ≤ P c` is impossible
    have hdvd : P c ∣ a.len - i := (Nat.modEq_iff_dvd' hi.le).1
      (Nat.ModEq.add_left_cancel' a.start (Fin.ext_iff.1 hbi))
    have := Nat.le_of_dvd (by omega) hdvd
    have := a.len_le
    omega
  · -- `p` is free, and the arc of `p` is `p` alone
    have hp' : (⟨c, p⟩ : Σ c, Fin (P c)) ∉ 𝓘.biUnion places := by
      rcases hp with hp | ⟨⟨c'', a⟩, haI, he⟩
      · exact hp
      · obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
        exact absurd (eq_of_heq he) (hfree a haI)
    have hA1 : A.pos (A.len - 1) = p := by
      simp [hA, leadArc, ha]
    exact hp' (mem_biUnion.2 ⟨_, hbI, hA1 ▸ hqA⟩)

/-- The positions of the arc of a leading position which lead: the position itself. -/
theorem IsDisjointArcs.filter_toList_leadArc {p : Fin (P c)} (hp : IsHead 𝓘 ⟨c, p⟩) :
    (leadArc 𝓘 c p).toList.filter (fun q ↦ IsHead 𝓘 ⟨c, q⟩) = [p] := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (h.len_pos_leadArc p).ne'
  rw [toList, hm, List.range_succ_eq_map, List.map_cons, List.filter_cons, pos_zero,
    leadArc_start, List.map_map]
  simp only [hp, decide_true, ↓reduceIte, List.cons.injEq, true_and]
  refine List.filter_eq_nil_iff.2 fun q hq ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
  simpa using h.not_isHead_pos_leadArc p (Nat.succ_pos j) (by simp at hj; omega)

/-- **The collapsed sequence is the sequence** ([WL] `sec:dressed-loops`(b), (c)): replacing each
leading position by the positions of its arc, in order, gives the sequence read from its first
leading position. -/
theorem IsDisjointArcs.flatMap_toList_leadArc_heads (c : κ) :
    (heads 𝓘 c).flatMap (fun p ↦ (leadArc 𝓘 c p).toList) =
      (List.finRange (P c)).rotate (firstHead 𝓘 c) := by
  rcases Nat.eq_zero_or_pos (P c) with hP | hP
  · simp [heads_eq_nil_iff.2 hP, List.eq_nil_of_length_eq_zero (l := List.finRange (P c))
      (by simp [hP])]
  have hs := firstHead_lt (𝓘 := 𝓘) hP
  rw [← filter_rotate_firstHead]
  refine List.flatMap_filter_eq_self ?_ fun j hj hjh ↦ ?_
  · intro a ha
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)] at ha
    obtain rfl := Option.some.inj ha
    simpa [List.getElem_rotate_finRange, Nat.mod_eq_of_lt hs] using isHead_firstHead hs
  have hRl : ((List.finRange (P c)).rotate (firstHead 𝓘 c)).length = P c := by simp
  generalize hx : ((List.finRange (P c)).rotate (firstHead 𝓘 c))[j] = x at hjh ⊢
  have hxh : IsHead 𝓘 ⟨c, x⟩ := of_decide_eq_true hjh
  have hxv : (x : ℕ) = (j + firstHead 𝓘 c) % P c := by rw [← hx, List.getElem_rotate_finRange]
  rw [h.filter_toList_leadArc hxh]
  have hB {i : ℕ} (hi₀ : 0 < i) (hi : i < (leadArc 𝓘 c x).len) :
      ¬IsHead 𝓘 ⟨c, (leadArc 𝓘 c x).pos i⟩ :=
    h.not_isHead_pos_leadArc x hi₀ hi
  have hnext := h.isHead_pos_len_leadArc hxh
  have hAs := leadArc_start (𝓘 := 𝓘) x
  generalize leadArc 𝓘 c x = A at hB hnext hAs ⊢
  have hposv (i : ℕ) : (A.pos i : ℕ) = (j + i + firstHead 𝓘 c) % P c := by
    simp only [pos, hAs, hxv, Nat.mod_add_mod]
    congr 1
    omega
  have hpos (i : ℕ) (hi : j + i < ((List.finRange (P c)).rotate (firstHead 𝓘 c)).length) :
      ((List.finRange (P c)).rotate (firstHead 𝓘 c))[j + i] = A.pos i :=
    Fin.ext (by rw [List.getElem_rotate_finRange, hposv])
  -- the arc of `x` does not run past the end of the reading, where the first head is
  have hwrap : j + A.len ≤ P c := by
    by_contra hlt
    have he : A.pos (P c - j) = ⟨firstHead 𝓘 c, hs⟩ := Fin.ext <| by
      rw [hposv, show j + (P c - j) + firstHead 𝓘 c = firstHead 𝓘 c + P c by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    exact hB (i := P c - j) (by omega) (by omega) (he ▸ isHead_firstHead hs)
  refine ⟨List.prefix_iff_getElem.2 ⟨by simp; omega, fun i hi ↦ ?_⟩, rfl, fun a ha ↦ ?_⟩
  · rw [getElem_toList, List.getElem_drop, hpos]
  · rw [length_toList, List.head?_drop] at ha
    rcases Nat.lt_or_ge (j + A.len) (P c) with hlt | hge
    · rw [List.getElem?_eq_getElem (by omega), Option.mem_some_iff] at ha
      rw [← ha, hpos _ (by omega)]
      exact decide_eq_true hnext
    · rw [List.getElem?_eq_none (by omega)] at ha
      cases ha

/-- **The collapsed sequence is the sequence**, in tokens: replacing each token of the collapsed
sequence by its positions gives the sequence read from its first leading position. -/
theorem IsDisjointArcs.flatMap_collapsedToken_heads (c : κ) :
    ((heads 𝓘 c).map (collapsedToken 𝓘 c)).flatMap (Sum.elim (fun q ↦ [q]) toList) =
      (List.finRange (P c)).rotate (firstHead 𝓘 c) := by
  rw [List.flatMap_map, ← h.flatMap_toList_leadArc_heads c]
  exact List.flatMap_congr fun p _ ↦ elim_collapsedToken p

/-- **The arcs on a sequence are the arcs of `𝓘` on it.** -/
theorem IsDisjointArcs.mem_arcsOn {a : CyclicArc (P c)} : a ∈ arcsOn 𝓘 c ↔ ⟨c, a⟩ ∈ 𝓘 := by
  simp only [arcsOn, List.mem_filterMap, List.mem_map, mem_heads]
  refine ⟨?_, fun ha ↦ ⟨_, ⟨a.start, isHead_head ha, h.collapsedToken_start ha⟩, rfl⟩⟩
  rintro ⟨_, ⟨p, -, rfl⟩, ht⟩
  rcases collapsedToken_cases (𝓘 := 𝓘) p with ⟨b, hb, hbI, -⟩ | ⟨hb, -⟩ <;> rw [hb] at ht
  · simpa [Option.some.inj ht] using hbI
  · cases ht

end Flatten

/-! ### The splitting of the loops at a set of disjoint arcs -/

section Splitting

variable {κ : Type*} [DecidableEq κ] {β : Type*} {γ : κ → List β}
  {𝓘 : Finset (Σ c, CyclicArc (γ c).length)} (h : IsDisjointArcs 𝓘)
include h

/-- **The loop read through its collapsed sequence**: replacing each free position of the
collapsed loop by the element of the loop there, and each arc by the elements along it, gives the
loop read from its first leading position. -/
theorem IsDisjointArcs.flatMap_collapsedToken_heads_elems (c : κ) :
    ((heads 𝓘 c).map (collapsedToken 𝓘 c)).flatMap
        (Sum.elim (fun p ↦ [(γ c).get p]) (elems (γ c))) =
      (γ c).rotate (firstHead 𝓘 c) := by
  have : Sum.elim (fun p ↦ [(γ c).get p]) (elems (γ c)) =
      fun x ↦ (Sum.elim (fun q ↦ [q]) toList x).map (γ c).get := by
    funext x
    cases x <;> simp [elems_eq_map_get]
  rw [this, ← List.map_flatMap, h.flatMap_collapsedToken_heads, List.map_rotate,
    List.map_get_finRange]

/-- **The splitting of a loop at a set of disjoint arcs** ([WL] `sec:dressed-loops`(c)): the loop
`γ c`, read from its first leading position, splits into the arcs `J_j` of the elements outside
the arcs of `𝓘` and the intervals `I_j`, the elements along the arcs of `𝓘` on the loop, in their
order along the loop. -/
noncomputable def IsDisjointArcs.arcSplitting (c : κ) : ArcSplitting (γ c) (arcsOn 𝓘 c).length :=
  .ofTokens (firstHead 𝓘 c) ((heads 𝓘 c).map (collapsedToken 𝓘 c)) (fun p ↦ [(γ c).get p])
    (elems (γ c))
    (h.flatMap_collapsedToken_heads_elems c)

@[simp]
theorem IsDisjointArcs.arcSplitting_start (c : κ) : (h.arcSplitting c).start = firstHead 𝓘 c :=
  rfl

/-- **The intervals of the splitting are the elements along the arcs** of `𝓘` on the loop, in
their order along the loop. -/
@[simp]
theorem IsDisjointArcs.arcSplitting_interval (c : κ) (j : Fin (arcsOn 𝓘 c).length) :
    (h.arcSplitting c).interval j = elems (γ c) (arcsOn 𝓘 c)[j] :=
  rfl

variable {𝒳 : κ → Type*} [∀ c, Monoid (𝒳 c)]

/-- **The transports along the arcs of the splitting** ([WL] `sec:dressed-loops`(c): the
transport `π_i(U(J))` along an arc `J` outside the intervals, `U(J)` the product of the transports
along its fine bonds): on the loop `c`, the transport `u(J_j)` (`ArcSplitting.arcTransport`), the
ordered product of the values `u_c(b)` of the elements `b` of the `j`-th arc `J_j` of the splitting
of the loop at the arcs of `𝓘`. -/
noncomputable def IsDisjointArcs.arcTransport (u : ∀ c, β → 𝒳 c) (c : κ)
    (j : Fin ((arcsOn 𝓘 c).length + 1)) : 𝒳 c :=
  (h.arcSplitting c).arcTransport (u c) j

theorem IsDisjointArcs.arcTransport_apply (u : ∀ c, β → 𝒳 c) (c : κ)
    (j : Fin ((arcsOn 𝓘 c).length + 1)) :
    h.arcTransport u c j = (h.arcSplitting c).arcTransport (u c) j :=
  rfl

/-- **Without arcs, the transport along the arc is the transport around the loop**: for `𝓘 = ∅`
the splitting has one arc, the loop read from its first position, and its transport is the
ordered product `u(γ_c)` of the values along the loop. -/
theorem IsDisjointArcs.arcTransport_of_eq_empty (h𝓘 : 𝓘 = ∅) (u : ∀ c, β → 𝒳 c) (c : κ)
    (j : Fin ((arcsOn 𝓘 c).length + 1)) : h.arcTransport u c j = ((γ c).map (u c)).prod := by
  subst h𝓘
  obtain rfl : j = 0 := Fin.ext <| by
    rw [Fin.val_zero]
    have := j.isLt
    simp only [arcsOn_empty, List.length_nil] at this
    omega
  have hS := (h.arcSplitting c).rotate_eq
  rw [arcSplitting_start, firstHead_empty, List.rotate_zero,
    List.ofFn_eq_nil_iff.2 (by simp), List.flatten_nil, List.append_nil] at hS
  rw [arcTransport, ArcSplitting.arcTransport, ← hS]

end Splitting

/-! ### The word of the collapsed loops -/

section Word

variable {κ : Type*} [DecidableEq κ] {β : Type*} {γ : κ → List β} {𝒳 : κ → Type*}

variable (𝓘 : Finset (Σ c, CyclicArc (γ c).length)) in
/-- **The factors at the places of the collapsed loops**: at a place which leads at a free
position, the value `u` of the element of the loop there (in [WL], the transport along the fine
bond); at a place which leads at the first position of an arc, the value `B` of the arc (the
operator of the insertion at the interval). -/
noncomputable def collapsedFactor (u : ∀ c, β → 𝒳 c) (B : ∀ I : Σ c, CyclicArc (γ c).length, 𝒳 I.1)
    (i : Σ c, Fin (heads 𝓘 c).length) : 𝒳 i.1 :=
  (collapsedToken 𝓘 i.1 ((heads 𝓘 i.1)[i.2])).elim (fun p ↦ u i.1 ((γ i.1).get p))
    fun a ↦ B ⟨i.1, a⟩

variable {𝓘 : Finset (Σ c, CyclicArc (γ c).length)} (h : IsDisjointArcs 𝓘)
  (u : ∀ c, β → 𝒳 c) (B : ∀ I : Σ c, CyclicArc (γ c).length, 𝒳 I.1)
include h

/-- At a place which leads at a free position, the factor is the value of the element there. -/
theorem IsDisjointArcs.collapsedFactor_of_notMem {c : κ} {i : Fin (heads 𝓘 c).length}
    (hi : (⟨c, (heads 𝓘 c)[i]⟩ : Σ c, Fin (γ c).length) ∉ 𝓘.biUnion places) :
    collapsedFactor 𝓘 u B ⟨c, i⟩ = u c ((γ c).get (heads 𝓘 c)[i]) := by
  rw [collapsedFactor, h.collapsedToken_of_notMem hi]
  rfl

/-- At a place which leads at the first position of an arc, the factor is the value of the arc. -/
theorem IsDisjointArcs.collapsedFactor_of_mem {c : κ} {i : Fin (heads 𝓘 c).length}
    {a : CyclicArc (γ c).length} (ha : ⟨c, a⟩ ∈ 𝓘) (hi : (heads 𝓘 c)[i] = a.start) :
    collapsedFactor 𝓘 u B ⟨c, i⟩ = B ⟨c, a⟩ := by
  simp [collapsedFactor, hi, h.collapsedToken_start ha]

/-- **The product along a collapsed loop is the product along the splitting**: the product of the
factors at the places of the collapsed loop `c` is `u(J_0) B(I_1) u(J_1) ⋯ B(I_k) u(J_k)`, with
the products `u(J)` of the values along the arcs of the splitting outside the arcs of `𝓘`. -/
theorem IsDisjointArcs.prod_ofFn_collapsedFactor [∀ c, Monoid (𝒳 c)] (c : κ) :
    (List.ofFn fun i : Fin (heads 𝓘 c).length ↦ collapsedFactor 𝓘 u B ⟨c, i⟩).prod =
      h.arcTransport u c 0 *
        (List.ofFn fun j ↦ B ⟨c, (arcsOn 𝓘 c)[j]⟩ * h.arcTransport u c j.succ).prod := by
  have key := ArcSplitting.prod_map_ofTokens (firstHead 𝓘 c) ((heads 𝓘 c).map (collapsedToken 𝓘 c))
    (fun p ↦ [(γ c).get p]) (elems (γ c)) (h.flatMap_collapsedToken_heads_elems c) (u c)
    fun a ↦ B ⟨c, a⟩
  simp only [List.map_cons, List.map_nil, List.prod_singleton, List.map_map] at key
  rw [← List.ofFn_getElem_eq_map] at key
  exact key

end Word

/-! ### The word of the collapsed loops is the word of the splitting -/

section LoopsWord

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {β : Type*} {γ : κ → List β} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {𝓘 : Finset (Σ c, CyclicArc (γ c).length)}
  (h : IsDisjointArcs 𝓘) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (u : ∀ c, β → 𝒜 c)
  (B : ∀ I : Σ c, CyclicArc (γ c).length, 𝒜 I.1)

/-- **The word of the collapsed loops is the word of [WL]** (`sec:dressed-loops`(c)): the word of
the loops with the arcs of `𝓘` collapsed, at the transports `1` between the places and at the
factors `collapsedFactor`, the transport `u` of the bond at a free place and the operator `B` of
the arc at its first place, is the word in which the transports along the arcs outside the arcs of
`𝓘` alternate with the operators at the arcs, for the splitting of the loops at `𝓘`. -/
theorem IsDisjointArcs.loopsWord_one_collapsedFactor :
    loopsWord τ 1 (collapsedFactor 𝓘 u B) =
      loopsWord τ (h.arcTransport u) fun p ↦ B ⟨p.1, (arcsOn 𝓘 p.1)[p.2]⟩ := by
  simp only [loopsWord_apply]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [loopWord_apply, Pi.one_apply, one_mul, mul_one]
  rw [h.prod_ofFn_collapsedFactor]

end LoopsWord

end CyclicArc

/-! ### The word of a family -/

section Family

open CyclicArc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {β : Type*} {γ : κ → List β} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝔅 : Finset Q}

/-- **The word of the factors of a family is the word of [WL]** (`sec:dressed-loops`(c)): the word
of the loops with the intervals of the members collapsed, contracted with elementary tensors of
the factors of the family (`familyFactors`, on their places `familyFactorPlaces`: the transport
`u` of the bond at a free place, the operators `B I` at the intervals of a member) is the word in
which the transports along the arcs outside the intervals alternate with the operators at the
intervals.  This is the link between the expansion of the word in `Core/LoopWordExpansion.lean`
and the words of [WL]. -/
theorem IsArcFamily.familyLoopsWord_one_tprod_collapsedFactor (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (u : ∀ c, β → 𝒜 c) (B : ∀ I : Σ c, CyclicArc (γ c).length, 𝒜 I.1) :
    familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅) (familyFactors ints 𝔅)
        (fun a ↦ ⨂ₜ[𝕜] p : familyFactorPlaces ints 𝔅 a, collapsedFactor (𝔅.biUnion ints) u B p) =
      loopsWord τ (h.isDisjointArcs.arcTransport u)
        fun p ↦ B ⟨p.1, (arcsOn (𝔅.biUnion ints) p.1)[p.2]⟩ :=
  (familyLoopsWord_tprod τ 1 h.indexedPartition _).trans
    (h.isDisjointArcs.loopsWord_one_collapsedFactor τ u B)

end Family

/-! ### The loops of an ensemble -/

namespace Ensemble

open CyclicArc

open scoped Matrix.Norms.L2Operator

variable {N n r : ℕ} {G : GaugeGroup N} (E : Ensemble n G) (V : GField G (r * n))
  {𝓘 : Finset (Σ c : Fin E.loops.length, CyclicArc (refinePath r (E.loops[c]'c.2).1.bonds).length)}
  (h : IsDisjointArcs 𝓘)

/-- **The word of the collapsed loops of an ensemble is the word at the transports along the
arcs** ([WL] `sec:dressed-loops`(c)): with the transports `π_c(U(b))` along the fine bonds at the
free places and operators `B I` at the arcs of a set `𝓘` of disjoint arcs, the word of the loops
with the arcs collapsed is the word with the transports `π_c(U(J))` along the arcs of the loops
outside the arcs of `𝓘` (`Ensemble.arcTransport`) and the operators at the arcs. -/
theorem loopsWord_one_collapsedFactor_eq_arcTransport
    (B : ∀ I : Σ c : Fin E.loops.length, CyclicArc (refinePath r E.loops[c].1.bonds).length,
      Matrix (Fin E.loops[I.1].2.dim) (Fin E.loops[I.1].2.dim) ℂ) :
    loopsWord (𝒜 := fun c : Fin E.loops.length ↦
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ) (fun _ ↦ ntrL) 1
      (collapsedFactor 𝓘 (fun c b ↦ (E.loops[c].2.toHom (V.val b) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) B) =
      loopsWord (fun _ ↦ ntrL) (E.arcTransport h.arcSplitting V)
        fun p ↦ B ⟨p.1, (arcsOn 𝓘 p.1)[p.2]⟩ := by
  rw [h.loopsWord_one_collapsedFactor, E.arcTransport_eq_arcSplitting_arcTransport]
  rfl

include h in
/-- **The word of the collapsed loops at the transports is the observable**: with the transports
along the fine bonds at the free places and along the arcs at the arcs, the word of the loops of
an ensemble with the arcs of `𝓘` collapsed is `W_𝒞(U) = Π_i χ_i(U(C_i))`
([WL] `eq:ensemble-observable`). -/
theorem loopsWord_one_collapsedFactor_hol :
    loopsWord (𝒜 := fun c : Fin E.loops.length ↦
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ) (fun _ ↦ ntrL) 1
      (collapsedFactor 𝓘 (fun c b ↦ (E.loops[c].2.toHom (V.val b) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ))
        fun I ↦ (E.loops[I.1].2.toHom (V.hol (elems _ I.2)) :
          Matrix (Fin E.loops[I.1].2.dim) (Fin E.loops[I.1].2.dim) ℂ)) =
      E.observable r V := by
  refine (E.loopsWord_one_collapsedFactor_eq_arcTransport V h _).trans <|
    .trans ?_ (E.loopsWord_arcTransport_intervalTransport h.arcSplitting V)
  refine congrArg (loopsWord (fun _ ↦ ntrL) (E.arcTransport h.arcSplitting V)) (funext fun p ↦ ?_)
  simp only [intervalTransport, h.arcSplitting_interval]

end Ensemble

end CoreLean.WilsonLoop
