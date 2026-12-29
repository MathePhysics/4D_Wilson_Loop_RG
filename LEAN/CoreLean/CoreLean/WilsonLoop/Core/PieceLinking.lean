module

public import CoreLean.WilsonLoop.Core.ConnectedPieces
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.PieceClusters
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.Linkings

/-!
# The domains of a piece — `lem:piece-domain`

The index domain `Y_ι` of a piece of a term (`Cubes.indexDomain`) is connected up to gaps of two
layers only, while the exponentiation of the operation needs connected unions of cubes.  The
*members* of the piece are the set `X'` of its term and its clusters.  *Linkings* are the smallest
sets of connected unions of a bounded number of cubes in `Y_ι^{∼3}` which join all members to one
connected union `Y_λ`, the *domain* of the linking.  This file proves the parts (i)–(iii) of the
Core's lemma (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:piece-domain`); the covariance (iv) is
in `CoreLean.WilsonLoop.Core.PieceSymmetry`.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.PieceGeometry`: what the lemma uses of the components and of the
  reading set.
* `Cubes.passage`: the set `D` of the cubes of the index domain in no member.
* `Cubes.pieceMembers`: the set `𝒩` of the members.
* `Cubes.pieceLinkings`: the set `𝔏` of the linkings.
* `CubeGrid.pieceCount`: the number `q` of `lem:term-pieces`(iii).

## Main statements

* `Cubes.PieceGeometry.indexDomain_eq`, `Cubes.PieceGeometry.pieceLinkings_nonempty_and_card_le`:
  part (i).
* `Cubes.PieceGeometry.linkedUnion_spec`, `Cubes.PieceGeometry.exists_near_component`,
  `Cubes.PieceGeometry.inter_linkedUnion_nonempty`: part (ii).
* `CubeGrid.linSize_linkedUnion_le`, `CubeGrid.lt_pieceCount`: part (iii).

## Implementation notes

* **Links.**  The Core links two members by a chain whose cubes other than the ends lie in the
  passage up to the gaps.  Here a link is any connected union of at most `416 R + 120` cubes of
  `Y_ι^{∼3}` which meets two different members (`SimpleGraph.IsLink`).  The parts (i)–(iv) hold as
  stated by the Core, and the set of the linkings is a function of the sets of the piece alone.
* **The width in (ii).**  A component which the last domain meets has a cube within `R / 4 + 17`
  steps of a member, so that at most `R / 4 + 16` cubes lie strictly between; the Core has "within
  `R / 4 + 16` cubes".  Our steps are three across the layers of `X^{∼3}`, three for the
  enlargements of the domains, and `R / 4 + 11` from a cube of the extra part to a cube of `X'`:
  `R / 4 + 10` inside a set `Q(Δ₀)`, a product of intervals of at most `R / 4 + 11` cubes, and one
  if the cube only touches this set.  The part is used with `R` steps.
* **Three expansions.**  The parts hold for `r` expansions; only the last statement of (ii) needs
  `r ≤ 3`, the width of the gaps then being three steps at most.

## References

* Core, `lem:piece-domain`, `def:term-pieces`, `lem:term-pieces`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ] {X J : κ → Finset (Fin 4 → ZMod m)}
  {P₀ S : Finset (Fin 4 → ZMod m)} {σ T : ℕ → Finset (Fin 4 → ZMod m)}
  {a b c d : Fin 4 → ZMod m} {R r : ℕ}

/-! ### Chains -/

/-- The shortest chain across a gap of the width `k` lies in the neighbourhood of the width `k`. -/
theorem Near.chainIn {Y : Finset (Fin 4 → ZMod m)} {k : ℕ} (h : Near k a b) (ha : a ∈ Y) :
    (wallGraph (ZMod m)).ChainIn (enlargeIter k Y) (4 * k + 1) a b := by
  obtain ⟨L, hL, haL, hbL, hcard, hnear⟩ := exists_chain_of_near h
  exact ⟨L, ⟨hL, hcard, fun x hx ↦ mem_enlargeIter.2 ⟨a, ha, hnear x hx⟩⟩, haL, hbL⟩

/-! ### The setting -/

/-- **The geometry of the components and of the reading set** which `lem:piece-domain` of the Core
uses, for components `X k`, their inner sets `J k`, the set `P₀ = X'` of the term, and the extra
part `S = S_T` of its reading set; `R = R_n` is the number of the cubes in the side of a cube of
`𝗋_n`. -/
structure PieceGeometry (X J : κ → Finset (Fin 4 → ZMod m)) (P₀ S : Finset (Fin 4 → ZMod m))
    (R : ℕ) : Prop where
  /-- The set of the term is connected. -/
  isConn_term : IsConn P₀
  /-- The components are connected. -/
  isConn_component : ∀ k, IsConn (X k)
  /-- Different sets `X^{∼3}` are separated by at least three layers of cubes. -/
  separated : Pairwise fun k l ↦
    ∀ c ∈ enlargeIter 3 (X k), ∀ d ∈ enlargeIter 3 (X l), ¬Near 3 c d
  /-- The sets `X^{∼3}` are products of four intervals of at most `100 R + 6` cubes, so that two of
  their cubes are joined by a chain of at most `400 R + 27` of them. -/
  chain_component : ∀ k, ∀ c ∈ enlargeIter 3 (X k), ∀ d ∈ enlargeIter 3 (X k),
    (wallGraph (ZMod m)).ChainIn (enlargeIter 3 (X k)) (400 * R + 27) c d
  /-- A cube of the extra part is joined to the set of the term in the reading set. -/
  chain_extra : ∀ s ∈ S, ∃ p ∈ P₀, (wallGraph (ZMod m)).ChainIn (P₀ ∪ S) (416 * R + 65) s p
  /-- If the extra part comes within three steps of a set `X^{∼3}`, then some cube of the reading
  set within three steps of `X^{∼3}` lies in the set of the term or in a set `Q(Δ₀)` of the range of
  a boundary term, or touches one, so that a shorter chain joins it to the set of the term (the
  Core, in the proof of (i): "a connected component of `D` which contains a set `X^{∼3}` and a cube
  of `S_T` contains a cube of a set `Q(Δ₀)` within three layers of `X^{∼3}`").  It is not asserted
  of every cube of the extra part there. -/
  chain_extra_of_near : ∀ k, (∃ c ∈ enlargeIter 3 (X k), ∃ s ∈ S, Near 3 c s) →
    ∃ c ∈ enlargeIter 3 (X k), ∃ s, Near 3 c s ∧
      ∃ p ∈ P₀, (wallGraph (ZMod m)).ChainIn (P₀ ∪ S) (R + 49) s p ∧ Near (R / 4 + 11) s p
  /-- The sets `J_X` lie at least `R` cubes inside the sets `X^{∼3}`. -/
  gap : ∀ k, ∀ c ∈ J k, ∀ d ∉ enlargeIter 3 (X k), ¬Near R c d

omit [Fintype κ] in
theorem PieceGeometry.disjoint (h : PieceGeometry X J P₀ S R) :
    Pairwise fun k l ↦ Disjoint (enlarge (enlargeIter 3 (X k))) (enlargeIter 3 (X l)) :=
  fun k l hkl ↦ disjoint_left.2 fun d hd hdl ↦ by
    obtain ⟨c, hc, hcd⟩ := mem_enlarge.1 hd
    exact h.separated hkl c hc d hdl (hcd.mono (by omega))

/-! ### The members and the domains -/

/-- **The set `D`** (Core, `lem:piece-domain`): the union of the sets `X^{∼3}` of the components of
the piece and of the extra part. -/
def passage (X : κ → Finset (Fin 4 → ZMod m)) (P₀ S : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) (r : ℕ) : Finset (Fin 4 → ZMod m) :=
  meetingUnion X (fun k ↦ enlargeIter 3 (X k)) (pieceDomain X (P₀ ∪ S) σ r) ∪ S

/-- **The set `𝒩`** (Core, `lem:piece-domain`): the set of the term and the clusters. -/
noncomputable def pieceMembers (P₀ : Finset (Fin 4 → ZMod m))
    (σ T : ℕ → Finset (Fin 4 → ZMod m)) (r : ℕ) : Finset (Finset (Fin 4 → ZMod m)) :=
  insert P₀ ((range r).biUnion fun i ↦ components (σ i ∪ T i))

omit [NeZero m] in
theorem mem_pieceMembers {P : Finset (Fin 4 → ZMod m)} :
    P ∈ pieceMembers P₀ σ T r ↔ P = P₀ ∨ ∃ i < r, P ∈ components (σ i ∪ T i) := by
  simp [pieceMembers]

omit [Fintype κ] in
theorem PieceGeometry.isConn_of_mem_pieceMembers (h : PieceGeometry X J P₀ S R)
    {P : Finset (Fin 4 → ZMod m)} (hP : P ∈ pieceMembers P₀ σ T r) : IsConn P := by
  obtain rfl | ⟨i, -, hP⟩ := mem_pieceMembers.1 hP
  exacts [h.isConn_term, isConn_of_mem_components hP]

/-- **The index domain is the union of `D` and of the members of `𝒩`** (Core,
`lem:piece-domain`(i)). -/
theorem PieceGeometry.indexDomain_eq (h : PieceGeometry X J P₀ S R)
    (hT : ∀ i < r, IsMinimalJoin X J (σ i) (T i)) :
    indexDomain X (P₀ ∪ S) σ r = passage X P₀ S σ r ∪ (pieceMembers P₀ σ T r).biUnion id := by
  have hreach : ∀ i < r, ∀ c ∈ T i, c ∈ passage X P₀ S σ r := fun i hi c hc ↦ by
    obtain ⟨k, -, hck⟩ := mem_biUnion.1 ((hT i hi).subset hc)
    refine mem_union_left _ (mem_meetingUnion.2 ⟨k, ?_, hck⟩)
    have hne := ((hT i hi).inter_enlarge_nonempty h.disjoint hc hck).mono
      (inter_subset_inter Subset.rfl
        (enlarge_mono (subset_union_right (s₁ := pieceDomain X (P₀ ∪ S) σ i))))
    exact (nonempty_inter_pieceDomain_succ hne).mono
      (inter_subset_inter Subset.rfl (pieceDomain_mono (Nat.succ_le_of_lt hi)))
  ext c
  simp only [mem_indexDomain, mem_union, mem_biUnion, id, mem_pieceMembers]
  constructor
  · rintro ((hc | hc) | ⟨i, hi, hc⟩ | ⟨k, hk, hc⟩)
    · exact .inr ⟨P₀, .inl rfl, hc⟩
    · exact .inl (mem_union_right _ hc)
    · have hcU : c ∈ σ i ∪ T i := mem_union_left _ hc
      exact .inr ⟨_, .inr ⟨i, hi, mem_components.2 ⟨c, hcU, rfl⟩⟩, self_mem_component hcU⟩
    · exact .inl (mem_union_left _ (mem_meetingUnion.2 ⟨k, hk, hc⟩))
  · have hpass : c ∈ passage X P₀ S σ r → (c ∈ P₀ ∨ c ∈ S) ∨ (∃ i < r, c ∈ σ i) ∨
        ∃ k, (X k ∩ pieceDomain X (P₀ ∪ S) σ r).Nonempty ∧ c ∈ enlargeIter 3 (X k) := fun hc ↦ by
      obtain hc | hc := mem_union.1 hc
      · exact .inr (.inr (mem_meetingUnion.1 hc))
      · exact .inl (.inr hc)
    rintro (hc | ⟨P, rfl | ⟨i, hi, hP⟩, hc⟩)
    · exact hpass hc
    · exact .inl (.inl hc)
    · obtain hc | hc := mem_union.1 (subset_of_mem_components hP hc)
      · exact .inr (.inl ⟨i, hi, hc⟩)
      · exact hpass (hreach i hi c hc)

/-! ### The links -/

/-- The links of a piece: connected unions of at most `416 R + 120` cubes of `Y_ι^{∼3}`, which
contains the shortest chains across the gaps of the index domain (Core, `lem:piece-domain`). -/
def pieceLinkGraph (X : κ → Finset (Fin 4 → ZMod m)) (P₀ S : Finset (Fin 4 → ZMod m))
    (σ : ℕ → Finset (Fin 4 → ZMod m)) (r R : ℕ) : SimpleGraph (Finset (Fin 4 → ZMod m)) :=
  (wallGraph (ZMod m)).linkGraph (enlargeIter 3 (indexDomain X (P₀ ∪ S) σ r)) (416 * R + 120)

section Links

variable (h : PieceGeometry X J P₀ S R)

/-- `y` belongs to the member `P`: it lies in `P`, or in the extra part, which belongs to the set of
the term. -/
private def BelongsTo (P₀ S : Finset (Fin 4 → ZMod m)) (y : Fin 4 → ZMod m)
    (P : Finset (Fin 4 → ZMod m)) : Prop :=
  y ∈ P ∨ (y ∈ S ∧ P = P₀)

/-- `y` is tied to the member `P`: it belongs to `P`, or it lies in a set `X^{∼3}` which is within
three steps of a cube which belongs to `P`. -/
private def IsTied (X : κ → Finset (Fin 4 → ZMod m)) (P₀ S : Finset (Fin 4 → ZMod m))
    (Y : Finset (Fin 4 → ZMod m)) (y : Fin 4 → ZMod m) (P : Finset (Fin 4 → ZMod m)) : Prop :=
  BelongsTo P₀ S y P ∨ ∃ k, y ∈ enlargeIter 3 (X k) ∧ enlargeIter 3 (X k) ⊆ Y ∧
    ∃ u ∈ enlargeIter 3 (X k), ∃ v, Near 3 u v ∧ BelongsTo P₀ S v P

include h

variable {Y P Q : Finset (Fin 4 → ZMod m)}

omit [Fintype κ] in
/-- **Two members near one set `X^{∼3}` are linked through it** (Core, the proof of
`lem:piece-domain`(i)): if the extra part is near it, a cube of a set `Q(Δ₀)` leads from it to the
set of the term. -/
private theorem PieceGeometry.chainIn_through (hY : P₀ ∪ S ⊆ Y) {k : κ}
    (hk : enlargeIter 3 (X k) ⊆ Y) (hPQ : P ≠ Q) (ha : a ∈ enlargeIter 3 (X k)) (hac : Near 3 a c)
    (hc : BelongsTo P₀ S c P) (hb : b ∈ enlargeIter 3 (X k)) (hbd : Near 3 b d)
    (hd : BelongsTo P₀ S d Q) :
    ∃ p ∈ P, ∃ q ∈ Q, (wallGraph (ZMod m)).ChainIn (enlargeIter 3 Y) (416 * R + 120) p q := by
  have hW : ∀ {Z}, Z ⊆ Y → Z ⊆ enlargeIter 3 Y := fun hZ ↦ hZ.trans (subset_enlargeIter 3 Y)
  -- from a cube near `X^{∼3}` through it to a cube near it
  have hthrough : ∀ {a b c d}, a ∈ enlargeIter 3 (X k) → Near 3 a c → b ∈ enlargeIter 3 (X k) →
      Near 3 b d → (wallGraph (ZMod m)).ChainIn (enlargeIter 3 Y) (13 + (400 * R + 27) + 13) c d :=
    fun ha hac hb hbd ↦ ((hac.chainIn (hk ha)).symm.trans
      ((h.chain_component k _ ha _ hb).mono (hW hk) le_rfl)).trans (hbd.chainIn (hk hb))
  -- and on to the set of the term, if the extra part is near `X^{∼3}`
  have hterm : ∀ {a b c d}, a ∈ enlargeIter 3 (X k) → Near 3 a c → b ∈ enlargeIter 3 (X k) →
      Near 3 b d → d ∈ S →
      ∃ p ∈ P₀, (wallGraph (ZMod m)).ChainIn (enlargeIter 3 Y) (416 * R + 120) c p :=
    fun ha hac hb hbd hd ↦ by
      obtain ⟨b', hb', s, hbs, p, hp, hsp, -⟩ := h.chain_extra_of_near k ⟨_, hb, _, hd, hbd⟩
      exact ⟨p, hp, ((hthrough ha hac hb' hbs).trans (hsp.mono (hW hY) le_rfl)).mono Subset.rfl
        (by omega)⟩
  obtain hc | ⟨hc, rfl⟩ := hc <;> obtain hd | ⟨hd, rfl⟩ := hd
  · exact ⟨c, hc, d, hd, (hthrough ha hac hb hbd).mono Subset.rfl (by omega)⟩
  · obtain ⟨q, hq, hcq⟩ := hterm ha hac hb hbd hd
    exact ⟨c, hc, q, hq, hcq⟩
  · obtain ⟨p, hp, hdp⟩ := hterm hb hbd ha hac hc
    exact ⟨p, hp, d, hd, hdp.symm⟩
  · exact absurd rfl hPQ

omit [Fintype κ] in
/-- **Two members to which cubes within three steps of each other are tied are linked** (Core, the
proof of `lem:piece-domain`(i)). -/
private theorem PieceGeometry.chainIn_of_isTied (hY : P₀ ∪ S ⊆ Y) (haY : a ∈ Y) (hPQ : P ≠ Q)
    (ha : IsTied X P₀ S Y a P) (hb : IsTied X P₀ S Y b Q) (hab : Near 3 a b) :
    ∃ p ∈ P, ∃ q ∈ Q, (wallGraph (ZMod m)).ChainIn (enlargeIter 3 Y) (416 * R + 120) p q := by
  have hW : ∀ {Z}, Z ⊆ Y → Z ⊆ enlargeIter 3 Y := fun hZ ↦ hZ.trans (subset_enlargeIter 3 Y)
  obtain ha | ⟨k, hak, hkY, u, hu, v, huv, hv⟩ := ha <;>
    obtain hb | ⟨l, hbl, hlY, u', hu', v', huv', hv'⟩ := hb
  · have hmid : (wallGraph (ZMod m)).ChainIn (enlargeIter 3 Y) 13 a b := hab.chainIn haY
    obtain ha | ⟨ha, rfl⟩ := ha <;> obtain hb | ⟨hb, rfl⟩ := hb
    · exact ⟨a, ha, b, hb, hmid.mono Subset.rfl (by omega)⟩
    · obtain ⟨q, hq, hbq⟩ := h.chain_extra b hb
      exact ⟨a, ha, q, hq, (hmid.trans (hbq.mono (hW hY) le_rfl)).mono Subset.rfl (by omega)⟩
    · obtain ⟨p, hp, hap⟩ := h.chain_extra a ha
      exact ⟨p, hp, b, hb, ((hap.mono (hW hY) le_rfl).symm.trans hmid).mono Subset.rfl (by omega)⟩
    · exact absurd rfl hPQ
  · exact h.chainIn_through hY hlY hPQ hbl hab.symm ha hu' huv' hv'
  · exact h.chainIn_through hY hkY hPQ hu huv hv hak hab hb
  · obtain rfl : k = l := by
      by_contra hkl
      exact h.separated hkl a hak b hbl hab
    exact h.chainIn_through hY hkY hPQ hu huv hv hu' huv' hv'

/-- **The links connect the members of a piece** (Core, the proof of `lem:piece-domain`(i)), if the
index domain is connected up to gaps with steps of three cubes. -/
theorem PieceGeometry.connected_pieceLinkGraph (hT : ∀ i < r, IsMinimalJoin X J (σ i) (T i))
    (hconn : ((nearGraph m 3).induce
      (indexDomain X (P₀ ∪ S) σ r : Set (Fin 4 → ZMod m))).Connected) :
    ((pieceLinkGraph X P₀ S σ r R).induce
      (pieceMembers P₀ σ T r : Set (Finset (Fin 4 → ZMod m)))).Connected := by
  set Y := indexDomain X (P₀ ∪ S) σ r with hYdef
  set 𝒩 := pieceMembers P₀ σ T r with h𝒩
  have hY : P₀ ∪ S ⊆ Y := subset_indexDomain r
  have hP₀ : P₀ ∈ 𝒩 := mem_pieceMembers.2 (.inl rfl)
  have hmem : ∀ P ∈ 𝒩, P ⊆ Y := fun P hP c hc ↦ by
    rw [hYdef, h.indexDomain_eq hT]
    exact mem_union_right _ (mem_biUnion.2 ⟨P, hP, hc⟩)
  have hlink : ∀ P ∈ 𝒩, ∀ Q ∈ 𝒩, ∀ a ∈ Y, ∀ b, Near 3 a b → IsTied X P₀ S Y a P →
      IsTied X P₀ S Y b Q → (pieceLinkGraph X P₀ S σ r R).ReachableIn (𝒩 : Set _) P Q :=
    fun P hP Q hQ a haY b hab ha hb ↦ by
      obtain rfl | hPQ := eq_or_ne P Q
      · exact .rfl
      exact SimpleGraph.Adj.reachableIn (Γ := pieceLinkGraph X P₀ S σ r R)
        (SimpleGraph.linkGraph_adj_iff_chainIn.2 ⟨hPQ, h.chainIn_of_isTied hY haY hPQ ha hb hab⟩)
        hP hQ
  obtain ⟨p₀, hp₀⟩ := h.isConn_term.nonempty
  -- every cube of the index domain is tied to a member which is joined to the set of the term
  have hall : ∀ y ∈ Y, ∃ P ∈ 𝒩, IsTied X P₀ S Y y P ∧
      (pieceLinkGraph X P₀ S σ r R).ReachableIn (𝒩 : Set _) P₀ P := fun y hy ↦ by
    have hreach := (SimpleGraph.connected_induce_iff_reachableIn.1 hconn).2 p₀
      (hmem P₀ hP₀ hp₀) y hy
    clear hy
    induction hreach with
    | refl => exact ⟨P₀, hP₀, .inl (.inl hp₀), .rfl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨P, hP, hyP, hreachP⟩ := ih
      obtain ⟨hadj, hyY, hzY⟩ := hyz
      rw [nearGraph_adj] at hadj
      suffices hz : ∃ Q ∈ 𝒩, IsTied X P₀ S Y z Q by
        obtain ⟨Q, hQ, hzQ⟩ := hz
        exact ⟨Q, hQ, hzQ, hreachP.trans (hlink P hP Q hQ y hyY z hadj.2 hyP hzQ)⟩
      have hzY' := hzY
      rw [mem_coe, hYdef, h.indexDomain_eq hT] at hzY'
      obtain hz | hz := mem_union.1 hzY'
      · obtain hz | hz := mem_union.1 hz
        · obtain ⟨k, hk, hzk⟩ := mem_meetingUnion.1 hz
          have hkY : enlargeIter 3 (X k) ⊆ Y := enlargeIter_three_subset_indexDomain hk
          refine ⟨P, hP, .inr ⟨k, hzk, hkY, ?_⟩⟩
          obtain hy | ⟨l, hyl, -, u, hu, v, huv, hv⟩ := hyP
          · exact ⟨z, hzk, y, hadj.2.symm, hy⟩
          · obtain rfl : l = k := by
              by_contra hlk
              exact h.separated hlk y hyl z hzk hadj.2
            exact ⟨u, hu, v, huv, hv⟩
        · exact ⟨P₀, hP₀, .inl (.inr ⟨hz, rfl⟩)⟩
      · obtain ⟨Q, hQ, hzQ⟩ := mem_biUnion.1 hz
        exact ⟨Q, hQ, .inl (.inl hzQ)⟩
  refine SimpleGraph.connected_induce_iff_reachableIn.2 ⟨⟨P₀, hP₀⟩, ?_⟩
  suffices key : ∀ Q ∈ 𝒩, (pieceLinkGraph X P₀ S σ r R).ReachableIn (𝒩 : Set _) P₀ Q from
    fun P hP Q hQ ↦ (key P hP).symm.trans (key Q hQ)
  intro Q hQ
  obtain ⟨q, hq⟩ := (h.isConn_of_mem_pieceMembers hQ).nonempty
  obtain ⟨P, hP, hqP, hreach⟩ := hall q (hmem Q hQ hq)
  exact hreach.trans (hlink P hP Q hQ q (hmem Q hQ hq) q (near_refl 3 q) hqP (.inl (.inl hq)))

end Links

/-! ### The linkings of a piece -/

section Linkings

/-- **The linkings of a piece** (Core, `lem:piece-domain`). -/
noncomputable def pieceLinkings (X : κ → Finset (Fin 4 → ZMod m)) (P₀ S : Finset (Fin 4 → ZMod m))
    (σ T : ℕ → Finset (Fin 4 → ZMod m)) (r R : ℕ) :
    Finset (Finset (Finset (Fin 4 → ZMod m))) :=
  (wallGraph (ZMod m)).linkings (enlargeIter 3 (indexDomain X (P₀ ∪ S) σ r)) (416 * R + 120)
    (pieceMembers P₀ σ T r)

variable (h : PieceGeometry X J P₀ S R) (hT : ∀ i < r, IsMinimalJoin X J (σ i) (T i))
  {Λ : Finset (Finset (Fin 4 → ZMod m))}

include h hT

/-- **The linkings of a piece** (Core, `lem:piece-domain`(i)): there are linkings, and each has at
most `#𝒩 - 1` links. -/
theorem PieceGeometry.pieceLinkings_nonempty_and_card_le
    (hconn : ((nearGraph m 3).induce
      (indexDomain X (P₀ ∪ S) σ r : Set (Fin 4 → ZMod m))).Connected) :
    (pieceLinkings X P₀ S σ T r R).Nonempty ∧
      ∀ Λ ∈ pieceLinkings X P₀ S σ T r R, #Λ ≤ #(pieceMembers P₀ σ T r) - 1 :=
  SimpleGraph.linkings_nonempty_and_card_le (fun _ hP ↦ h.isConn_of_mem_pieceMembers hP)
    (h.connected_pieceLinkGraph hT hconn)

/-- **The domain of a linking** (Core, `lem:piece-domain`(ii)): it is a connected union of cubes
between the set of the term and `Y_ι^{∼3}`, and it contains the index domain up to the set `D`. -/
theorem PieceGeometry.linkedUnion_spec (hΛ : Λ ∈ pieceLinkings X P₀ S σ T r R) :
    IsConn (SimpleGraph.linkedUnion (pieceMembers P₀ σ T r) Λ) ∧
      P₀ ⊆ SimpleGraph.linkedUnion (pieceMembers P₀ σ T r) Λ ∧
      SimpleGraph.linkedUnion (pieceMembers P₀ σ T r) Λ ⊆
        enlargeIter 3 (indexDomain X (P₀ ∪ S) σ r) ∧
      indexDomain X (P₀ ∪ S) σ r ⊆
        SimpleGraph.linkedUnion (pieceMembers P₀ σ T r) Λ ∪ passage X P₀ S σ r := by
  have hset := (SimpleGraph.mem_linkings.1 hΛ).1
  refine ⟨hset.connected, SimpleGraph.subset_linkedUnion (mem_pieceMembers.2 (.inl rfl)),
    fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨P, hP, hcP⟩ | ⟨L, hL, hcL⟩ := SimpleGraph.mem_linkedUnion.1 hc
    · refine subset_enlargeIter 3 _ ?_
      rw [h.indexDomain_eq hT]
      exact mem_union_right _ (mem_biUnion.2 ⟨P, hP, hcP⟩)
    · obtain ⟨_, _, _, _, hl⟩ := hset.isLink L hL
      exact hl.subset hcL
  · rw [h.indexDomain_eq hT] at hc
    obtain hc | hc := mem_union.1 hc
    · exact mem_union_right _ hc
    · obtain ⟨P, hP, hcP⟩ := mem_biUnion.1 hc
      exact mem_union_left _ (SimpleGraph.subset_linkedUnion hP hcP)

end Linkings

/-! ### The distance of the components from the members -/

section Trace

variable (h : PieceGeometry X J P₀ S R) {k : κ}

include h

/-- A set `X^{∼3}` near the domain `i` is within three steps of the reading set or of a cube of the
parameters: the domains are traced back through their enlargements. -/
theorem PieceGeometry.exists_near_of_near_pieceDomain {i j : ℕ} (hij : j + i ≤ 3)
    (ha : a ∈ enlargeIter 3 (X k)) (hb : b ∈ pieceDomain X (P₀ ∪ S) σ i) (hab : Near j a b) :
    ∃ a' ∈ enlargeIter 3 (X k), ∃ y, (y ∈ P₀ ∪ S ∨ ∃ l < i, y ∈ σ l) ∧ Near 3 a' y := by
  induction i generalizing a b j with
  | zero =>
    obtain hb | hb := mem_union.1 hb
    · exact ⟨a, ha, b, .inl hb, hab.mono (by omega)⟩
    · obtain ⟨l, ⟨c, hc⟩, hbl⟩ := mem_meetingUnion.1 hb
      rw [mem_inter] at hc
      obtain rfl : k = l := by
        by_contra hkl
        exact h.separated hkl a ha b (subset_enlargeIter 3 _ hbl) (hab.mono (by omega))
      obtain ⟨y, hy, hyc⟩ := mem_enlarge.1 hc.2
      exact ⟨c, subset_enlargeIter 3 _ hc.1, y, .inl hy, hyc.symm.mono (by omega)⟩
  | succ i ih =>
    have key : ∀ {a c j}, j + (i + 1) ≤ 3 → a ∈ enlargeIter 3 (X k) →
        c ∈ enlarge (pieceDomain X (P₀ ∪ S) σ i ∪ σ i) → Near j a c →
        ∃ a' ∈ enlargeIter 3 (X k), ∃ y, (y ∈ P₀ ∪ S ∨ ∃ l < i + 1, y ∈ σ l) ∧ Near 3 a' y :=
      fun {a c j} hj ha hc hac ↦ by
        obtain ⟨b, hb, hbc⟩ := mem_enlarge.1 hc
        have hab := hac.trans hbc.symm
        obtain hb | hb := mem_union.1 hb
        · obtain ⟨a', ha', y, hy, hay⟩ := ih (by omega) ha hb hab
          exact ⟨a', ha', y, hy.imp_right fun ⟨l, hl, hyl⟩ ↦ ⟨l, by omega, hyl⟩, hay⟩
        · exact ⟨a, ha, b, .inr ⟨i, by omega, hb⟩, hab.mono (by omega)⟩
    obtain hb | hb := mem_union.1 hb
    · exact key hij ha hb hab
    · obtain ⟨l, ⟨c, hc⟩, hbl⟩ := mem_meetingUnion.1 hb
      rw [mem_inter] at hc
      obtain ⟨e, he, heb⟩ := mem_enlarge.1 hbl
      obtain rfl : k = l := by
        by_contra hkl
        exact h.separated hkl a ha e he ((hab.trans heb.symm).mono (by omega))
      exact key (j := 0) (by omega) hc.1 hc.2 (near_refl 0 c)

/-- **The set of the term or a cluster comes near every component of the piece** (Core,
`lem:piece-domain`(ii)): for at most three expansions, a component which the last domain meets has a
cube within `R / 4 + 17` steps of a cube of `X'` or of a parameter cube. -/
theorem PieceGeometry.exists_near_component (hr : r ≤ 3)
    (hk : (X k ∩ pieceDomain X (P₀ ∪ S) σ r).Nonempty) :
    ∃ c ∈ X k, ∃ y, (y ∈ P₀ ∨ ∃ i < r, y ∈ σ i) ∧ Near (R / 4 + 17) c y := by
  obtain ⟨a, ha⟩ := hk
  rw [mem_inter] at ha
  obtain ⟨a', ha', y, hy, hay⟩ := h.exists_near_of_near_pieceDomain (j := 0) (by omega)
    (subset_enlargeIter 3 _ ha.1) ha.2 (near_refl 0 a)
  obtain ⟨c, hc, hca⟩ := mem_enlargeIter.1 ha'
  obtain hy | hy := hy
  · obtain hy | hy := mem_union.1 hy
    · exact ⟨c, hc, y, .inl hy, (hca.trans hay).mono (by omega)⟩
    · obtain ⟨b, hb, s, hbs, p, hp, -, hsp⟩ := h.chain_extra_of_near k ⟨a', ha', y, hy, hay⟩
      obtain ⟨c, hc, hcb⟩ := mem_enlargeIter.1 hb
      exact ⟨c, hc, p, .inl hp, ((hcb.trans hbs).trans hsp).mono (by omega)⟩
  · exact ⟨c, hc, y, .inr hy, (hca.trans hay).mono (by omega)⟩

/-- **The domain of a linking comes near every component of the piece** (Core,
`lem:piece-domain`(ii), "so that `Y_λ` meets `X^∼`").  A cube of `𝗋_n` has `R` cubes in its side and
`X` is a union of such cubes, so that the enlargement `X^∼` of `X` by one layer of cubes of `𝗋_n` is
the set of the cubes within `R` steps of `X`.  The Core has `R ≥ 3 · 102⁴`; here `R ≥ 22` is enough.
The members of the piece alone have the cube, so that `Λ` may be any set of links. -/
theorem PieceGeometry.inter_linkedUnion_nonempty (hr : r ≤ 3) (hR : 22 ≤ R)
    (hk : (X k ∩ pieceDomain X (P₀ ∪ S) σ r).Nonempty) (Λ : Finset (Finset (Fin 4 → ZMod m))) :
    (enlargeIter R (X k) ∩ SimpleGraph.linkedUnion (pieceMembers P₀ σ T r) Λ).Nonempty := by
  obtain ⟨c, hc, y, hy, hcy⟩ := h.exists_near_component hr hk
  refine ⟨y, mem_inter.2 ⟨mem_enlargeIter.2 ⟨c, hc, hcy.mono (by omega)⟩, ?_⟩⟩
  obtain hy | ⟨i, hi, hy⟩ := hy
  · exact SimpleGraph.subset_linkedUnion (mem_pieceMembers.2 (.inl rfl)) hy
  · have hyU : y ∈ σ i ∪ T i := mem_union_left _ hy
    exact SimpleGraph.subset_linkedUnion
      (mem_pieceMembers.2 (.inr ⟨i, hi, mem_components.2 ⟨y, hyU, rfl⟩⟩)) (self_mem_component hyU)

end Trace

end CoreLean.WilsonLoop.Cubes

namespace CoreLean.WilsonLoop.CubeGrid

open Cubes

/-! ### The linear size of the domain -/

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {κ : Type*} [Fintype κ] {X J : κ → Finset g.Idx}
  {P₀ S : Finset g.Idx} {σ T : ℕ → Finset g.Idx} {R r : ℕ} {Λ : Finset (Finset g.Idx)}

/-- **The number `q`** of a piece (Core, `lem:term-pieces`(iii)): the cubes of the parameters and
the inner cubes which join them to the sets `J_X`. -/
noncomputable def pieceCount (X J : κ → Finset g.Idx) (σ : ℕ → Finset g.Idx) (r : ℕ) : ℕ :=
  ∑ i ∈ range r, (#(σ i) + ParamExp.joinNumber (wallGraph (ZMod g.num)) (besideSources J)
    (innerCubes X) (σ i))

/-- The clusters are few: each has more than `R` cubes, and together they have `q`. -/
theorem mul_sum_card_components_le (h : PieceGeometry X J P₀ S R)
    (hσ : ∀ i < r, Disjoint (σ i) (innerCubes X))
    (hT : ∀ i < r, IsMinimalJoin X J (σ i) (T i)) :
    (R + 1) * ∑ i ∈ range r, #(components (σ i ∪ T i)) ≤ pieceCount X J σ r := by
  rw [mul_sum, pieceCount]
  refine sum_le_sum fun i hi ↦ ?_
  rw [mem_range] at hi
  rw [← (hT i hi).sum_card_components (hσ i hi), mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun C hC ↦ (hT i hi).lt_card (hσ i hi) h.gap hC

/-- **A piece with a parameter has many cubes** (Core, `lem:piece-domain`(iii), second part). -/
theorem lt_pieceCount (h : PieceGeometry X J P₀ S R) (hσ : ∀ i < r, Disjoint (σ i) (innerCubes X))
    (hT : ∀ i < r, IsMinimalJoin X J (σ i) (T i)) {i : ℕ} (hi : i < r) (hne : (σ i).Nonempty) :
    R < pieceCount X J σ r := by
  have hle := mul_sum_card_components_le h hσ hT
  obtain ⟨c, hc⟩ := hne
  have hpos : 1 ≤ ∑ i ∈ range r, #(components (σ i ∪ T i)) :=
    (card_pos.2 ⟨_, mem_components.2 ⟨c, mem_union_left _ hc, rfl⟩⟩ :
      0 < #(components (σ i ∪ T i))).trans_le
      (single_le_sum (f := fun i ↦ #(components (σ i ∪ T i))) (fun _ _ ↦ Nat.zero_le _)
        (mem_range.2 hi))
  nlinarith

/-- **The linear size of the domain of a linking** (Core, `lem:piece-domain`(iii)):
`d_n(Y_λ) ≤ d_n(X') + 420 q`. -/
theorem linSize_linkedUnion_le (h : PieceGeometry X J P₀ S R)
    (hσ : ∀ i < r, Disjoint (σ i) (innerCubes X))
    (hT : ∀ i < r, IsMinimalJoin X J (σ i) (T i))
    (hconn : ((nearGraph g.num 3).induce (indexDomain X (P₀ ∪ S) σ r : Set g.Idx)).Connected)
    (hΛ : Λ ∈ pieceLinkings X P₀ S σ T r R) :
    g.linSize (SimpleGraph.linkedUnion (pieceMembers P₀ σ T r) Λ) ≤
      g.linSize P₀ + 420 * pieceCount X J σ r := by
  set 𝒩 := pieceMembers P₀ σ T r with h𝒩
  set k := ∑ i ∈ range r, #(components (σ i ∪ T i)) with hk
  have hset := (SimpleGraph.mem_linkings.1 hΛ).1
  have hP₀ : P₀ ∈ 𝒩 := mem_pieceMembers.2 (.inl rfl)
  -- there are at most `k` clusters, and as many links
  have hcard𝒩 : #𝒩 ≤ k + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1)
  have hcardΛ : #Λ ≤ k := by
    have := (h.pieceLinkings_nonempty_and_card_le hT hconn).2 Λ hΛ
    rw [← h𝒩] at this
    omega
  have hUnion : (𝒩 ∪ Λ).biUnion id = SimpleGraph.linkedUnion 𝒩 Λ := union_biUnion
  have hisConn : ∀ P ∈ 𝒩 ∪ Λ, IsConn P := fun P hP ↦ by
    obtain hP | hP := mem_union.1 hP
    · exact h.isConn_of_mem_pieceMembers hP
    · obtain ⟨_, _, _, _, hl⟩ := hset.isLink P hP
      exact hl.connected
  have hsum := linSize_biUnion_le (g := g) (𝒩 ∪ Λ) id hisConn (hUnion ▸ hset.connected)
  rw [hUnion] at hsum
  -- the members
  have hmembers : ∑ P ∈ 𝒩, g.linSize P ≤ g.linSize P₀ + (pieceCount X J σ r - k : ℝ) := by
    have h0 : ∀ P : Finset g.Idx, 0 ≤ g.linSize P := linSize_nonneg
    have hcluster : ∑ P ∈ (range r).biUnion fun i ↦ components (σ i ∪ T i), g.linSize P ≤
        ∑ i ∈ range r, ∑ P ∈ components (σ i ∪ T i), g.linSize P :=
      sum_le_sum_sum_of_forall_exists_mem (fun _ hP ↦ mem_biUnion.1 hP) fun _ _ P _ ↦ h0 P
    have hstage : ∀ i ∈ range r, ∑ P ∈ components (σ i ∪ T i), g.linSize P ≤
        ((#(σ i) + ParamExp.joinNumber (wallGraph (ZMod g.num)) (besideSources J)
          (innerCubes X) (σ i) : ℕ) : ℝ) - #(components (σ i ∪ T i)) := fun i hi ↦ by
      rw [mem_range] at hi
      rw [← (hT i hi).sum_card_components (hσ i hi), Nat.cast_sum, ← nsmul_one, ← sum_const,
        ← sum_sub_distrib]
      exact sum_le_sum fun C hC ↦ linSize_le_card_sub_one (isConn_of_mem_components hC)
    have hstages := sum_le_sum hstage
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at hstages
    rw [h𝒩, pieceMembers]
    refine le_trans ?_ (add_le_add le_rfl (hcluster.trans hstages))
    by_cases hmem : P₀ ∈ (range r).biUnion fun i ↦ components (σ i ∪ T i)
    · rw [insert_eq_of_mem hmem]
      exact le_add_of_nonneg_left (h0 _)
    · rw [sum_insert hmem]
  -- the links
  have hlinks : ∑ L ∈ Λ, g.linSize L ≤ k * (416 * R + 119 : ℝ) := by
    calc ∑ L ∈ Λ, g.linSize L ≤ ∑ _L ∈ Λ, (416 * R + 119 : ℝ) := sum_le_sum fun L hL ↦ by
          obtain ⟨_, _, _, _, hl⟩ := hset.isLink L hL
          have h1 := linSize_le_card_sub_one (g := g) hl.connected
          have h2 : (#L : ℝ) ≤ 416 * R + 120 := by exact_mod_cast hl.card_le
          linarith
      _ = #Λ * (416 * R + 119 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ k * (416 * R + 119 : ℝ) := by gcongr
  have hcard : (#(𝒩 ∪ Λ) : ℝ) ≤ 2 * k + 1 := by
    exact_mod_cast (card_union_le _ _).trans (by omega)
  have htotal : ∑ P ∈ 𝒩 ∪ Λ, g.linSize P ≤ ∑ P ∈ 𝒩, g.linSize P + ∑ L ∈ Λ, g.linSize L := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun P _ ↦ linSize_nonneg P)
  have hq : ((R : ℝ) + 1) * k ≤ pieceCount X J σ r := by
    exact_mod_cast mul_sum_card_components_le h hσ hT
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [id] at hsum
  nlinarith

end CoreLean.WilsonLoop.CubeGrid
