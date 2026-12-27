module

public import CoreLean.RetainedInteriorStraddling
public import CoreLean.RetainedRegularTerms
public import CoreLean.RetainedUnitForm
public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.Core.SequenceTruncate
public import CoreLean.WilsonLoop.Core.TopLayerScale

/-!
# The layers of the full sequence of an order `p`

The sequence `Ω_1 = ⋯ = Ω_p = 𝕋`, `Ω_i = ∅` for `i > p`, has the single layer `Γ_p = T^{(p)}`
(Core `eq:layers`, `def:sequence`): the positive bonds of its layers are the positive bonds
`(μ, y)` of the lattice `T^{(p)}`, and its determining set `𝐁` is `T^{(p)}`.  It is the old
sequence of the step `p` of the torus setting of Core `thm:small-field-step` (the domains
`Ω_1 = ⋯ = Ω_{p+1} = 𝕋`), so the operators of the old sequence of that step live on the lattices
`T^{(0)}` and `T^{(p)}` alone.

The sequence occurs in several forms: upstream's `RetainedSmallField.fullSeq S p`, the
`toSeqDom` of our `DomainSeq.torus` (`SequenceTruncate.lean`), and the old sequences of the steps
of the torus (`RetainedUnit.oldSeq`, `torusOldSeq`).  This file states the property they share,
`Lattices.SeqDom.IsFull S p` (the domains of `S` are those of `fullSeq S p`), and reads the index
sets and the averages of such a sequence on the lattice `T^{(p)}`:

* the bonds of the layers are the bonds `(μ, y)` of `T^{(p)}`, `y ↦ crd p y` and its inverse
  `x ↦ levelPoint p x` (`IsFull.lbondEquiv`), all at the scale `p` and with the spacing `a_p`;
* the points of `𝐁` are the sites of `T^{(p)}` (`IsFull.bptEquiv`), at the scale `p`;
* the average of the sequence is the composite average of the order `p`,
  `(QA)(μ, y) = (Q_p(U) A)(μ, y)` (`IsFull.Qseq_eq`), for every configuration `U`, and the average
  of the `0`-forms is `Q'_p(U)` (`IsFull.Qpseq_eq`).

## Main definitions

* `Lattices.SeqDom.IsFull S p`: the domains of `S` are `𝕋` up to the order `p` and `∅` after it.
* `Lattices.SeqDom.IsFull.lbondEquiv`: the bonds of the layers as the bonds of `T^{(p)}`.
* `Lattices.SeqDom.IsFull.bptEquiv`: the points of `𝐁` as the sites of `T^{(p)}`.

## Main statements

* `RetainedSmallField.isFull_fullSeq`, `WilsonLoop.DomainSeq.isFull_toSeqDom_torus`,
  `Lattices.SeqDom.IsFull.oldSeq`: the full sequences.
* `Lattices.SeqDom.IsFull.sc_eq` identifies the scale at every fine site.
* `Lattices.SeqDom.IsFull.Qseq_eq`, `Lattices.SeqDom.IsFull.Qpseq_eq`: **the averages of a full
  sequence are the composite averages `Q_p(U)` and `Q'_p(U)`**, read on the bonds and the sites of
  `T^{(p)}`.

## References

* Core `def:sequence`, `eq:layers`, `def:operators`(i), `thm:small-field-step`, `def:step-setting`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

open SequenceIndex SequenceAverages MultiscaleAverages SequenceOperators RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Lattices.SeqDom

variable {S : SeqDom} {p : ℕ}

variable (S p) in
/-- **The full sequence of the order `p`**: the domains of `S` are `Ω_i = 𝕋` for `i ≤ p` and
`Ω_i = ∅` for `i > p`, those of upstream's `RetainedSmallField.fullSeq S p` (Core
`def:sequence`; the torus setting of `thm:small-field-step`). -/
def IsFull : Prop :=
  ∀ i, S.Ω i = if i ≤ p then univ else ∅

namespace IsFull

variable (h : S.IsFull p)

include h

/-- The domains of a full sequence of the order `p` are `𝕋` up to `p`. -/
theorem Ω_eq_univ_of_le {i : ℕ} (hi : i ≤ p) : S.Ω i = univ := by
  simp [h i, hi]

/-- The domains of a full sequence of the order `p` are empty after `p`. -/
theorem Ω_eq_empty_of_lt {i : ℕ} (hi : p < i) : S.Ω i = ∅ := by
  simp [h i, Nat.not_le.2 hi]

/-- The order of a full sequence is at most `k`: the domains above `k` are empty. -/
theorem le_k : p ≤ S.k := by
  by_contra hp
  have h₀ : (0 : Tor (ellT S.L S.mT)) ∈ S.Ω p := by
    rw [h.Ω_eq_univ_of_le le_rfl]
    exact mem_univ _
  rw [S.Ω_top p (Nat.lt_of_not_ge hp)] at h₀
  exact h₀

/-- **The bonds of the layers of a full sequence of the order `p`**: `(j, y, μ)` is a positive
bond of a layer if and only if `j = p` and `y ∈ T^{(p)}`. -/
theorem isLayerBond_iff {q : ℕ × Tor (ellT S.L S.mT) × Fin 4} :
    SequenceIndex.IsLayerBond S q ↔ q.1 = p ∧ q.2.1 ∈ S.TL p := by
  obtain ⟨j, y, μ⟩ := q
  simp only [SequenceIndex.IsLayerBond, h j, h (j + 1)]
  constructor
  · rintro ⟨-, hy, h₁, h₂, -⟩
    have hj : j = p := by
      split_ifs at h₁ h₂ <;> simp_all; omega
    subst hj
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hy⟩
    simp [h.le_k, hy]

/-- **The bonds of the layers of a full sequence of the order `p` have the scale `p`.** -/
theorem scale_eq (c : LBond S) : c.scale = p :=
  (h.isLayerBond_iff.1 c.2).1

/-- All fine sites are in the top layer of the full sequence (Core `eq:layers`). -/
theorem sc_eq (x : Site (SequenceAverages.N0 S)) : S.toDomSeq.sc x = p := by
  apply S.toDomSeq.sc_eq_of_mem_of_succ_eq_empty
  · change S.ef x ∈ S.Ω p
    rw [h.Ω_eq_univ_of_le le_rfl]
    exact Set.mem_univ _
  · change {y | S.ef y ∈ S.Ω (p + 1)} = ∅
    simp [h.Ω_eq_empty_of_lt (Nat.lt_succ_self p)]

/-- **The bonds of the layers of a full sequence have the spacing `a_p`.** -/
theorem ac_eq (c : LBond S) : c.ac = sp S.L S.k p := by
  rw [LBond.ac, ← h.scale_eq c]
  rfl

/-- **The bonds of the layers of a full sequence of the order `p` are the positive bonds of
`T^{(p)}`** (Core `eq:layers`: `Γ_p = T^{(p)}`): the bond `(p, y, μ)` is `(μ, crd p y)`, the site
`x` of `T^{(p)}` is the point `levelPoint p x` of the torus. -/
def lbondEquiv : LBond S ≃ Fin 4 × Site (nn (hS S) S.mT S.k p) where
  toFun c := (c.1.2.2, crd S p c.1.2.1)
  invFun b := ⟨(p, levelPoint S p b.2, b.1),
    h.isLayerBond_iff.2 ⟨rfl, RetainedGauge.levelPoint_mem_lattice S h.le_k b.2⟩⟩
  left_inv c := by
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    obtain ⟨rfl, hy⟩ := (h.isLayerBond_iff (q := (j, y, μ))).1 hc
    exact Subtype.ext (Prod.ext rfl (Prod.ext (RetainedGauge.levelPoint_crd S h.le_k hy) rfl))
  right_inv b := Prod.ext rfl (RetainedInteriorStraddling.levelCoordinates S h.le_k b.2)

@[simp]
theorem lbondEquiv_apply (c : LBond S) : h.lbondEquiv c = (c.1.2.2, crd S p c.1.2.1) :=
  rfl

@[simp]
theorem lbondEquiv_symm_val (b : Fin 4 × Site (nn (hS S) S.mT S.k p)) :
    (h.lbondEquiv.symm b).1 = (p, levelPoint S p b.2, b.1) :=
  rfl

/-- **The points of the determining set of a full sequence of the order `p`**: `(j, y) ∈ 𝐁` if
and only if `j = p` and `y ∈ T^{(p)}`. -/
theorem mem_detSet_iff {q : ℕ × Tor (ellT S.L S.mT)} : q ∈ S.detSet ↔ q.1 = p ∧ q.2 ∈ S.TL p := by
  obtain ⟨j, y⟩ := q
  simp only [detSet, Γ, mem_ofPred_eq, mem_sdiff, mem_inter_iff, h j, h (j + 1)]
  constructor
  · rintro ⟨-, ⟨h₁, hy⟩, h₂⟩
    have hj : j = p := by
      split_ifs at h₁ h₂ <;> simp_all; omega
    exact ⟨hj, hj ▸ hy⟩
  · rintro ⟨rfl, hy⟩
    simp [h.le_k, hy]

/-- **The points of the determining set of a full sequence have the scale `p`.** -/
theorem bpt_scale (y : BPt S) : y.1.1 = p :=
  (h.mem_detSet_iff.1 y.2).1

/-- **The points of the determining set of a full sequence have the spacing `a_p`.** -/
theorem ay_eq (y : BPt S) : y.ay = sp S.L S.k p := by
  rw [BPt.ay, h.bpt_scale y]

/-- **The determining set of a full sequence of the order `p` is the lattice `T^{(p)}`** (Core
`eq:layers`): the point `(p, y)` is the site `crd p y`. -/
def bptEquiv : BPt S ≃ Site (nn (hS S) S.mT S.k p) where
  toFun y := crd S p y.1.2
  invFun x := ⟨(p, levelPoint S p x),
    h.mem_detSet_iff.2 ⟨rfl, RetainedGauge.levelPoint_mem_lattice S h.le_k x⟩⟩
  left_inv y := by
    obtain ⟨⟨j, y⟩, hy⟩ := y
    obtain ⟨rfl, hy⟩ := (h.mem_detSet_iff (q := (j, y))).1 hy
    exact Subtype.ext (Prod.ext rfl (RetainedGauge.levelPoint_crd S h.le_k hy))
  right_inv := RetainedInteriorStraddling.levelCoordinates S h.le_k

@[simp]
theorem bptEquiv_apply (y : BPt S) : h.bptEquiv y = crd S p y.1.2 :=
  rfl

@[simp]
theorem bptEquiv_symm_val (x : Site (nn (hS S) S.mT S.k p)) :
    (h.bptEquiv.symm x).1 = (p, levelPoint S p x) :=
  rfl

/-- **The old sequence of the step `n ≤ p` of a full sequence of the order `p` is full of the
order `n`** (Core `def:step-setting`: the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`). -/
protected theorem oldSeq {n : ℕ} (hn : n ≤ p) : (RetainedUnit.oldSeq S n).IsFull n := fun i ↦ by
  change (if i ≤ n then S.Ω i else ∅) = _
  split_ifs with hi
  · exact h.Ω_eq_univ_of_le (hi.trans hn)
  · rfl

/-! ### The averages -/

/-- **The average of a full sequence of the order `p` is the composite average `Q_p(U)`** (Core
`def:operators`(i), `eq:composite-linear-part`): at every configuration `U`, `(QA)(c)` at the bond
`c = (μ, y)` of `T^{(p)}` is `(Q_p(U) A)(μ, y)`: `Q = Q_p(U)` read on the bonds of `T^{(p)}`
(`lbondEquiv`). -/
theorem Qseq_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    Qseq S inN log U =
      LinearMap.funLeft ℂ Mat h.lbondEquiv ∘ₗ
        (LinearEquiv.curry ℂ Mat (Fin 4) (Site (nn (hS S) S.mT S.k p))).symm.toLinearMap ∘ₗ
          Qcomp (hS S) S.mT S.k inN log U p := by
  refine LinearMap.ext fun A ↦ funext fun c ↦ ?_
  obtain ⟨⟨j, y, μ⟩, hc⟩ := c
  obtain rfl : j = p := (h.isLayerBond_iff.1 hc).1
  rfl

/-- **The average of the `0`-forms of a full sequence of the order `p` is the composite average
`Q'_p(U)`** (Core `def:operators`(iii)): `(Q'λ)(y)` at the point `y` of `T^{(p)}` is
`(Q'_p(U) λ)(y)`: `Q' = Q'_p(U)` read on the sites of `T^{(p)}` (`bptEquiv`). -/
theorem Qpseq_eq (inN : GLN → Prop) (log : GLN → Mat) (U : Config N (SequenceAverages.N0 S)) :
    Qpseq S inN log U =
      LinearMap.funLeft ℂ Mat h.bptEquiv ∘ₗ Qpcomp (hS S) S.mT S.k inN log U p := by
  refine LinearMap.ext fun lam ↦ funext fun y ↦ ?_
  obtain ⟨⟨j, y⟩, hy⟩ := y
  obtain rfl : j = p := (h.mem_detSet_iff.1 hy).1
  rfl

end IsFull

end Lattices.SeqDom

namespace RetainedSmallField

/-- **Upstream's `fullSeq S p` is full of the order `p`.** -/
theorem isFull_fullSeq (S : Lattices.SeqDom) {p : ℕ} (hp : p ≤ S.k) : (fullSeq S p hp).IsFull p :=
  fun _ ↦ rfl

end RetainedSmallField

namespace WilsonLoop.DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The torus sequence of the order `p` is full of the order `p`.** -/
theorem isFull_toSeqDom_torus {p : ℕ} (hp : p ≤ S.k) : (torus S e he R p hp).toSeqDom.IsFull p :=
  fun i ↦ by
    rw [toSeqDom_Ω, torus_Ω]
    split_ifs
    · exact Scales.toTorus_univ
    · exact Scales.toTorus_empty

/-- **The old sequence of the step `n` of the torus sequence of the order `p ≥ n` is full of the
order `n`** (Core `def:step-setting`; for `p = n + 1`, the torus setting of
`thm:small-field-step`). -/
theorem isFull_oldSeq_torus {p : ℕ} (hp : p ≤ S.k) {n : ℕ} (hn : n ≤ p) :
    (RetainedUnit.oldSeq (torus S e he R p hp).toSeqDom n).IsFull n :=
  (isFull_toSeqDom_torus hp).oldSeq hn

end WilsonLoop.DomainSeq

end CoreLean
