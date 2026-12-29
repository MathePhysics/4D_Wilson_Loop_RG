module

public import CoreLean.WilsonLoop.Core.SequenceSupport

/-!
# The localised sequences of a sequence of domains — `def:localised-sequence`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:localised-sequence`) localises a sequence
of domains `{Ω_n}` with a block size `M ≥ M_c` and a separation `R ≥ 27` to a set `X`: the
*sequence localised to `X`, of the order `p`*, is

`𝕋 ⊃ Ω₁ ∩ Ω₁(X) ⊃ ⋯ ⊃ Ω_p ∩ Ω_p(X) ⊃ ∅ ⊃ ⋯ ⊃ ∅` (`eq:localised-sequence`),

with the domains `Ω_n(X)` of the minimal sequence of `X` (`def:minimal-sequence`).  It is a
sequence of domains with the block size `M_c`, the separation `27`, and the support `X`.  The
boundary fields of a step (`def:boundary-field`(i)) are formed with the minimiser of the sequence
of the new label localised to `𝖸 = cl(Λ_n \ Λ_{n+1})` (at the order `n = 0`, its part in `Ω₁^∼`).

The localised sequence is the pointwise intersection (`DomainSeq.inter`, `Core/Sequence.lean`) of
the given sequence with the minimal sequence of `X` of the order `p`, which is a sequence of
domains for every block size and separation which both refine (the remark after
`def:localised-sequence`: "the separation of `eq:localised-sequence` is that of the two sequences
which are intersected").

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.localisedSeq`: the sequence localised to `X`, of the order `p`
  (`def:localised-sequence`), with the block size `M_c = L^{eMc}` and the separation `27`.
* `CoreLean.WilsonLoop.DomainSeq.localisedSeqSupport`: `X` as a support of its localised sequences
  (the remark after `def:minimal-sequence`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω`, `.localisedSeq_Ω_of_le`, `.localisedSeq_Ω_of_lt`:
  the domains are `Ω_i ∩ Ω_i(X)` for `i ≤ p` and empty above `p`.
* `CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_subset`,
  `CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_subset_minimalSeq`: the domains lie in those of the
  two sequences; `localisedSeq_Ω_one_subset`: the first lies in `X`.
* `CoreLean.WilsonLoop.DomainSeq.localisedSeq_eq_minimalSeq`: the sequence localised to a set in
  `Ω_p` is the minimal sequence of the set.

## Implementation notes

* The Core takes `1 ≤ p ≤ j ≤ k` and `X ∈ 𝐃_j`; the definition needs `p ≤ k` only (as
  `CoreLean.WilsonLoop.minimalSeq`, which does not need `X` to be a union of cubes).  The
  conditions `M ≥ M_c` and `R ≥ 27` are the hypotheses `eMc ≤ e` and `27 ≤ R`.
* The determining set `𝐁_p(X; {Ω_n})` of the Core is that of the sequence (`DomainSeq.layer`,
  upstream's `CoreLean.Blocks.DomSeq.B` through `DomainSeq.toDomSeq`); no new notation is
  introduced.

## References

* Core, `def:minimal-sequence`, `def:localised-sequence` and the remark after it,
  `def:support`, `def:boundary-field`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales}

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-! ### The localised sequences -/

section Localised

variable (D : DomainSeq S e he R) (eMc M₁ : ℕ) (X : Finset (Site S.size))

/-- **The sequence localised to `X`, of the order `p`** (Core, `def:localised-sequence`,
`eq:localised-sequence`): `𝕋 ⊃ Ω₁ ∩ Ω₁(X) ⊃ ⋯ ⊃ Ω_p ∩ Ω_p(X) ⊃ ∅ ⊃ ⋯`, the intersection of the
sequence with the minimal sequence of `X` of the order `p` (`minimalSeq`, with the block size
`M_c = L^{eMc}` and the distance `M₁` of its first domain from `Xᶜ`).  It is a sequence of domains
with the block size `M_c` and the separation `27`, for a sequence with the block size
`M = L^e ≥ M_c` and a separation `R ≥ 27`. -/
def localisedSeq (heMc : eMc ≤ S.mT) (heMc_le : eMc ≤ e) (hR : 27 ≤ R) (p : ℕ) (hp : p ≤ S.k) :
    DomainSeq S eMc heMc 27 :=
  D.inter (minimalSeq S eMc M₁ X heMc p hp) heMc heMc_le le_rfl
    (Nat.mul_le_mul hR (Nat.pow_le_pow_right S.L_pos heMc_le)) le_rfl

variable {D eMc M₁ X} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {p : ℕ}
  {hp : p ≤ S.k}

/-- The domains of the localised sequence are `Ω_i ∩ Ω_i(X)`, truncated above the order. -/
@[simp]
theorem localisedSeq_Ω (i : ℕ) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω i = D.Ω i ∩ minimalΩ S eMc M₁ X p i :=
  rfl

/-- Up to the order, the domains of the localised sequence are `Ω_i ∩ Ω_i(X)`
(`eq:localised-sequence`). -/
theorem localisedSeq_Ω_of_le {i : ℕ} (hi : i ≤ p) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω i =
      D.Ω i ∩ minimalDomain S eMc M₁ X i := by
  rw [localisedSeq_Ω, minimalΩ_of_le hi]

/-- Above the order, the domains of the localised sequence are empty (`eq:localised-sequence`). -/
theorem localisedSeq_Ω_of_lt {i : ℕ} (hi : p < i) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω i = ∅ := by
  rw [localisedSeq_Ω, minimalΩ_of_lt hi, inter_empty]

/-- The domains of the localised sequence lie in those of the sequence. -/
theorem localisedSeq_Ω_subset (i : ℕ) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω i ⊆ D.Ω i :=
  inter_subset_left

/-- The domains of the localised sequence lie in those of the minimal sequence of `X`. -/
theorem localisedSeq_Ω_subset_minimalSeq (i : ℕ) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω i ⊆
      (minimalSeq S eMc M₁ X heMc p hp).Ω i :=
  inter_subset_right

/-- The first domain of a localised sequence lies in `X`. -/
theorem localisedSeq_Ω_one_subset : (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω 1 ⊆ X :=
  (localisedSeq_Ω_subset_minimalSeq 1).trans minimalSeq_Ω_one_subset

/-- Up to the order, where the domain `Ω_i(X)` of the minimal sequence is the torus, the domain
of the localised sequence is `Ω_i`. -/
theorem localisedSeq_Ω_of_minimalDomain_eq_univ {i : ℕ} (hi : i ≤ p)
    (h : minimalDomain S eMc M₁ X i = univ) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Ω i = D.Ω i := by
  rw [localisedSeq_Ω_of_le hi, h, inter_univ]

/-- **`X` is a support of its localised sequences** (Core, the remark after
`def:minimal-sequence` and `def:localised-sequence`), under the conditions of
`minimalSeqSupport`: `Ω₁ ∩ Ω₁(X)` lies in `Ω₁(X)`, of which `X` is a support. -/
def localisedSeqSupport {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (hX₀ : (S.grid eM₁ heM₁).IsUnion X) {hg : eMc + 1 ≤ S.mT + S.k}
    (hX : 1 ≤ p → (S.grid (eMc + 1) hg).IsUnion X) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (D.localisedSeq eMc M₁ X heMc heMc_le hR p hp).Support eM₁ heM₁ R₂ :=
  (minimalSeqSupport (heMc := heMc) (hn := hp) hX₀ hX hM₁ hR₂).ofΩOneSubset
    (localisedSeq_Ω_subset_minimalSeq 1)

variable (D) in
/-- The sites of the support `localisedSeqSupport` are `X`. -/
@[simp]
theorem localisedSeqSupport_sites {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
    (hX₀ : (S.grid eM₁ heM₁).IsUnion X) {hg : eMc + 1 ≤ S.mT + S.k}
    (hX : 1 ≤ p → (S.grid (eMc + 1) hg).IsUnion X) (hM₁ : 0 < M₁)
    (hR₂ : R₂ * S.L ^ eM₁ ≤ S.L ^ eMc) :
    (localisedSeqSupport (D := D) (heMc := heMc) (heMc_le := heMc_le) (hR := hR) (hp := hp) hX₀
      hX hM₁ hR₂).sites = X :=
  rfl

/-- **The sequence localised to a set `X ⊆ Ω_p` is the minimal sequence of `X`** (Core,
`def:localised-sequence`, and the proof of `lem:old-tests`(iii): "the minimal sequence of `W'` of
the order `n + 1`, whose domains are contained in `W' ⊂ Ω_{n+1}` and hence in those of the new
sequence"): the domains `Ω_i(X)`, `1 ≤ i ≤ p`, lie in `X ⊆ Ω_p ⊆ Ω_i`. -/
theorem localisedSeq_eq_minimalSeq (hX : X ⊆ D.Ω p) :
    D.localisedSeq eMc M₁ X heMc heMc_le hR p hp = minimalSeq S eMc M₁ X heMc p hp := by
  refine DomainSeq.ext (funext fun i ↦ ?_)
  rw [localisedSeq_Ω, minimalSeq_Ω, inter_eq_right]
  obtain _ | i := i
  · rw [D.Ω_zero]
    exact subset_univ _
  rcases Nat.lt_or_ge p (i + 1) with hi | hi
  · rw [minimalΩ_of_lt hi]
    exact empty_subset _
  · rw [minimalΩ_of_le hi]
    exact (minimalDomain_subset (Nat.succ_pos i)).trans (hX.trans (D.Ω_anti hi))

end Localised

end DomainSeq

end WilsonLoop

end CoreLean

end
