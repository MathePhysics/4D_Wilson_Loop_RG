module

public import CoreLean.WilsonLoop.Core.SequenceSupport

/-!
# Sequences of domains fitting a block size, and properties of all their supports

The theorems of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on the variational problem
(`thm:minimiser`, `lem:critical-regular`, the minimality and the uniqueness in their proofs) are
stated for "a sequence of domains with the block size `M₁` and a separation `R ≥ R₂`", with
numbers `M₁`, `R₂` which the theorem chooses, and, by `thm:support`, on every support `W`
of such a sequence (`def:support`).  By the first remark after `thm:minimiser`, a sequence with a
block size `M ≥ M₁` and `RM ≥ R₂ M₁` is one with the block size `M₁` and the separation
`RM/M₁ ≥ R₂`.  This file names this class of sequences and the statements "for every such sequence
and every support", with their monotonicity in `M₁` and `R₂`.  The monotonicity is what lets a
proof combine several lemmas, each of which chooses its own numbers: it takes the largest `M₁` and
`R₂`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.SupportPred`: a property of the sets of sites of every sequence
  of domains.
* `CoreLean.WilsonLoop.DomainSeq.FitsBlock L eM₁ R₂ D`: the sequence `D` has the scale factor
  `L`, a block size `L^e ≥ M₁ = L^{eM₁}`, `R L^e ≥ R₂ M₁`, and `20 M₁ a_k < ℓ_𝕋`.
* `CoreLean.WilsonLoop.HoldsOnSupportsAt L eM₁ R₂ P`: `P D W` holds for every sequence `D` which
  fits `M₁ = L^{eM₁}` and `R₂`, and every support `W` of it for `M₁` and `R₂`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.FitsBlock.mono`: a sequence which fits a larger `M₁` and `R₂`
  fits the smaller ones.
* `CoreLean.WilsonLoop.DomainSeq.FitsBlock.reblock`,
  `CoreLean.WilsonLoop.DomainSeq.FitsBlock.le_reblock_R`: a fitting sequence reblocked to `M₁`
  fits `M₁` and `R₂`, with the separation at least `R₂`.
* `CoreLean.WilsonLoop.HoldsOnSupportsAt.mono`: a property which holds on every support for `M₁`
  and `R₂` holds, and so does every weaker property, on every support for larger numbers.
* `CoreLean.WilsonLoop.HoldsOnSupportsAt.of_not_odd`, `….of_not_odd_and_three_le`: every property
  holds for an even `L`, and for `L < 3`.

## Implementation notes

* **The size of the torus.**  The remark before `thm:walks` supposes `20 M a_k < ℓ_𝕋`
  in the walk expansions and in every statement which uses them; the statements of the variational
  problem use `thm:propagators` at the block size `M₁`, so `FitsBlock` asks `10 M₁ < L^{m_𝕋}`,
  the same in units of `a₀` (ledger #95).
* **Supports for larger numbers** are supports for smaller ones, with the same sites
  (`CoreLean.WilsonLoop.DomainSeq.Support.mono`); so a statement on every support for `R₂` covers
  the supports for every `R₂' ≥ R₂`.

## References

* Core, `thm:minimiser` and the first remark after it, `def:support`, `thm:support`, the remark
  before `thm:walks`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **A sequence of domains fits the block size `M₁ = L^{eM₁}` and the separation `R₂`** (Core,
`thm:minimiser` and the first remark after it): the scale factor is `L`, the block size `L^e` is
at least `M₁`, the separation satisfies `R L^e ≥ R₂ M₁`, and `20 M₁ a_k < ℓ_𝕋`, that is
`10 M₁ < L^{m_𝕋}` in units of `a₀` (the remark before `thm:walks`).

A sequence with the block size `M = L^e ≥ M₁` and `RM ≥ R₂ M₁` is one with the block size `M₁`
and the separation `RM/M₁ ≥ R₂`; `M = M₁`, `R ≥ R₂` is the form in which the Core states its
theorems. -/
structure FitsBlock (L eM₁ R₂ : ℕ) (D : DomainSeq S e he R) : Prop where
  /-- The scale factor of the sequence is `L`. -/
  L_eq : S.L = L
  /-- The block size `L^e` is at least `M₁`. -/
  eM₁_le : eM₁ ≤ e
  /-- `R L^e ≥ R₂ M₁`. -/
  R₂_mul_le : R₂ * L ^ eM₁ ≤ R * S.L ^ e
  /-- `20 M₁ a_k < ℓ_𝕋`, in units of `a₀`. -/
  ten_mul_lt : 10 * L ^ eM₁ < S.L ^ S.mT

namespace FitsBlock

variable {L eM₁ R₂ : ℕ} {D : DomainSeq S e he R}

/-- **Monotonicity**: a sequence which fits a larger block size `M₁' = L^{eM₁'}` and a larger
`R₂'` fits `M₁` and `R₂`. -/
theorem mono {eM₁' R₂' : ℕ} (h : D.FitsBlock L eM₁' R₂') (he : eM₁ ≤ eM₁') (hR : R₂ ≤ R₂') :
    D.FitsBlock L eM₁ R₂ := by
  have hL : 0 < L := h.L_eq ▸ S.L_pos
  have hpow : L ^ eM₁ ≤ L ^ eM₁' := Nat.pow_le_pow_right hL he
  exact
    { L_eq := h.L_eq
      eM₁_le := he.trans h.eM₁_le
      R₂_mul_le := (Nat.mul_le_mul hR hpow).trans h.R₂_mul_le
      ten_mul_lt := lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) h.ten_mul_lt }

/-- The block exponent `eM₁` of a fitting sequence is at most `m_𝕋 + k`, so that its supports
are defined. -/
theorem eM₁_le_add (h : D.FitsBlock L eM₁ R₂) : eM₁ ≤ S.mT + S.k := by
  have := h.eM₁_le
  omega

/-- `R₂ M₁` in the units of the sequence. -/
theorem R₂_mul_pow_le (h : D.FitsBlock L eM₁ R₂) : R₂ * S.L ^ eM₁ ≤ R * S.L ^ e :=
  h.L_eq ▸ h.R₂_mul_le

/-- `RM ≥ 4L` for a sequence which fits `R₂ ≥ 4`; the Core's `R₂ ≥ R₁ ≥ 21 L` gives it with room
(the remark after `thm:minimiser`). -/
theorem four_mul_L_le (h : D.FitsBlock L eM₁ R₂) (hR₂ : 4 * L ≤ R₂) : 4 * S.L ≤ R * S.L ^ e := by
  have hL : 0 < L := h.L_eq ▸ S.L_pos
  have h1 : 1 ≤ L ^ eM₁ := Nat.one_le_pow _ _ hL
  have := h.R₂_mul_le
  rw [h.L_eq] at this ⊢
  nlinarith

/-- `L` is odd for a fitting sequence (`L` is the odd scale factor of the Core). -/
theorem odd_L (h : D.FitsBlock L eM₁ R₂) : Odd L :=
  h.L_eq ▸ S.odd_L

/-- **A fitting sequence reblocked to `M₁`** (Core, the first remark after `thm:minimiser`): a
sequence which fits `M₁ = L^{eM₁}` and `R₂` fits them with the block size `M₁` itself. -/
theorem reblock (h : D.FitsBlock L eM₁ R₂) : (D.reblock eM₁ h.eM₁_le).FitsBlock L eM₁ R₂ where
  L_eq := h.L_eq
  eM₁_le := le_rfl
  R₂_mul_le := by
    rw [← h.L_eq, reblock_mul_pow S h.eM₁_le]
    exact h.R₂_mul_pow_le
  ten_mul_lt := h.ten_mul_lt

/-- The separation `R L^{e - eM₁}` of a fitting sequence reblocked to `M₁` is at least `R₂`. -/
theorem le_reblock_R (h : D.FitsBlock L eM₁ R₂) : R₂ ≤ R * S.L ^ (e - eM₁) := by
  have := h.R₂_mul_pow_le
  rw [← reblock_mul_pow S h.eM₁_le] at this
  exact Nat.le_of_mul_le_mul_right this (pow_pos S.L_pos _)

end FitsBlock

/-- A property of a set of sites of a sequence of domains, for every sequence: the shape of the
statements of the Core on the variational problem on a support (`HoldsOnSupportsAt`). -/
abbrev SupportPred :=
  ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], DomainSeq S e he R →
    Finset (Site S.size) → Prop

end DomainSeq

/-- **A property holds on every support for `M₁ = L^{eM₁}` and `R₂`** (the shape of the
statements of the Core on the variational problem, by `thm:support`): `P D W` holds for every
sequence of domains `D` which fits `M₁` and `R₂` (`DomainSeq.FitsBlock`) and every support `W` of
it for `M₁` and `R₂` (`def:support`), the torus included (`DomainSeq.Support.univ`). -/
def HoldsOnSupportsAt (L eM₁ R₂ : ℕ) (P : DomainSeq.SupportPred) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] (D : DomainSeq S e he R),
    D.FitsBlock L eM₁ R₂ → ∀ (heM₁ : eM₁ ≤ S.mT + S.k) (W : D.Support eM₁ heM₁ R₂), P D W.sites

namespace HoldsOnSupportsAt

variable {L eM₁ R₂ : ℕ} {P P' : DomainSeq.SupportPred}

/-- **Monotonicity**: a property which holds on every support for `M₁ = L^{eM₁}` and `R₂` holds,
and so does every weaker property, on every support for a larger `M₁' = L^{eM₁'}` and `R₂'`: the
sequences and the supports for the larger numbers are among those for the smaller ones. -/
theorem mono (h : HoldsOnSupportsAt L eM₁ R₂ P)
    (hP : ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
      (W : Finset (Site S.size)), P D W → P' D W)
    {eM₁' R₂' : ℕ} (he : eM₁ ≤ eM₁') (hR : R₂ ≤ R₂') : HoldsOnSupportsAt L eM₁' R₂' P' :=
  fun _ _ _ _ _ D hD heM₁' W ↦
    hP D _ (h D (hD.mono he hR) (he.trans heM₁') (W.mono he hR))

/-- Two properties which hold on every support hold together. -/
theorem and (h : HoldsOnSupportsAt L eM₁ R₂ P) (h' : HoldsOnSupportsAt L eM₁ R₂ P') :
    HoldsOnSupportsAt L eM₁ R₂ fun D W ↦ P D W ∧ P' D W :=
  fun _ _ _ _ _ D hD heM₁ W ↦ ⟨h D hD heM₁ W, h' D hD heM₁ W⟩

/-- **Scale factors without sequences**: every property holds on every support unless `L` is odd
and `L ≥ 3`, since the scale factor of a sequence of domains is (`Scales.odd_L`,
`Scales.three_le_L`). -/
theorem of_not_odd_and_three_le (hL : ¬ (Odd L ∧ 3 ≤ L)) : HoldsOnSupportsAt L eM₁ R₂ P :=
  fun S _ _ _ _ _ hD ↦ absurd ⟨hD.odd_L, hD.L_eq ▸ S.three_le_L⟩ hL

/-- **Even scale factors**: every property holds on every support for an even `L`, since no
sequence of domains has an even scale factor (`L` is odd in the Core). -/
theorem of_not_odd (hL : ¬ Odd L) : HoldsOnSupportsAt L eM₁ R₂ P :=
  of_not_odd_and_three_le fun h ↦ hL h.1

end HoldsOnSupportsAt

end WilsonLoop

end CoreLean
