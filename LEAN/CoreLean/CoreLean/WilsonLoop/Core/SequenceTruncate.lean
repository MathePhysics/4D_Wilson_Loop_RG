module

public import CoreLean.RetainedGaugeTruncation
public import CoreLean.WilsonLoop.Core.SeqDomBridge

@[expose] public section

/-!
# The truncation of a sequence of domains — the old sequence of a step; the torus sequence

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) from the scale
`n` to the scale `n + 1` compares the given (*new*) sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_{n+1}` with the
*old* sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`, whose layers are those of the new sequence for `j < n` and
whose layer at the scale `n` is `Ω_n^{(n)}`.  The operators of the form of the unit lattice
(`def:unit-form`) are those of the old sequence.  This file defines the truncation of a sequence
of domains after the order `n`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.truncate D n`: the sequence with the domains `Ω_j` of `D` for
  `j ≤ n` and `∅` for `j > n`.
* `CoreLean.WilsonLoop.DomainSeq.torus S e he R p hp`: the sequence `𝕋 = Ω_1 = ⋯ = Ω_p`,
  `Ω_j = ∅` for `j > p`, the sequence of the *torus setting* of Core `thm:small-field-step`
  (with `p = n + 1`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.truncate_Ω_of_le`, `truncate_Ω_of_lt`, `truncate_Ω_subset`: its
  domains.
* `CoreLean.WilsonLoop.DomainSeq.truncate_eq_self_of_Ω_succ_eq_empty`, `truncate_k`: truncating
  after an order beyond which the domains are empty does not change the sequence.
* `CoreLean.WilsonLoop.DomainSeq.toSeqDom_truncate`: the truncation is upstream's
  `Lattices.SeqDom.truncate` (`RetainedGaugeTruncation.lean`), on which the old sequence of a step
  is defined (upstream's `RetainedUnit.oldSeq`, `DomainSeq.oldSeq_toSeqDom`).

## References

* Core, `def:sequence`, `def:step-setting`, `thm:small-field-step` (the torus setting).
-/

open Finset

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The truncation of a sequence of domains after the order `n`** (Core, `def:step-setting`:
the old sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n` of a step of the order `n`): the domains `Ω_j` of `D` for
`j ≤ n` and `∅` for `j > n`. -/
def truncate (n : ℕ) : DomainSeq S e he R where
  Ω j := if j ≤ n then D.Ω j else ∅
  Ω_zero := by simp [D.Ω_zero]
  Ω_succ_subset j := by
    split_ifs with h1 h2
    · exact D.Ω_succ_subset j
    · omega
    · exact empty_subset _
    · exact empty_subset _
  Ω_eq_empty j hj := by
    split_ifs
    · exact D.Ω_eq_empty j hj
    · rfl
  isUnion j hj := by
    split_ifs
    · exact D.isUnion j hj
    · exact CubeGrid.isUnion_empty
  sep j hj1 hjk := by
    by_cases h : j + 1 ≤ n
    · simp only [show j ≤ n by omega, h, ↓reduceIte]
      exact D.sep j hj1 hjk
    · simp only [h, ↓reduceIte]
      exact distGE_empty_right _ _

variable {D}

theorem truncate_Ω (n j : ℕ) : (D.truncate n).Ω j = if j ≤ n then D.Ω j else ∅ :=
  rfl

@[simp]
theorem truncate_Ω_of_le {n j : ℕ} (h : j ≤ n) : (D.truncate n).Ω j = D.Ω j := by
  simp [truncate_Ω, h]

@[simp]
theorem truncate_Ω_of_lt {n j : ℕ} (h : n < j) : (D.truncate n).Ω j = ∅ := by
  simp [truncate_Ω, Nat.not_le.2 h]

/-- The domains of the truncation lie in those of the sequence. -/
theorem truncate_Ω_subset (n j : ℕ) : (D.truncate n).Ω j ⊆ D.Ω j := by
  rw [truncate_Ω]
  split_ifs
  exacts [subset_rfl, empty_subset _]

/-- **Truncating after an order beyond which the domains are empty** does not change the
sequence. -/
theorem truncate_eq_self_of_Ω_succ_eq_empty {n : ℕ} (h : D.Ω (n + 1) = ∅) : D.truncate n = D := by
  have hΩ : ∀ j, (D.truncate n).Ω j = D.Ω j := fun j ↦ by
    rcases Nat.lt_or_ge n j with hj | hj
    · rw [truncate_Ω_of_lt hj, eq_comm, ← subset_empty, ← h]
      exact D.Ω_anti hj
    · exact truncate_Ω_of_le hj
  cases D
  simp only [truncate, DomainSeq.mk.injEq]
  exact funext hΩ

/-- Truncating after the order `k` does not change the sequence. -/
@[simp]
theorem truncate_k : D.truncate S.k = D :=
  truncate_eq_self_of_Ω_succ_eq_empty (D.Ω_eq_empty _ (Nat.lt_succ_self _))

/-- **The truncation is upstream's truncation** (`Lattices.SeqDom.truncate`) of the sequence of
domains on the torus. -/
theorem toSeqDom_truncate [NeZero R] (n : ℕ) : (D.truncate n).toSeqDom = D.toSeqDom.truncate n := by
  unfold toSeqDom Lattices.SeqDom.truncate
  congr 1
  funext j
  by_cases h : j ≤ n
  · simp only [truncate_Ω_of_le h, ite_eq_left h]
  · simp only [truncate_Ω_of_lt (Nat.lt_of_not_ge h), ite_eq_right h, Scales.toTorus_empty]

/-! ### The torus sequence -/

variable (S e he R) in
/-- **The torus sequence** `𝕋 = Ω_1 = ⋯ = Ω_p`, `Ω_j = ∅` for `j > p` (Core,
`thm:small-field-step`: the domains `Ω_1 = ⋯ = Ω_{n+1} = 𝒪 = Λ = 𝕋` of the *torus setting* of the
step `n`, with `p = n + 1`).  Every condition of `def:sequence` holds trivially: the domains are
unions of cubes of every grid, and the separation is vacuous, either `Ω_j^c = ∅` or
`Ω_{j+1} = ∅`. -/
def torus (p : ℕ) (hp : p ≤ S.k) : DomainSeq S e he R where
  Ω j := if j ≤ p then univ else ∅
  Ω_zero := by simp
  Ω_succ_subset j := by
    split_ifs
    · exact Subset.rfl
    · omega
    · exact empty_subset _
    · exact Subset.rfl
  Ω_eq_empty j hj := by simp only [ite_eq_right_iff]; omega
  isUnion j _ := by
    split_ifs
    · exact CubeGrid.isUnion_univ
    · exact CubeGrid.isUnion_empty
  sep j _ _ := by
    split_ifs
    · rw [compl_univ]
      exact distGE_empty_left _ _
    all_goals first | omega | exact distGE_empty_right _ _

/-- The domains of the torus sequence: `𝕋` up to the order `p`, `∅` after it. -/
theorem torus_Ω (p : ℕ) (hp : p ≤ S.k) (j : ℕ) :
    (torus S e he R p hp).Ω j = if j ≤ p then univ else ∅ :=
  rfl

@[simp]
theorem torus_Ω_of_le {p : ℕ} {hp : p ≤ S.k} {j : ℕ} (h : j ≤ p) :
    (torus S e he R p hp).Ω j = univ := by
  simp [torus_Ω, h]

@[simp]
theorem torus_Ω_of_lt {p : ℕ} {hp : p ≤ S.k} {j : ℕ} (h : p < j) :
    (torus S e he R p hp).Ω j = ∅ := by
  simp [torus_Ω, Nat.not_le.2 h]

/-- **The torus sequence is a truncation**: truncating it after an order `n ≤ p` gives the torus
sequence of the order `n`. -/
theorem truncate_torus {p : ℕ} (hp : p ≤ S.k) {n : ℕ} (hn : n ≤ p) :
    (torus S e he R p hp).truncate n = torus S e he R n (hn.trans hp) := by
  simp only [truncate, torus, DomainSeq.mk.injEq]
  funext j
  split_ifs <;> first | rfl | omega

end DomainSeq

end WilsonLoop

end CoreLean
