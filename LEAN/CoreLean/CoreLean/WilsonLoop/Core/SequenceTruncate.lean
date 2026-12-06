import CoreLean.RetainedGaugeTruncation
import CoreLean.WilsonLoop.Core.SeqDomBridge

/-!
# The truncation of a sequence of domains — the old sequence of a step

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) from the scale
`n` to the scale `n + 1` compares the given (*new*) sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_{n+1}` with the
*old* sequence `𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`, whose layers are those of the new sequence for `j < n` and
whose layer at the scale `n` is `Ω_n^{(n)}`.  The operators of the form of the unit lattice
(`def:unit-form`) are those of the old sequence.  This file defines the truncation of a sequence
of domains after the order `n`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.truncate D n`: the sequence with the domains `Ω_j` of `D` for
  `j ≤ n` and `∅` for `j > n`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.truncate_Ω_of_le`, `truncate_Ω_of_lt`: its domains.
* `CoreLean.WilsonLoop.DomainSeq.truncate_eq_self_of_Ω_succ_eq_empty`, `truncate_k`: truncating
  after an order beyond which the domains are empty does not change the sequence.
* `CoreLean.WilsonLoop.DomainSeq.toSeqDom_truncate`: the truncation is upstream's
  `Lattices.SeqDom.truncate` (`RetainedGaugeTruncation.lean`), on which the old sequence of a step
  is defined (`DomainSeq.oldSeqDom`).

## References

* Core, `def:sequence`, `def:step-setting`.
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

end DomainSeq

end WilsonLoop

end CoreLean
