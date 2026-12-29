module

public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# A sequence of domains truncated after the order `n` and continued by a domain

The proofs of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compare a sequence of
domains `Σ_1 ⊃ ⋯ ⊃ Σ_n` with the sequences `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` which continue it by a domain `𝒪`
of the order `n + 1`: the new sequence of a step (`def:step-setting`, `𝒪 = Ω_{n+1}`), and the
sequence `𝒮` of the cube of a failed deviation test (`lem:deviation-test-action`).  This file
defines that sequence, for a domain `𝒪 ⊆ Σ_n` which is a union of cubes of `π^M_{n+1}` and lies
at the distance of the separation from `Σ_nᶜ`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.truncateSucc D n O`: the sequence with the domains `Ω_j` of `D`
  for `j ≤ n`, `O` for `j = n + 1` and `∅` above.

## Main statements

* `truncateSucc_Ω_of_le`, `truncateSucc_Ω_succ`, `truncateSucc_Ω_of_lt`: its domains.
* `truncate_truncateSucc`: truncated after `n` it is the truncation of `D`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **The sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n ⊃ O`** (Core, `def:step-setting`, the proof of
`lem:deviation-test-action`): the domains `Ω_j` of `D` for `j ≤ n`, a domain `O` for `j = n + 1`
and `∅` above; for `n < k`, a union `O ⊆ Ω_n` of cubes of `π^M_{n+1}` with
`dist(Ω_nᶜ, O) > R M a_n` when `n ≥ 1`. -/
def truncateSucc (n : ℕ) (O : Finset (Site S.size)) (hn : n < S.k)
    (hO : (S.grid (e + (n + 1)) (by omega)).IsUnion O) (hsub : O ⊆ D.Ω n)
    (hsep : 1 ≤ n → DistGE (R * S.L ^ e * S.L ^ n + 1) (D.Ω n)ᶜ O) : DomainSeq S e he R where
  Ω j := if j ≤ n then D.Ω j else if j = n + 1 then O else ∅
  Ω_zero := by simp [D.Ω_zero]
  Ω_succ_subset j := by
    by_cases h : j + 1 ≤ n
    · simp only [h, show j ≤ n by omega, ↓reduceIte]
      exact D.Ω_succ_subset j
    by_cases h' : j = n
    · subst h'
      simpa using hsub
    · simp only [h, show ¬ j + 1 = n + 1 by omega, ↓reduceIte]
      exact empty_subset _
  Ω_eq_empty j hj := by simp [show ¬ j ≤ n by omega, show ¬ j = n + 1 by omega]
  isUnion j hj := by
    by_cases h : j ≤ n
    · simpa [h] using D.isUnion j hj
    by_cases h' : j = n + 1
    · subst h'
      simpa using hO
    · simpa [h, h'] using CubeGrid.isUnion_empty
  sep j hj1 hjk := by
    by_cases h : j + 1 ≤ n
    · simp only [h, show j ≤ n by omega, ↓reduceIte]
      exact D.sep j hj1 hjk
    by_cases h' : j = n
    · subst h'
      simpa using hsep hj1
    · simp only [h, show ¬ j + 1 = n + 1 by omega, ↓reduceIte]
      exact distGE_empty_right _ _

variable {D} {n : ℕ} {O : Finset (Site S.size)} {hn : n < S.k}
  {hO : (S.grid (e + (n + 1)) (by omega)).IsUnion O} {hsub : O ⊆ D.Ω n}
  {hsep : 1 ≤ n → DistGE (R * S.L ^ e * S.L ^ n + 1) (D.Ω n)ᶜ O}

theorem truncateSucc_Ω (j : ℕ) :
    (D.truncateSucc n O hn hO hsub hsep).Ω j =
      if j ≤ n then D.Ω j else if j = n + 1 then O else ∅ :=
  rfl

@[simp]
theorem truncateSucc_Ω_of_le {j : ℕ} (h : j ≤ n) :
    (D.truncateSucc n O hn hO hsub hsep).Ω j = D.Ω j := by
  simp [truncateSucc_Ω, h]

@[simp]
theorem truncateSucc_Ω_succ : (D.truncateSucc n O hn hO hsub hsep).Ω (n + 1) = O := by
  simp [truncateSucc_Ω]

@[simp]
theorem truncateSucc_Ω_of_lt {j : ℕ} (h : n + 1 < j) :
    (D.truncateSucc n O hn hO hsub hsep).Ω j = ∅ := by
  simp [truncateSucc_Ω, show ¬ j ≤ n by omega, show ¬ j = n + 1 by omega]

/-- Truncated after the order `n`, the continued sequence is the truncation of `D`. -/
theorem truncate_truncateSucc : (D.truncateSucc n O hn hO hsub hsep).truncate n = D.truncate n :=
  DomainSeq.ext <| funext fun j ↦ by
    rcases le_or_gt j n with h | h
    · rw [truncate_Ω_of_le h, truncate_Ω_of_le h, truncateSucc_Ω_of_le h]
    · rw [truncate_Ω_of_lt h, truncate_Ω_of_lt h]

end DomainSeq

end WilsonLoop

end CoreLean
