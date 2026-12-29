module

public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The regular fields are antitone in the domains

The set `𝔘_W(α)` of the regular fields of a sequence of domains (Core `def:regular-fields`(i),
`def:support`(i); `CoreLean.WilsonLoop.regularFields`) bounds the plaquettes and the currents in the
domains `Ω_j`; a sequence with smaller domains reads these bounds on fewer plaquettes and bonds.
This is the regularity part of Core `prop:comparison`(i).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.regularFields_subset_of_Ω_subset`: `𝔘_W(α)` of a sequence lies in
  that of every sequence of the same scales with smaller domains (any block size and separation).
* `CoreLean.WilsonLoop.DomainSeq.regularFields_subset_truncate`: in particular of a truncation.

## References

* Core `def:regular-fields`(i), `def:support`(i), `prop:comparison`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **`𝔘_W(α)` is antitone in the domains**: a field of the set `𝔘_W(α)` of a sequence of
domains `D` lies in that of every sequence `D'` of the same scales whose domains are contained in
those of `D`, in particular of a truncation of `D` (`regularFields_subset_truncate`). -/
theorem regularFields_subset_of_Ω_subset (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (W : Finset (Site S.size)) (hG : G.LieInput) (α : ℝ) :
    regularFields D W hG α ⊆ regularFields D' W hG α := fun _ ⟨hp, hb⟩ ↦
  ⟨fun j hj p hpW ↦ hp j hj p (plaquettesIn_mono (Finset.inter_subset_inter_left (hΩ j)) hpW),
    fun j hj b hbW hb' ↦ hb j hj b hbW (bondsIn_mono (hΩ j) hb')⟩

/-- A field of the set `𝔘_W(α)` of a sequence of domains lies in that of each truncation. -/
theorem regularFields_subset_truncate (D : DomainSeq S e he R) (n : ℕ) (W : Finset (Site S.size))
    (hG : G.LieInput) (α : ℝ) : regularFields D W hG α ⊆ regularFields (D.truncate n) W hG α :=
  regularFields_subset_of_Ω_subset D _ (D.truncate_Ω_subset n) W hG α

end DomainSeq

end CoreLean.WilsonLoop
