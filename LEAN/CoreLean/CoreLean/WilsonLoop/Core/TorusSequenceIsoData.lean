module

public import CoreLean.UnitLatticeIVLandau
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The isometries of a sequence which ends at a given level, and of the torus sequence

Upstream's isometries of a sequence (`RetainedSmallField.SignedPerm.IsoData`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:unit-lattice`(iv)(b)) carry, besides the
invariance of the domains, the conditions that the bonds of the layers and the determining set
lie at the levels `≤ J`.  These follow from the domains being empty above `J`
(`SignedPerm.IsoData.of_dom_of_Ω_eq_empty`).  On the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p`, whose
domains are `𝕋` and `∅` (`DomainSeq.torus_mem_Ω_iff`), every signed permutation with a
translation in `T^{(p)}` is an isometry (`DomainSeq.isoData_torus`).

## Main statements

* `CoreLean.RetainedSmallField.SignedPerm.IsoData.of_dom_of_Ω_eq_empty`: an isometry of a
  sequence whose domains are empty above `J`, from the invariance of the domains.
* `CoreLean.WilsonLoop.DomainSeq.torus_mem_Ω_iff`: a point lies in the domain `Ω_i` of the torus
  sequence of the order `p` if and only if `i ≤ p`.
* `CoreLean.WilsonLoop.DomainSeq.isoData_torus`: the isometries of the torus sequence.

## References

* Core `thm:unit-lattice`(iv)(b), `def:sequence`.
-/

@[expose] public section

open Set

namespace CoreLean

namespace RetainedSmallField.SignedPerm

open Lattices SequenceIndex

/-- **An isometry of a sequence whose domains are empty above `J`** (Core
`thm:unit-lattice`(iv)(b)): a signed permutation with a translation in `T^{(J)}` which preserves
the domains is an isometry in upstream's sense; the bonds of the layers and the points of the
determining set lie in the domains of their levels, hence at the levels `≤ J`. -/
theorem IsoData.of_dom_of_Ω_eq_empty {P : SignedPerm} {S : SeqDom} {J : ℕ}
    {t : Site (SequenceAverages.N0 S)} (le_k : J ≤ S.k) (mem : S.ef t ∈ S.TL J)
    (dom : ∀ i z, z ∈ S.Ω i ↔ P.applyT z + S.ef t ∈ S.Ω i) (empty : ∀ j, J < j → S.Ω j = ∅) :
    P.IsoData S J t where
  le_k := le_k
  mem := mem
  dom := dom
  lev q hq := by
    by_contra h
    rcases hq.2.2.1 with h1 | h1 <;> rw [empty _ (Nat.lt_of_not_ge h)] at h1 <;> exact h1
  levB q hq := by
    by_contra h
    have h1 : q.2 ∈ S.Ω q.1 := hq.2.1.1
    rw [empty _ (Nat.lt_of_not_ge h)] at h1
    exact h1
  empty := empty

end RetainedSmallField.SignedPerm

namespace WilsonLoop

namespace DomainSeq

open Lattices RetainedSmallField

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The domains of the torus sequence of the order `p` are `𝕋` up to `p` and `∅` after it**,
read on the torus of upstream's sequence. -/
theorem torus_mem_Ω_iff {p : ℕ} {hp : p ≤ S.k} {i : ℕ}
    {z : Tor (ellT (torus S e he R p hp).toSeqDom.L (torus S e he R p hp).toSeqDom.mT)} :
    z ∈ (torus S e he R p hp).toSeqDom.Ω i ↔ i ≤ p := by
  change z ∈ S.toTorus ((torus S e he R p hp).Ω i) ↔ _
  by_cases hi : i ≤ p
  · rw [torus_Ω_of_le hi, Scales.toTorus_univ]
    exact iff_of_true trivial hi
  · rw [torus_Ω_of_lt (Nat.lt_of_not_ge hi), Scales.toTorus_empty]
    exact iff_of_false (fun h ↦ h) hi

/-- **A signed permutation with a translation in `T^{(p)}` is an isometry of the torus sequence of
the order `p`** (`SignedPerm.IsoData`, Core `thm:unit-lattice`(iv)(b)): the domains `𝕋` and `∅`
of the sequence are invariant under every isometry of the torus. -/
theorem isoData_torus (P : SignedPerm) {p : ℕ} (hp : p ≤ S.k)
    {t : Site (SequenceAverages.N0 (torus S e he R p hp).toSeqDom)}
    (ht : (torus S e he R p hp).toSeqDom.ef t ∈ (torus S e he R p hp).toSeqDom.TL p) :
    P.IsoData (torus S e he R p hp).toSeqDom p t :=
  .of_dom_of_Ω_eq_empty hp ht (fun _ _ ↦ by rw [torus_mem_Ω_iff, torus_mem_Ω_iff])
    fun j hj ↦ eq_empty_of_forall_notMem fun _ ↦ by
      rw [torus_mem_Ω_iff]
      omega

end DomainSeq

end WilsonLoop

end CoreLean
