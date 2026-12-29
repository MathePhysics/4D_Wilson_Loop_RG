module

public import CoreLean.WilsonLoop.Core.LocalisationGrid
public import CoreLean.WilsonLoop.Core.SequenceLevelMove

/-!
# The rows of the constraint field on the old sequence of a step

The constraint field `𝔟 = a_n⁻¹B'` of Core `lem:remainder-local` lives on the bonds `𝖻(𝒪)` of
`T^{(n)}` which meet `Ω_{n+1}`, and vanishes on the other bonds of the layer `n`.  The rows
`Lattices.SeqDom.localisationRows` select the bonds of the layer `n` whose first end lies in `Ω_n`
and whose bond of `T^{(n)}` lies in the selection, as `lem:step-field`(i) asks.  On the old
sequence of a sequence of domains the first condition is implied by the second, for a selection of
bonds meeting `Ω_{n+1}`: by the separation `eq:separation` the first end of such a bond lies in
`Ω_n`.  So the rows are exactly the source's `𝔟`.

## Main statements

* `DomainSeq.isLevelRow_walkSeq_iff`: on the old sequence read with the block size of the walks,
  a bond of the layer `n` is a row of the selection if and only if its bond of `T^{(n)}` is in it.

## References

* Core `def:sequence`, `eq:separation`, `eq:layers`, `lem:remainder-local`, `lem:step-field`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal RetainedUnit
  WalkFamilies

variable {S : Scales} {e R n w : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
  (hn : n < S.k) (hw : w ≤ e)

local notation "Wseq" => walkSeq D.toSeqDom n w hw (retained_base_cells hw)

/-- **The rows of a selection of bonds meeting `Ω_{n+1}` are those of the selection** (Core
`lem:remainder-local`, `lem:step-field`(i)): on the old sequence of a sequence of domains, read with
the block size of the walks, a bond of the layer `n` is a row of `Lattices.SeqDom.localisationRows`
if and only if its bond of `T^{(n)}` is in the selection; the condition on its first end holds by
`DomainSeq.centre_mem_Ω_of_mem_bondsMeeting`.  So the rows are the source's `𝔟` on `𝖻(𝒪)`. -/
theorem DomainSeq.isLevelRow_walkSeq_iff {E : Finset (Fin 4 × Site (S.cellNum n))}
    (hE : E ⊆ S.bondsMeeting n hn.le (D.Ω (n + 1))) (c : LBond Wseq) :
    c.IsLevelRow (T := Wseq) (Scales.cellNum_eq_nn hn.le).symm E ↔
      c.scale = n ∧ c.levelBond (T := Wseq) (Scales.cellNum_eq_nn hn.le).symm ∈ E := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hc, hb⟩ ↦ ⟨hc, ?_, hb⟩⟩
  rw [← D.emb_centre_walkSeq_levelBond hn.le hw c hc]
  change S.emb _ ∈ (if n ≤ n then S.toTorus (D.Ω n) else ∅)
  rw [ite_eq_left (le_refl n), Scales.emb_mem_toTorus]
  exact D.centre_mem_Ω_of_mem_bondsMeeting hn (hE hb)

end CoreLean.WilsonLoop
