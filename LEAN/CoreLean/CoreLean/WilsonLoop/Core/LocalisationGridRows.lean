module

public import CoreLean.WilsonLoop.Core.LocalisationGrid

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

* `DomainSeq.centre_mem_Ω_of_mem_bondsMeeting`: the first end of a bond of `T^{(n)}` meeting
  `Ω_{n+1}` lies in `Ω_n`.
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
  (hn : n < S.k)

/-- **The first end of a bond of `T^{(n)}` meeting `Ω_{n+1}` lies in `Ω_n`** (Core `def:sequence`,
`eq:separation`): the two ends are `L^n` apart, much less than the separation `R M L^n`.  This is
`lem:layer-bonds`(i), which upstream proves on the level lattice of a `SeqDom`
(`RetainedUnit.box_point_mem_Ω`). -/
theorem DomainSeq.centre_mem_Ω_of_mem_bondsMeeting {b : Fin 4 × Site (S.cellNum n)}
    (hb : b ∈ S.bondsMeeting n hn.le (D.Ω (n + 1))) : (S.cells n hn.le).centre b.2 ∈ D.Ω n := by
  rcases Scales.mem_bondsMeeting.1 hb with h | h
  · exact D.Ω_succ_subset n h
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [D.Ω_zero]
    exact Finset.mem_univ _
  by_contra hc
  have hsep := D.sep n hpos hn _ (Finset.mem_compl.2 hc) _ h
  have hd : R * S.L ^ e * S.L ^ n + 1 ≤ S.L ^ n - 1 :=
    hsep.trans (Nat.sub_le_sub_right ((S.cells n hn.le).dinf_centre_add_unit_le b.2 b.1) 1)
  have hR : 1 ≤ R * S.L ^ e := Nat.one_le_iff_ne_zero.2
    (mul_ne_zero (NeZero.ne R) (pow_ne_zero _ S.L_pos.ne'))
  have hL := Nat.le_mul_of_pos_left (S.L ^ n) hR
  omega

variable (hw : w ≤ e)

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
