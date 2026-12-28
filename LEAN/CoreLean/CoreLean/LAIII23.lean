module

public import CoreLean.GridWalkScalar
public import CoreLean.LAConsGoodBg

@[expose] public section

/-! # `prop:localised-action`(iii): the scales of the sites of `□^{∼4}` in the walk sequence

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "By Lemma
`lem:term-geometry`(i) the sites of `□^{∼4}` lie in blocks of points of `𝐁` at scales `j(y)` of the old sequence with
`max{l − 1, 1} ⩽ j(y) ⩽ min{l + 1, n}`". With `m = l − 1` this is the hypothesis of `fieldBounds_cube` (`i = m`,
the scales between `m` and `m + 2`) in the walk sequence of the step.

* `sc_walk_le_sc`: the scale of a site in the walk sequence is at most its scale in `S` (the domains of the walk
  sequence are those of `S` up to `n`, and empty above).
* `cube4_scale_walk`: for a cube of `consK3` (`1 ⩽ m`, `ζ_□ ≢ 0`), the sites of `□^{∼4}` have in the walk sequence scales
  between `m` and `m + 2` (`le_sc_walk`, `cube4_sub_Omega`; `cube4_scale`, `sc_walk_le_sc`). -/

open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies StepCubes

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The scale in the walk sequence is at most the scale in `S`.** -/
theorem sc_walk_le_sc (x : Site (SequenceAverages.N0 (TT))) :
    ((TT).toDomSeq).sc x ≤ (S.toDomSeq).sc x := by
  rcases Nat.eq_zero_or_pos (((TT).toDomSeq).sc x) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hle := CoreLean.GridMaps.walkSeq_sc_le S mw hmw' hC x
  have hP := Nat.findGreatest_of_ne_zero (P := fun m => (TT).ef x ∈ (TT).Ω m) rfl hpos.ne'
  have h2 : (TT).ef x ∈ (if ((TT).toDomSeq).sc x ≤ n then S.Ω (((TT).toDomSeq).sc x) else ∅) := hP
  rw [ite_eq_left_iff.2 (fun h => absurd hle h)] at h2
  let x' : Site (SequenceAverages.N0 S) := x
  have h3 : S.ef x' ∈ S.Ω (((TT).toDomSeq).sc x) := h2
  rw [← SeqDom.mem_toDomSeq_Ω] at h3
  exact (Blocks.DomSeq.mem_iff (S.toDomSeq) x' _).1 h3

/-- **The scales of the sites of `□^{∼4}` in the walk sequence** (see the module documentation). -/
theorem cube4_scale_walk (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // RetainedSmallField.IsGood S m k}) (hm1 : 1 ≤ (m : ℕ))
    (h : ∃ y, RetainedSmallField.seqZeta S n (some ⟨m, k⟩) y ≠ 0) :
    ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
      (m : ℕ) ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ (m : ℕ) + 2 := by
  intro x hx
  have hmn' : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
  have hmk : (m : ℕ) ≤ S.k := by omega
  have h1 := le_sc_walk S n mw hmw' hC hmn'
    (S.Ω_anti (Nat.le_succ _) (RetainedSmallField.cube4_sub_Omega S hmk k.1 k.2 hx))
  have h2 := (RetainedSmallField.cube4_scale S hn hR hΩ m k h x hx).2
  exact ⟨h1, le_trans hm1 h1, (sc_walk_le_sc S n mw hmw' hC x).trans h2⟩

end RetainedUnit
end CoreLean
