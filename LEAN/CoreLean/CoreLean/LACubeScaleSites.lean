module

public import CoreLean.OldTerms
public import CoreLean.NearDataGeom
public import CoreLean.SeqDomFine

@[expose] public section

/-! # The scales of the sites of `□^{∼4}`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "By Lemma `lem:term-geometry`(i)
the sites of `□^{∼4}` lie in blocks of points of `𝐁` at scales `j(y)` of the old sequence with
`max{l − 1, 1} ⩽ j(y) ⩽ min{l + 1, n}`". `cube4_scale`: for a cube `k` of `𝒢_{m+1}` whose function does not vanish
identically, `□₀ ⊂ Ω_{m+1}` and `□₀ ∩ Ω_{m+3} = ∅` (`term_geometry_i`), so the scale of a site of `□^{∼4} ⊂ □₀` is
`m + 1` or `m + 2` (the scale being the largest index of a domain containing the site). -/

open Set

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

/-- **The scales of the sites of `□^{∼4}`** (see the module documentation). -/
theorem cube4_scale (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (h : ∃ y, seqZeta S n (some ⟨m, k⟩) y ≠ 0) :
    ∀ x ∈ fineSet S (cube4 S m k.1), (m : ℕ) + 1 ≤ (S.toDomSeq).sc x ∧ (S.toDomSeq).sc x ≤ (m : ℕ) + 2 := by
  obtain ⟨h1, h2⟩ := term_geometry_i hn hR hΩ m k h
  intro x hx
  have hx0 : S.ef x ∈ cube0 S m k.1 := cube4_sub_cube0 S (by omega) k.1 hx
  have hiff : ∀ j, S.ef x ∈ S.Ω j ↔ j ≤ (S.toDomSeq).sc x := fun j => by
    rw [← SeqDom.mem_toDomSeq_Ω]; exact Blocks.DomSeq.mem_iff _ x j
  refine ⟨(hiff _).1 (h1 hx0), ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : S.ef x ∈ S.Ω ((m : ℕ) + 3) := (hiff _).2 (by omega)
  exact (Set.eq_empty_iff_forall_notMem.1 h2) _ ⟨hx0, hmem⟩

/-- **The sites of `□^{∼4}` of a good cube have scales at least `m + 1`**: `□^{∼4} ⊂ □₀ ⊂ □^{∼8} ⊂ Ω_{m+1}`. -/
theorem cube4_scale_good (S : SeqDom) {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) (hk : IsGood S m k) :
    ∀ x ∈ fineSet S (cube4 S m k), m + 1 ≤ (S.toDomSeq).sc x := by
  intro x hx
  have hs := stepSide_pos S m
  have hx0 : S.ef x ∈ cube0 S m k := cube4_sub_cube0 S hm k hx
  have hc0 : ‖S.ef x - cornerPt S m k‖ ≤ 6 * stepSide S m := by
    have := hx0
    rw [cube0_eq_cell S hm k, mem_cell] at this; linarith
  have hΩ : S.ef x ∈ S.Ω (m + 1) := hk ((mem_cube8 hm k).2 (hc0.trans (by linarith)))
  rw [← SeqDom.mem_toDomSeq_Ω] at hΩ
  exact (Blocks.DomSeq.mem_iff _ x _).1 hΩ

/-- **`□^{∼4}` of a good cube lies in `Ω_{m+1}`**: `□^{∼4} ⊂ □₀ ⊂ □^{∼8} ⊂ Ω_{m+1}`. -/
theorem cube4_sub_Omega (S : SeqDom) {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) (hk : IsGood S m k) :
    cube4 S m k ⊆ S.Ω (m + 1) := by
  intro w hw
  have hs := stepSide_pos S m
  have hw0 : w ∈ cube0 S m k := cube4_sub_cube0 S hm k hw
  have hc0 : ‖w - cornerPt S m k‖ ≤ 6 * stepSide S m := by
    rw [cube0_eq_cell S hm k, mem_cell] at hw0; linarith
  exact hk ((mem_cube8 hm k).2 (hc0.trans (by linarith)))

end RetainedSmallField
end CoreLean
