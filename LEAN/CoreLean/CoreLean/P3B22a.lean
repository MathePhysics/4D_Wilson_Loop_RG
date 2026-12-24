module

public import CoreLean.P3B21

@[expose] public section

/-! # `lem:layer-pair`(i), P3B22a: the units near a site

By the separation of a sequence of domains (`RM ≥ 2L`), a site within `a₀` of a site of the layer `j` lies in the
domain `j - 1`: its scale is at least the scale of the given site minus one, and its unit `ℓ` at least `ℓ/L` of the
given site (the units of the plaquettes of the star of a bond, in the proof of `lem:layer-pair`(i)).
* `sc_le_succ_of_near`, `vectorBlockSpacing_ge_of_near`. -/

open Set

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths RetainedVariational WalkLocal

/-- **The scale drops by at most one within `a₀`.** -/
theorem sc_le_succ_of_near (T : SeqDom) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (x z : Site (SequenceAverages.N0 T)) (hd : dist (T.ef z) (T.ef x) ≤ a0 T) :
    T.toDomSeq.sc x ≤ T.toDomSeq.sc z + 1 := by
  rcases Nat.eq_zero_or_pos (T.toDomSeq.sc x) with h0 | hpos
  · omega
  obtain ⟨j, hj⟩ : ∃ j, T.toDomSeq.sc x = j + 1 := ⟨T.toDomSeq.sc x - 1, by omega⟩
  have hx : T.ef x ∈ T.Ω (j + 1) := by rw [← hj]; exact T.ef_mem_sc x
  have hz : T.ef z ∈ T.Ω j := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · rw [hj0, T.Ω_zero]; trivial
    · by_contra hzn
      have hk : j < T.k := by have := T.toDomSeq.sc_le x; change T.toDomSeq.sc x ≤ T.k at this; omega
      have hsep := T.sep j hjpos hk ⟨_, hzn⟩ ⟨_, hx⟩
      have h2 := setDist_le (show T.ef z ∈ (T.Ω j)ᶜ from hzn) hx
      have hRMr : (2 : ℝ) * T.L ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
      have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
      have ha : a0 T ≤ sp T.L T.k j := by
        have := T.sp_mono (Nat.zero_le j)
        simpa [sp, a0] using this
      have hspj := Lattices.sp_pos (k := T.k) T.Lpos j
      have h3 : sp T.L T.k j < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k j := by nlinarith
      linarith
  have := (T.toDomSeq.mem_iff z j).1 hz
  omega

/-- **The unit drops by at most a factor `L` within `a₀`.** -/
theorem vectorBlockSpacing_ge_of_near (T : SeqDom) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (x z : Site (SequenceAverages.N0 T)) (hd : dist (T.ef z) (T.ef x) ≤ a0 T) :
    vectorBlockSpacing T x ≤ T.L * vectorBlockSpacing T z := by
  have h := sc_le_succ_of_near T hRM x z hd
  unfold vectorBlockSpacing
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hp : (T.L : ℝ) ^ T.toDomSeq.sc x ≤ (T.L : ℝ) ^ (T.toDomSeq.sc z + 1) := pow_le_pow_right₀ hL h
  rw [pow_succ] at hp
  have ha := a0_pos T
  nlinarith

end CoreLean.RetainedSmallField

end
