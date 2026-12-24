module

public import CoreLean.BlockInverseRef
public import CoreLean.WalkLinkCount

@[expose] public section

/-! # `lem:block-inverse-walks`, (P4e): the spacings at the bonds of `𝐁_□`

For a cube `□ ∈ 𝒟_j` of the Dirichlet domain, the sites of `□̃⁰` (within `s_j` of the centre) have the scales `j − 1`,
`j`, `j + 1` (`near_mem_prev_gen`, `not_mem_Ω2_of_enl`), and a bond of the layers has the scale `j(c₋)` or `j(c₋) + 1`
(`layer_scale`). Hence for bonds `c, c'` with first ends in `□̃⁰` the factor of the scaled entries
`a_c a_{j(c₋)}² a_{c'}^{-3}` is at most `L⁷` (`spacing_ratio_le`). The core (l. 10333) takes the spacings `a_j` or
`a_{j+1}` there, which gives `L³`; that holds on the cube `□`, whose cell lies in `Ω_j`, but `□̃⁰` has twice its side, and
its sites need only lie in `Ω_{j-1}`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

include hD in
/-- **The scales of the sites of `□̃⁰`**: `j − 1 ≤ j(x) ≤ j + 1`. -/
lemma scale_of_enl0 {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR2 : 2 * S.L ≤ S.R)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ enl q 0) :
    (q.1 : ℕ) - 1 ≤ S.toDomSeq.sc x ∧ S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  have hx' : dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1 := hx
  push_cast at hx'
  rw [zero_add, one_mul] at hx'
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
    · rw [h0]; exact Nat.zero_le _
    · have hR' : ((1 : ℝ) + 1) * S.L ≤ (S.R : ℝ) := by
        have : ((2 * S.L : ℕ) : ℝ) ≤ (S.R : ℝ) := by exact_mod_cast hR2
        push_cast at this; linarith
      have hmem := near_mem_prev_gen (ρ := 1) hR'
        (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h1 (by rw [one_mul]; exact hx')
      -- `hx'` is the bound at the centre `cubeC`
      exact (S.toDomSeq.mem_iff x _).1 (S.mem_toDomSeq_Ω.2 hmem)
  · by_contra hn
    push_neg at hn
    have hmem := (S.toDomSeq.mem_iff x ((q.1 : ℕ) + 2)).2 (by omega)
    have hR4 : ((0 : ℕ) : ℝ) + 4 ≤ (S.R : ℝ) := by
      have : (4 : ℝ) ≤ (S.R : ℝ) := by exact_mod_cast (show 4 ≤ S.R by have := S.three_le_L; omega)
      push_cast; linarith
    exact not_mem_Ω2_of_enl hD hq (K := 0) hR4 (tcube_mono S _ _ (by norm_num) hx) (S.mem_toDomSeq_Ω.1 hmem)

include hD in
/-- **The spacing factor of the scaled entries on `𝐁_□`**: `a_c a_{j(c₋)}² a_{c'}^{-3} ≤ L⁷` for bonds of the layers with
first ends in `□̃⁰`. -/
theorem spacing_ratio_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (hR2 : 2 * S.L ≤ S.R)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {c c' : LBond S} (hc : cm c ∈ enl q 0)
    (hc' : cm c' ∈ enl q 0) :
    c.ac * vectorBlockSpacing S (cm c) ^ 2 * (c'.ac ^ 3)⁻¹ ≤ (S.L : ℝ) ^ 7 := by
  have hs := scale_of_enl0 hD hq hR2 hc
  have hs' := scale_of_enl0 hD hq hR2 hc'
  have hl := layer_scale hRM c
  have hl' := layer_scale hRM c'
  have hexp : c.scale + 2 * S.toDomSeq.sc (cm c) ≤ 3 * c'.scale + 7 := by
    have h1 : c.scale ≤ S.toDomSeq.sc (cm c) + 1 := hl.2
    have h2 : S.toDomSeq.sc (cm c') ≤ c'.scale := hl'.1
    omega
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  rw [ac_eq, ac_eq, vectorBlockSpacing]
  have hpos : 0 < (SequenceAverages.a0 S * (S.L : ℝ) ^ c'.scale) ^ 3 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  calc SequenceAverages.a0 S * (S.L : ℝ) ^ c.scale * (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc (cm c)) ^ 2
      = SequenceAverages.a0 S ^ 3 * (S.L : ℝ) ^ (c.scale + 2 * S.toDomSeq.sc (cm c)) := by ring
    _ ≤ SequenceAverages.a0 S ^ 3 * (S.L : ℝ) ^ (3 * c'.scale + 7) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hexp) (by positivity)
    _ = (S.L : ℝ) ^ 7 * (SequenceAverages.a0 S * (S.L : ℝ) ^ c'.scale) ^ 3 := by ring

end WalkFamilies
end CoreLean

end
