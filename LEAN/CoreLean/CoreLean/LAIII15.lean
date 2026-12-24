module

public import CoreLean.LAConstituents
public import CoreLean.LAIII2
public import CoreLean.LAIII3
public import CoreLean.LAIII10

@[expose] public section

/-! # `prop:localised-action`(iii): the sum over the indices of a term treated directly

BALABAN_CORE.tex, proof of `prop:localised-action`(iii): "at most `C_𝒢` indices have functions which do not vanish on the
cube, and at most `C_𝒢#(X)` on `X`".

`sum_index_triple`: for a term `(j, X, z)` and numbers `t(□) ⩾ 0` which vanish unless `ζ_□` does not vanish at a site of
`X`, and are at most `B` otherwise, `Σ_□ t(□) ⩽ C_𝒢#(X)B`: the indices with `ζ_□ ≠ 0` at a site of `X` are among those
with `ζ_□ ≠ 0` at a site of one of the cubes of `π_j` of `X`, the sites of `X` lying in `Λ_j`, at most `C_𝒢` per cube
(`card_zeta_cube_le`).
* `sum_index_triple`. -/

open Set Finset
open scoped Classical

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices DomainGrid SeqDom SequenceAverages

variable (S : SeqDom)

/-- **The sum over the indices of a term treated directly** (see the module documentation). -/
theorem sum_index_triple {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hML : S.L ^ 2 ≤ S.L ^ S.mM) (D : OldTermData S n) {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {z : Tor (ellT S.L S.mT)} (hτ : (OldTerm.triple j X z).Mem D) (hjk : j ≤ S.k) (t : GIdx S n → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i, t i ≤ if (∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ zetaSite i x ≠ 0) then B else 0) :
    ∑ i, t i ≤ ((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * ((cubesIn (scale_period S hjk) X).card : ℝ) * B := by
  have hτ' := hτ
  obtain ⟨hj1, hjn, -, hXl, -, hXΛ⟩ := hτ'
  set I := Finset.univ.filter fun i : GIdx S n => ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ zetaSite i x ≠ 0
    with hI
  -- the terms outside `I` vanish
  have hsum : ∑ i, t i ≤ ∑ i ∈ I, B := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : GIdx S n => ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X ∧ zetaSite i x ≠ 0)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : GIdx S n => ¬ ∃ x : Site (SequenceAverages.N0 S),
        S.ef x ∈ X ∧ zetaSite i x ≠ 0), t i ≤ 0 := Finset.sum_nonpos fun i hi => by
      have := ht i; rw [if_neg (Finset.mem_filter.1 hi).2] at this; exact this
    have h2 : ∑ i ∈ I, t i ≤ ∑ i ∈ I, B := Finset.sum_le_sum fun i hi => by
      have := ht i; rw [if_pos (Finset.mem_filter.1 hi).2] at this; exact this
    linarith
  -- the indices of `I` are those of the cubes of `X`
  obtain ⟨Cs, hCs, hXC, hch⟩ := hXl
  have hXsub : X ⊆ castP (scale_period S hjk) '' cubes _ _ (cubesIn (scale_period S hjk) X) := by
    rw [hXC]; exact union_sub_castP_cubes (scale_period S hjk) hCs
  have hIsub : I ⊆ (cubesIn (scale_period S hjk) X).biUnion fun k => Finset.univ.filter fun i : GIdx S n =>
      ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) (castP (scale_period S hjk) (centre _ _ k)) ∧
        S.ef x ∈ D.Λ j ∧ seqZeta S n i (S.ef x) ≠ 0 := by
    intro i hi
    obtain ⟨x, hxX, hxz⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨w, hw, hwx⟩ := hXsub hxX
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hw
    refine Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, ?_, hXΛ hxX, hxz⟩⟩
    rw [← castP_image_cube, ← hwx]
    exact mem_image_of_mem _ hwk
  have hcard : I.card ≤ (cubesIn (scale_period S hjk) X).card * (2 * (2 * S.L ^ 2 + 3) ^ 4 + 1) := by
    refine (Finset.card_le_card hIsub).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ k ∈ cubesIn (scale_period S hjk) X, (Finset.univ.filter fun i : GIdx S n =>
          ∃ x, S.ef x ∈ cell (gridSide S (S.L ^ S.mM) j) (castP (scale_period S hjk) (centre _ _ k)) ∧
            S.ef x ∈ D.Λ j ∧ seqZeta S n i (S.ef x) ≠ 0).card
        ≤ ∑ _k ∈ cubesIn (scale_period S hjk) X, (2 * (2 * S.L ^ 2 + 3) ^ 4 + 1) :=
          Finset.sum_le_sum fun k _ => card_zeta_cube_le S hn hR hΩ hML D (.triple j X z) hτ
            (castP_centre_mem_lat (scale_period S hjk) k)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  calc ∑ i, t i ≤ ∑ i ∈ I, B := hsum
    _ = (I.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((cubesIn (scale_period S hjk) X).card * (2 * (2 * S.L ^ 2 + 3) ^ 4 + 1) : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB
    _ = _ := by push_cast; ring

end RetainedSmallField
end CoreLean
