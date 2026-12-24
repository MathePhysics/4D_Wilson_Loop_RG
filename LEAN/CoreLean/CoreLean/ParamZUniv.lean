module

public import CoreLean.ParamOne
public import CoreLean.WalkHloc

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-1: the set `Z(σ₀)` on the torus

The proof of `lem:remainder-local`(i) takes the expansion of `eq:parameter-localisation` at `s = (1, …, 1)` on the
whole torus, with `σ₀` the cells of `π_n` not contained in the centre: then `Y(σ₀)` is the torus, and `Z(σ₀)`, the union
of the cubes `□̃⁴` of the cubes `□ ∈ 𝒟` with `□̃⁹ ⊆ Y(σ₀)`, contains every fine site, since every fine site lies in
`□̃⁰` of a cube `□ ∈ 𝒟` (a cube whose function `h_□` does not vanish there, `Σ_□h_□² = 1`).
* `exists_inD_enl0`: every fine site lies in `□̃⁰` of a cube of `𝒟`;
* `YSigma_all`: `Y(σ₀) = T^{(0)}`;
* `ef_mem_ZSigma_all`, `ZSigma_all_rows`: every fine site and the first end of every bond of the layers lie in `Z(σ₀)`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **Every fine site lies in `□̃⁰` of a cube `□ ∈ 𝒟`** (on the torus): a cube whose function `h_□` does not vanish
at the site, by `Σ_□h_□² = 1`. -/
theorem exists_inD_enl0 (hD : GridDirichlet S hM hR (Set.univ : Set Torus)) (x : Site (SequenceAverages.N0 S)) :
    ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ x ∈ enl q 0 := by
  have hsum := hW_sum S hM hR x
  obtain ⟨q, -, hq⟩ : ∃ q ∈ (Finset.univ : Finset (WalkBridge.toScales S hM hR).Idx), hW S hM hR q x ≠ 0 := by
    by_contra h
    push_neg at h
    rw [Finset.sum_eq_zero fun q hq => by rw [h q hq]; ring] at hsum
    exact zero_ne_one hsum
  refine ⟨q, ?_, ?_⟩
  · have hin : (WalkBridge.toDomains S hM hR).InD q := by
      by_contra hn
      apply hq
      show (WalkBridge.toDomains S hM hR).hpu q (WalkBridge.lift S x) = 0
      unfold Domains.hpu
      rw [if_neg hn]
    obtain ⟨ε, h1, h2, -⟩ := hin
    exact ⟨ε, h1, h2, fun _ _ _ => Set.mem_univ _⟩
  · have hd := dist_lt_of_hW_ne hM hR hq
    have hpos := sM_pos (S := S) q.1
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith

/-- **`Y(σ₀) = T^{(0)}`**: the cells of `π_n` cover the torus, and a cell not contained in the centre is a cell of
`σ₀`. -/
theorem YSigma_all (m n : ℕ) (Yc : Set Torus) :
    YSigma (S := S) m n Yc (paramCubes (S := S) m n Yc) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨y, hy, hxy⟩ := cells_cover (RetainedSmallField.gridSide_pos S m n) (S.ef x)
  by_cases hY : cell (piSide (S := S) m n) y ⊆ Yc
  · exact Or.inl (hY hxy)
  · exact Or.inr (Set.mem_biUnion ⟨hy, hY⟩ hxy)

/-- **Every fine site lies in `Z(σ₀)`.** -/
theorem ef_mem_ZSigma_all (hD : GridDirichlet S hM hR (Set.univ : Set Torus)) (m n : ℕ) (Yc : Set Torus)
    (x : Site (SequenceAverages.N0 S)) :
    S.ef x ∈ ZSigma hD m n Yc (paramCubes (S := S) m n Yc) := by
  obtain ⟨q, hq, hx⟩ := exists_inD_enl0 hD x
  refine ⟨q, hq, ?_, x, CoreLean.WalkFamilies.enl_mono q (by norm_num) hx, rfl⟩
  rw [YSigma_all]
  exact Set.subset_univ _

/-- `S.ef⁻¹' Z(σ₀)` is every fine site. -/
theorem ef_preimage_ZSigma_all (hD : GridDirichlet S hM hR (Set.univ : Set Torus)) (m n : ℕ) (Yc : Set Torus) :
    S.ef ⁻¹' ZSigma hD m n Yc (paramCubes (S := S) m n Yc) = Set.univ :=
  Set.eq_univ_of_forall fun x => ef_mem_ZSigma_all hD m n Yc x

/-- **The first end of every bond of the layers lies in `Z(σ₀)`.** -/
theorem ZSigma_all_rows (hD : GridDirichlet S hM hR (Set.univ : Set Torus)) (m n : ℕ) (Yc : Set Torus)
    (c : LBond S) : c.1.2.1 ∈ ZSigma hD m n Yc (paramCubes (S := S) m n Yc) := by
  rw [← BlockFormDirichlet.LayerBump.ef_initialFine S c]
  exact ef_mem_ZSigma_all hD m n Yc _

end WalkFamilies
end CoreLean
