module

public import CoreLean.LAChartTransport
public import CoreLean.GWG2
public import CoreLean.GridVecGreen

@[expose] public section

/-! # The transport of the forms of an inner domain: the domain and the real values

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The transport `J = τ_*` of `1`-forms on a set
`Y ⊆ X` (`GridMap.transportF1L`: the form at the bond `(τ(x), μ)` is the form at `(x, μ)` for `x ∈ Y`, and `0` at the
other bonds) carries the first two hypotheses of `comparison_transport_real`:
* `transportF1L_lie`: forms with values in `𝔤` go to forms with values in `𝔤`;
* `transportF1L_piF1`: a form of the bonds of `Y` (`π_Y A = A`) goes to a form of the bonds of `τ(Y)`: at a bond
  `(τ(x), μ)` with both ends in `Y` the image of the end `x + e_μ` is `τ(x) + e_μ` (`GridMap.map_add_unit`), and at the
  other bonds the form vanishes. -/

open Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices SequenceAverages SequenceOperators

variable {N : ℕ} {T T' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- **The transport of a form with values in `𝔤` has values in `𝔤`.** -/
lemma GridMap.transportF1L_lie {G : GaugeGroup N} (τ : GridMap T T' n X) (Y : Set (Site (SequenceAverages.N0 T)))
    (A : Form1 N (SequenceAverages.N0 T)) (hA : ∀ μ x, A μ x ∈ G.lie) (μ : Fin 4) (y : Site (SequenceAverages.N0 T')) :
    τ.transportF1L Y A μ y ∈ G.lie := by
  obtain ⟨μ, rfl⟩ := τ.σ.surjective μ
  rw [GridMap.transportF1L_apply]
  by_cases hy : ∃ x, x ∈ Y ∩ X ∧ τ.map x = y
  · obtain ⟨x, ⟨hxY, hxX⟩, rfl⟩ := hy
    rw [τ.transportL_map_mem _ hxX hxY]
    exact hA μ x
  · rw [τ.transportL_nmem _ hy]
    exact G.zero_mem_lie

/-- **The transport of a form of the bonds of `Y` is a form of the bonds of `τ(Y)`** (see the module
documentation). -/
lemma GridMap.transportF1L_piF1 [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (τ : GridMap T T' n X)
    (hN : 3 ≤ SequenceAverages.N0 T) (hN' : 3 ≤ SequenceAverages.N0 T')
    {Y : Set (Site (SequenceAverages.N0 T))} {Y' : Set (Site (SequenceAverages.N0 T'))} (hYX : Y ⊆ X)
    (hYY : τ.map '' Y = Y') (A : Form1 N (SequenceAverages.N0 T)) (hA : piF1 hG Y A = A) :
    piF1 hG Y' (τ.transportF1L Y A) = τ.transportF1L Y A := by
  funext μ' y
  obtain ⟨μ, rfl⟩ := τ.σ.surjective μ'
  rw [piF1_apply]
  by_cases hy : ∃ x, x ∈ Y ∩ X ∧ τ.map x = y
  · obtain ⟨x, ⟨hxY, hxX⟩, rfl⟩ := hy
    rw [GridMap.transportF1L_apply, τ.transportL_map_mem _ hxX hxY]
    have hAx := congrFun (congrFun hA μ) x
    rw [piF1_apply] at hAx
    by_cases hb : x ∈ Y ∧ x + unit _ μ ∈ Y
    · rw [if_pos hb] at hAx
      have h1 : τ.map x ∈ Y' := hYY ▸ mem_image_of_mem _ hb.1
      have h2 : τ.map x + unit _ (τ.σ μ) ∈ Y' := by
        rw [← τ.map_add_unit hN hN' μ hxX (hYX hb.2)]
        exact hYY ▸ mem_image_of_mem _ hb.2
      rw [if_pos ⟨h1, h2⟩]
      exact hAx
    · rw [if_neg hb] at hAx
      rw [← hAx]
      split_ifs
      · exact WalkFamilies.piProj_zero hG
      · rfl
  · rw [GridMap.transportF1L_apply, τ.transportL_nmem _ hy]
    split_ifs
    · exact WalkFamilies.piProj_zero hG
    · rfl

end GridMaps
end CoreLean

end
