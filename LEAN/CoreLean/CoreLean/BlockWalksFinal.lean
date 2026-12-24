module

public import CoreLean.BlockWalksTrunc
public import CoreLean.BlockWalksIII

@[expose] public section

/-! # `lem:block-walks` (core l. 10234)

`block_walks : BlockWalksStatement G hD RW`: (i) `block_walks_family`, `block_walks_expansion`, `entry_le_of_family`
(the walks `tripleWalk`, radii `0`, the terms independent of the second entry); (ii) `trunc_summable`, `trunc_local`,
`trunc_analytic`, `trunc_cov`, `trunc_entry_le`; (iii) `block_walks_iii`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

open Classical in
/-- **`lem:block-walks`.** -/
theorem block_walks (G : GaugeGroup N) : BlockWalksStatement G hD RW := by
  intro _ hsep _ RM E F1 β δ₀ hδ₀ hr4 hr8 hlog 𝔔 Clf Bw' IQ IG IQs ωQ bQ KQ ωG bG KG ωQs bQs KQs hQ hG hQs
    hradQ hradG hradQs hindQ hindG hindQs h𝔔 CY J KY
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hδ : 0 ≤ δ₀ / 16 := by positivity
  obtain ⟨bY, hY⟩ := block_walks_family hsep hδ₀ hr4 hr8 hlog hQ hG hQs
  have hradY : ∀ t, ∀ c ∈ (tripleWalk ωQ ωG ωQs t).cubes, c.2 = 0 := by
    intro t c hc
    rw [tripleWalk_cubes] at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hradQ _ c hc
      · exact hradG _ c hc
    · exact hradQs _ c hc
  refine ⟨tripleWalk ωQ ωG ωQs, fun t => tripleWalk_cubes ωQ ωG ωQs t, bY, hY, hradY, ?_, ?_, ?_, ?_, ?_⟩
  · -- the terms do not depend on the second entry
    intro t Φ Φ' h
    show (KQ t.1.1 Φ).comp ((KG t.1.2.1 Φ).comp (KQs t.1.2.2 Φ)) =
      (KQ t.1.1 Φ').comp ((KG t.1.2.1 Φ').comp (KQs t.1.2.2 Φ'))
    rw [hindQ _ _ _ h, hindG _ _ _ h, hindQs _ _ _ h]
  · -- the entries
    intro t Φ hΦ c c' Z
    exact entry_le_of_family hRM hY t Φ hΦ c c' Z
  · -- the expansion of `QGQ^*`
    intro Φ Qop Gop Qsop hΦ hEQ hEG hEQs
    exact block_walks_expansion hsep hδ₀ hr4 hr8 hlog hQ hG hQs Φ Qop Gop Qsop hΦ hEQ hEG hEQs
  · -- (ii)
    intro q hq
    have hs : ∀ t ∈ {t : J | (tripleWalk ωQ ωG ωQs t).X ⊆ enl q (32 * S.L)},
        (tripleWalk ωQ ωG ωQs t).X ⊆ enl q (32 * S.L) := fun t ht => ht
    refine ⟨fun Φ hΦ => trunc_summable hRM hδ hY _ _ hs Φ hΦ, fun Φ Φ' h => trunc_local hY _ _ hs Φ Φ' h,
      fun U v W _ _ φ hv hΦ => trunc_analytic hRM hδ hY h𝔔 _ _ hs _ U v φ hv hΦ,
      fun Φ u hu hΦ hΦu f => trunc_cov hRM hδ hY _ _ hs _ Φ u hu hΦ hΦu f, ?_⟩
    intro Φ Qop Gop Qsop hΦ hEQ hEG hEQs _ c hc c' hc' Z
    have hexp := block_walks_expansion hsep hδ₀ hr4 hr8 hlog hQ hG hQs Φ Qop Gop Qsop hΦ hEQ hEG hEQs
    have hCY : 0 ≤ CY := by
      have h := hY.majorant q 0 ∅ (fun ι h => absurd h (Finset.notMem_empty ι))
      rwa [Finset.sum_empty] at h
    have h := trunc_entry_le (hD := hD) hsep hδ hCY hY hradY hq Φ hΦ _ hexp c c' hc hc' Z
    rwa [show δ₀ / 16 / 2 = δ₀ / 32 by ring] at h
  · -- (iii)
    intro q c c' hc'
    exact block_walks_iii hD q c c' hc'

end WalkFamilies
end CoreLean

end
