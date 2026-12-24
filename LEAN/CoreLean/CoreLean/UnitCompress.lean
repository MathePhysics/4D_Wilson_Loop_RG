module

public import CoreLean.LieLeaves

@[expose] public section

/-!
# The unit terms absorb the compression to a set containing the bonds of `□̃⁰`

`prop:triple-set` applies the Green operator to the compression `π_Z f_𝔰` of the current. The terms of
`lem:local-units`(iii) end in `G_□h_□`: `h_□` vanishes off `□̃⁰` (`hWDir_zero_of_not_mem0`), and
`G_□ = cinv(π_{D_□}, ·)` reads its argument through `π_{D_□}` (`cinv_P`). At a bond of `D_□` at a site of `□̃⁰` which
is a bond of `Ω`, `π(h_□π(g)) = h_□π(π(g)) = h_□π(g) = π(h_□g)`; elsewhere `h_□` vanishes. Hence `G_□h_□π_Ω = G_□h_□`
as soon as the bonds at the sites of `□̃⁰` are bonds of `Ω`.
* `green_HL_piF1`, `unitG_comp_piF1`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators CompressedInverse

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **`G_□h_□` absorbs the compression**: `G_□h_□π_Ω = G_□h_□` when the bonds at the sites of `□̃⁰` are bonds of
`Ω`. -/
lemma green_HL_piF1 (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    {Ω : Set (Site (SequenceAverages.N0 S))} (hΩ : ∀ μ x, x ∈ enl q 0 → x ∈ bondsOf Ω μ)
    (g : Form1 N (SequenceAverages.N0 S)) :
    vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (piF1 hG Ω g)) =
      vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) g) := by
  have hc : ∀ y, vectorCubeGreen hM hR hme heM hD hG U q (piF1 hG (scalarCubeDir hM hR hme heM hD q) y) =
      vectorCubeGreen hM hR hme heM hD hG U q y := fun y =>
    cinv_P (piF1_idem hG (scalarCubeDir hM hR hme heM hD q)) (T := vectorCubeOp hM hR hme heM hD hG U q) y
  rw [← hc, ← hc (HL (hWDir S hM hR hD q) g)]
  congr 1
  funext μ x
  show (bondsOf (scalarCubeDir hM hR hme heM hD q) μ).indicator
      (fun x => piProj hG (HL (hWDir S hM hR hD q) (piF1 hG Ω g) μ x)) x =
    (bondsOf (scalarCubeDir hM hR hme heM hD q) μ).indicator
      (fun x => piProj hG (HL (hWDir S hM hR hD q) g μ x)) x
  by_cases hxD : x ∈ bondsOf (scalarCubeDir hM hR hme heM hD q) μ
  · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxD]
    by_cases hx : x ∈ enl q 0
    · have e : piF1 hG Ω g μ x = piProj hG (g μ x) := by
        show (bondsOf Ω μ).indicator (fun x => piProj hG (g μ x)) x = _
        rw [Set.indicator_of_mem (hΩ μ x hx)]
      show piProj hG (((hWDir S hM hR hD q x : ℝ) : ℂ) • piF1 hG Ω g μ x) =
        piProj hG (((hWDir S hM hR hD q x : ℝ) : ℂ) • g μ x)
      rw [e, proj_smul, proj_smul, proj_of_mem hG (proj_mem hG _)]
    · rw [HL_apply_zero _ _ μ (hWDir_zero_of_not_mem0 hD hx), HL_apply_zero _ _ μ (hWDir_zero_of_not_mem0 hD hx)]
  · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD]

/-- **The unit terms absorb the compression**: `h_□G_□h_□π_Ω = h_□G_□h_□`. -/
lemma unitG_comp_piF1 (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    {Ω : Set (Site (SequenceAverages.N0 S))} (hΩ : ∀ μ x, x ∈ enl q 0 → x ∈ bondsOf Ω μ)
    (g : Form1 N (SequenceAverages.N0 S)) :
    HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) (piF1 hG Ω g))) =
      HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) g)) := by
  rw [green_HL_piF1 hG hme heM hD U q hΩ g]

end WalkFamilies
end CoreLean

end
