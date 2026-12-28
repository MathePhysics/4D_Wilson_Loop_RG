module

public import CoreLean.GX2

@[expose] public section

/-! # `lem:g-walks`: the family of `𝒬¹_E` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): at the configurations small on `□̃⁹` with
`α + α₁ ≤ c` the inputs of `gwQ1E_family` hold (`cube_inputs_adm`, `gwQ1E_HB_adm`).
* `gwQ1E_family_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **The family of `𝒬¹_E`** on `𝔔_w(c_w)` for every `c_w ≤ c`, data → sources, with the constants
`(2√N·√N K_C a₀⁴, −4, θ_C)`, radius `0`. -/
theorem gwQ1E_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
        IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (2 * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))) (-4) (thetaC S N) ω
          (fun _ => 2 * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
          (fun q => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q Φ) := by
  obtain ⟨m1, hm1, c1, hc1, hHBu⟩ := gwQ1E_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S hSh hRM21 hnn hM hR e m' hme heM he hm hRe ΩD hD hWD RW cw hcw
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_max_right _ _) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  have hK := KcC_nonneg S N
  have hb : 0 ≤ 2 * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) := by positivity
  refine gwQ1E_family hme heM hD G hG he hmm hnn RW (c := min c1 c2) hcw hb (thetaC_pos S N) ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans (min_le_right _ _)) hs
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hHBu S hSh hRM21 hnn hM hR hme heM he hm1' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans (min_le_left _ _)) hs

end WalkFamilies
end CoreLean

end
