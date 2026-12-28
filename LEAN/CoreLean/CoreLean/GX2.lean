module

public import CoreLean.GX1

@[expose] public section

/-! # `lem:g-walks`: the family of `𝒵^P_□` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): at the configurations small on `□̃⁹` with
`α + α₁ ≤ c` the inputs of `gwZP_family` hold (`cube_inputs_adm`, `gwZP_HB_adm`); the constants of the local sequence
are those of the given one (`Cv_cubeT`, `Csc_cubeT`, `L_cubeT`).
* `gwZP_family_U`. -/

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
/-- **The family of `𝒵^P_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, data → sources, with the constants
`(zPConst(√N C_v), 0, (7/16)δ_sf,0)`. -/
theorem gwZP_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (zPConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) (dsf0 S)) 0
          (7 / 8 * dsf0 S / 2) ω
          (fun _ => zPConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) (dsf0 S))
          (fun q => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q Φ) := by
  obtain ⟨m1, hm1, c1, hc1, hHBu⟩ := gwZP_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S hSh hM3 hRM21 hnn hM hR e m' hme heM he hm hRe ΩD hD hWD RW hRW cw hcw
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_max_right _ _) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCv := (SFBounds.consts_nonneg S hδ0 hCs hCN (le_refl 0)).2.2
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hb : 0 ≤ zPConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) (dsf0 S) := by
    unfold zPConst; positivity
  refine gwZP_family hme heM hD G hG he hmm hnn RW hRW (c := min c1 c2) hcw hb
    (by have := dsf0_pos S; positivity) ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans (min_le_right _ _)) hs
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hM3 hRM21 hnn hM hR hme heM he hm1' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans (min_le_left _ _)) hs
    rw [Cv_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM] at h
    exact h

end WalkFamilies
end CoreLean

end
