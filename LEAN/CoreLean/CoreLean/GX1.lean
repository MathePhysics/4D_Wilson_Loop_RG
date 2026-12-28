module

public import CoreLean.GT8

@[expose] public section

/-! # `lem:g-walks`: the family of `𝒜_{□,κ}` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): at the configurations small on `□̃⁹` with
`α + α₁ ≤ c` the inputs of `gwA_family` hold: the cone conditions and the three units (`cube_inputs_adm`) and the block
bound (`gwA_HB_adm`). The constants of the local sequence are those of the given one (`L_cubeT`, `dsf0_cubeT`,
`Csc_cubeT`, `Cg_congr`), so the numbers depend on `G`, `N`, and `h₀ = (L − 1)/2` only.
* `gwA_family_U`. -/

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
/-- **The family of `𝒜_{□,κ}`** on `𝔔_w(c_w)` for every `c_w ≤ c`, data → sources, with the constants
`(gwAConst(√N C_g(a)), 1, ⅞δ_sf,0)`. -/
theorem gwA_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (κ : Fin 4) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c a : ℝ, 0 < c ∧ 0 ≤ a ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S)) 1
          (7 / 8 * dsf0 S) ω
          (fun _ => gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S))
          (fun q => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q Φ) := by
  obtain ⟨m1, hm1, c1, a, hc1, ha, hHBu⟩ := gwA_HB_adm G hGc hG hconn h₀ hh₀ κ
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min c1 c2, a, lt_min hc1 hc2, ha, ?_⟩
  intro S hSh hRM21 hnn hM hR e m' hme heM he hm hRe ΩD hD hWD RW hRW cw hcw
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_max_right _ _) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCg := (SFBounds.consts_nonneg S hδ0 hCs hCN ha).2.1
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  have hb : 0 ≤ gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S) := by
    unfold gwAConst; positivity
  refine gwA_family hme heM hD G hG κ he hmm hnn RW hRW (c := min c1 c2) hcw hb
    (mul_pos (by norm_num) (dsf0_pos S)) ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans (min_le_right _ _)) hs
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hRM21 hnn hM hR hme heM he hm1' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans (min_le_left _ _)) hs
    rw [Cg_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl] at h
    exact h

end WalkFamilies
end CoreLean

end
