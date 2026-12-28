module

public import CoreLean.GX3

@[expose] public section

/-! # `lem:g-walks`: the families of `𝒵^ρ_□` and `𝒵^ρ′_□` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): at the configurations small on `□̃⁹` with
`α + α₁ ≤ c` the inputs of `gwZR_family`, `gwZR2_family` hold (`cube_inputs_adm`, `gwZR_HB_adm`, `gwZR2_HB_adm`); the
condition `r₁(1, θ_C/8) ≤ L^e` on the local sequence is a hypothesis.
* `gwZR_family_U`, `gwZR2_family_U`. -/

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
/-- **The family of `𝒵^ρ_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, data → sources, radius `2`. -/
theorem gwZR_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) (-4) (thetaC S N / 2 / 2) ω (fun _ => zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N))
          (fun q => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q Φ) := by
  obtain ⟨m1, hm1, c1, hc1, hHBu⟩ := gwZR_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S hSh hM3 hRM21 hnn hM hR e m' hme heM he hm hRe hr1 ΩD hD hWD RW hRW cw hcw
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_max_right _ _) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  have hK := KcC_nonneg S N
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCv := (SFBounds.consts_nonneg S hδ0 hCs hCN (le_refl 0)).2.2
  have hc12 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaC S N) := by unfold Summation.ContSeq.c1; positivity
  have hc1d : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by unfold Summation.ContSeq.c1; positivity
  have hb : 0 ≤ zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N) := zConst_nonneg S _ (by positivity) (by positivity) hc12
  refine gwZR_family hme heM hD G hG he hmm hnn RW hRW (c := min c1 c2) hcw hb
    (by have := thetaC_pos S N; positivity) ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans (min_le_right _ _)) hs
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hHBu S hSh hM3 hRM21 hnn hM hR hme heM he hm1' hRe hr1 hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans (min_le_left _ _)) hs

open Classical in
/-- **The family of `𝒵^ρ′_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, data → sources, radius `2`. -/
theorem gwZR2_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) (-2) (thetaC S N / 2 / 2) ω (fun _ => z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N))
          (fun q => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q Φ) := by
  obtain ⟨m1, hm1, c1, hc1, hHBu⟩ := gwZR2_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min c1 c2, lt_min hc1 hc2, ?_⟩
  intro S hSh hM3 hRM21 hnn hM hR e m' hme heM he hm hRe hr1 ΩD hD hWD RW hRW cw hcw
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_max_right _ _) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  have hK := KcC_nonneg S N
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCv := (SFBounds.consts_nonneg S hδ0 hCs hCN (le_refl 0)).2.2
  have hc12 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaC S N) := by unfold Summation.ContSeq.c1; positivity
  have hc1d : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by unfold Summation.ContSeq.c1; positivity
  have hb : 0 ≤ z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N) := z2Const_nonneg S _ (by positivity) (by positivity) hc12 hc1d (mul_nonneg hsN (le_max_left _ _))
  refine gwZR2_family hme heM hD G hG he hmm hnn RW hRW (c := min c1 c2) hcw hb
    (by have := thetaC_pos S N; positivity) ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans (min_le_right _ _)) hs
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hHBu S hSh hM3 hRM21 hnn hM hR hme heM he hm1' hRe hr1 hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans (min_le_left _ _)) hs

end WalkFamilies
end CoreLean

end
