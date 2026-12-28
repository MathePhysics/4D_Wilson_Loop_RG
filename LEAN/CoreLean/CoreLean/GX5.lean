module

public import CoreLean.GX4

@[expose] public section

/-! # `lem:g-walks`: the family of `ℬ_{□,κ}` with uniform constants

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): at the configurations small on `□̃⁹` with
`α + α₁ ≤ c` the inputs of `gwB_family` hold (`cube_inputs_adm`, `gwB_HB_adm`); the summation at the rate `θ_C/4` and
the smallness `4 log L/(RL^M) ≤ θ_C/4` are hypotheses, discharged with the choice of `m_w`.
* `gwB_family_U`. -/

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
/-- **The family of `ℬ_{□,κ}`** on `𝔔_w(c_w)` for every `c_w ≤ c`, sources → sources, with the constants
`(gwBConst(c, gwAConst(√N C_g(a)), K_C), −3, θ_C/2)`. -/
theorem gwB_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (κ : Fin 4) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c₀ a : ℝ, 0 < c₀ ∧ 0 ≤ a ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {c : ℝ}, (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * thetaC S N / 2 * dB S y z)) ≤ c) →
      4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * thetaC S N / 2 →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c₀ →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G sourceKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (gwBConst (N := N) S c (gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N)
            (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S)) (KcC S N)) (-3) (thetaC S N / 2) ω
          (fun _ => gwBConst (N := N) S c (gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N)
            (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S)) (KcC S N))
          (fun q => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q Φ) := by
  obtain ⟨m1, hm1, c1, a, hc1, ha, hHBu⟩ := gwB_HB_adm G hGc hG hconn h₀ hh₀ κ
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  refine ⟨max m1 m2, le_trans hm1 (le_max_left _ _), min c1 c2, a, lt_min hc1 hc2, ha, ?_⟩
  intro S hSh hRM21 hnn c hsum hεp hM hR e m' hme heM he hm hRe ΩD hD hWD RW hRW cw hcw
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_max_right _ _) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hδ0 : 0 ≤ dsf0 S := (dsf0_pos S).le
  have hCs : 0 ≤ Csc S N := by unfold Csc; positivity
  have hCN : (0 : ℝ) ≤ 4 * N * (S.L : ℝ) ^ 4 := by positivity
  have hCg := (SFBounds.consts_nonneg S hδ0 hCs hCN ha).2.1
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := (SequenceAverages.a0_pos S).le
  have hK := KcC_nonneg S N
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hA : 0 ≤ gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S) := by
    unfold gwAConst; positivity
  have hb : 0 ≤ gwBConst (N := N) S c (gwAConst (N := N) S (Real.sqrt N * Cg S (dsf0 S) (Csc S N)
      (4 * N * (S.L : ℝ) ^ 4) a) (dsf0 S)) (KcC S N) := by
    unfold gwBConst; positivity
  refine gwB_family hme heM hD G hG κ he hmm hnn RW hRW (c := min c1 c2) hcw hb
    (by have := thetaC_pos S N; positivity) ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    exact hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans (min_le_right _ _)) hs
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hRM21 hnn hsum hεp hM hR hme heM he hm1' hRe hD hq (cubeT_RM hme heM hD hq he)
      (cubeT_nT hme heM hD hq hmm) U hα hα₁ (hac.trans (min_le_left _ _)) hs
    rw [Cg_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl] at h
    exact h

end WalkFamilies
end CoreLean

end
