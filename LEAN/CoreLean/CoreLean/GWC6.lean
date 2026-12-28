module

public import CoreLean.GWC5

@[expose] public section

/-! # `lem:g-walks`: the family of `P_{□,1}(h_□)G_□h_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms `P_{□,1}(h_□)G_□h_□` form a family of
walk terms with the walks `((□, 2))` on `𝔔_w`, sources (`1`-forms) to sources with the exponent `0`: locality on `□̃⁵`
(`gwC_loc5`), holomorphy (`gwC_analyticAt`), covariance (`gwC_gauge`), and the block bound in `□̃⁶` (`gwC_HB_adm`). The
radius `2` is admissible since `RW ≥ 2`. The numbers do not depend on the cube (`gwCbL_cubeT`, `gwCb_cubeT`).
* `gwCbL_cubeT`, `gwCb_cubeT`, `gwC_family`, `gwC_family_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
lemma gwCbL_cubeT (c A K : ℝ) : gwCbL (cubeT hM hR hq hme heM) N c A K = gwCbL S N c A K := by
  unfold gwCbL
  rfl

include hq in
lemma gwCb_cubeT (Bv C1 A : ℝ) : gwCb S (cubeT hM hR hq hme heM) N Bv C1 A = gwCb S S N Bv C1 A := by
  unfold gwCb
  rw [gwCbL_cubeT hq hme heM]

end Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

open Classical in
/-- **The family of `P_{□,1}(h_□)G_□h_□`** with the radius `2`, sources (`1`-forms) to sources, exponent `0`. -/
theorem gwC_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (RW : ℕ) (hRW : 2 ≤ RW) {cw c b θ : ℝ} (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → GwIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind1 U (gwC hG hM hR hme heM hD U q) (enl q 6) b 0 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw) b 0 θ ω
        (fun _ => b) (fun q => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q Φ) := by
  have hn1 : ∀ U (f : Form1 N (SequenceAverages.N0 S)) y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family_gen G 2 hRW sourceKind1 sourceKind1 cw b 0 θ hb hθ hn1
    (hb_zero _ _ source1_zero hn1 hb 0 θ) (fun u => funext fun μ => funext fun x => by simp [sourceKind1, Ad]) _
    ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwC_loc5 hme heM hD hG hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact gwC_analyticAt hme heM hD hG hq he hm2 U v (hIn q hq _ α α₁ hα hα₁ hc hs) f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwC_gauge hme heM hD hG hq he hML hRM hmM Φ.U u hu (hIn q hq _ α α₁ hα hα₁ hc hs).1
      (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

open Classical in
/-- **The family of `P_{□,1}(h_□)G_□h_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, with the number `gwCb` and the rate
`ρ₀/16`; the numbers depend on `G`, `N`, and `h₀ = (L − 1)/2` only. -/
theorem gwC_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c cb : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ C1 : ℝ, 0 ≤ C1 ∧
      ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 3 ≤ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (gwCrate S N / 64) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ), 2 ≤ RW → ∀ {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (gwCb S S N (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb)) C1 (18 * (S.L : ℝ) ^ 2 * cb)) 0
          (gwCrate S N / 4 / 4) ω
          (fun _ => gwCb S S N (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb)) C1 (18 * (S.L : ℝ) ^ 2 * cb))
          (fun q => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q Φ) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m1, hm1, c1, hc1, KoW, CW', Koₜ, Cₜ, C1, hC10, hHBu⟩ := gwC_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m3, hm3, a3, ha3, hUG⟩ := clipped_cube_unitG G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min c1 (min c2 (min (1 / 32) (a3 / (18 * Lr ^ 2)))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcd]; exact lt_min hc1 (lt_min hc2 (lt_min (by norm_num) (by positivity)))
  refine ⟨max m1 (max m2 m3), le_trans hm1 (le_max_left _ _), c, c1, hcpos, KoW, CW', Koₜ, Cₜ, C1, hC10, ?_⟩
  intro S hSh hRM21 hnn hML hM3 hM hR e m' hme heM he hm hRe hr1 ΩD hD hWD RW hRW cw hcw
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hm1' : m1 ≤ m' := le_trans (le_max_left _ _) hm
  have hm2' : m2 ≤ m' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm3' : m3 ≤ m' := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hmm : 2 ≤ m' := hm1.trans hm1'
  have hc1' : c ≤ c1 := hcd ▸ min_le_left _ _
  have hc2' : c ≤ c2 := hcd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h32 : c ≤ 1 / 32 := hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hca : 18 * (S.L : ℝ) ^ 2 * c ≤ a3 := by
    have h1 : c ≤ a3 / (18 * Lr ^ 2) :=
      hcd ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith only [hRM21, hpow, hL0]
  have hmM : 2 ≤ S.mM := by omega
  have hθ : 0 < gwCrate S N / 4 / 4 := by have := gwCrate_pos S N; positivity
  have hb : 0 ≤ gwCb S S N (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1)) C1 (18 * (S.L : ℝ) ^ 2 * c1) := by
    have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
    have hρ := gwCrate_pos S N
    have hK0 := KcC_nonneg S N
    have hcc : 0 ≤ (S.toContSeq).c1 1 (gwCrate S N / 64) := by unfold Summation.ContSeq.c1; positivity
    unfold gwCb gwCbL projectionMixedCoefficient gwKv
    positivity
  refine gwC_family hme heM hD G hG he hmm hML hRM hmM RW hRW (c := c) hcw hb hθ ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    obtain ⟨hCone, hKF, hKM, -⟩ := hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
    have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ :=
      (smallOn_of_smallCfg hs).mono (tcube_mono S q.1 _ (by norm_num))
    have hKG := hUG S hSL hM hR hme heM he hm3' hRe' hD Fact.out U α α₁ hα hα₁ (hac.trans h32)
      ((mul_le_mul_of_nonneg_left hac (by positivity)).trans hca) q hq hSmall5
    exact ⟨hCone, hKF, hKM, hKG⟩
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hRM21 hnn hM3 hM hR hme heM he hm1' hRe hr1 hD hq U hα hα₁ (hac.trans hc1') hs
    rw [gwCb_cubeT (inD_of_inDdir S hM hR hD hq) hme heM, gwKv_cubeT (inD_of_inDdir S hM hR hD hq) hme heM] at h
    exact h

end WalkFamilies
end CoreLean

end
