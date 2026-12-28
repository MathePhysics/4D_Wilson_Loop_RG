module

public import CoreLean.GWK7
public import CoreLean.GWB3c
public import CoreLean.WalkTA5

@[expose] public section

/-! # `lem:g-walks`: the family of `K(h_□)G_□h_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms `K(h_□)G_□h_□` form a family of walk
terms with the walks `((□, 0))` on `𝔔_w`, sources (`1`-forms) to sources with the exponent `0`. Locality on `□̃⁵` is
`gwK_loc5`; holomorphy (`gwK_analyticAt`) needs the analyticity of `G_□` along the moves (from the cone conditions and the
three units, `vectorCubeGreen_analyticAt_move`) and of `Q` at the layer bonds near `□` (`Qcomp_analyticAt_active` under the
cone conditions of `layer_cone`); covariance (`gwK_gauge`) needs the covariance of `G_□` and of `A_s` (`cube_cov_inputs`);
the block bound in `□̃⁴` is `gwK_HB_adm`, whose numbers do not depend on the cube (`gwKbS_cubeT`).
* `vectorCubeGreen_analyticAt_move`, `source1_zero`, `gwKv_cubeT`, `gwKg_cubeT`, `gwKbS_cubeT`, `gwK_family`,
  `gwK_family_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The block norm of sources (`1`-forms) vanishes at `0`. -/
lemma source1_zero {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (y : Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U 0 y = 0 :=
  le_antisymm (supSet_zero (ι := Fin 4) _) ((sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U 0 y)

section Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

omit [NeZero N] in
include hq in
lemma gwKv_cubeT (KoW CW' Koₜ Cₜ α : ℝ) :
    gwKv (cubeT hM hR hq hme heM) N KoW CW' Koₜ Cₜ α = gwKv S N KoW CW' Koₜ Cₜ α := by
  unfold gwKv
  rw [dsf1_congr (S' := S) rfl N, Cv_cubeT]
  rfl

omit [NeZero N] in
include hq in
lemma gwKg_cubeT (KoW CW' Koₜ Cₜ α : ℝ) :
    gwKg (cubeT hM hR hq hme heM) N KoW CW' Koₜ Cₜ α = gwKg S N KoW CW' Koₜ Cₜ α := by
  unfold gwKg
  rw [dsf1_congr (S' := S) rfl N, Cg_congr (S' := S) rfl]
  rfl

omit [NeZero N] in
include hq in
lemma gwKbS_cubeT (KoW CW' Koₜ Cₜ C1 C2 A : ℝ) :
    gwKbS S (cubeT hM hR hq hme heM) N KoW CW' Koₜ Cₜ C1 C2 A = gwKbS S S N KoW CW' Koₜ Cₜ C1 C2 A := by
  unfold gwKbS
  rw [gwKv_cubeT hq hme heM, gwKg_cubeT hq hme heM, dsf1_congr (S := cubeT hM hR hq hme heM) (S' := S) rfl N]

end Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **`G_□` is analytic along the moves** at a moved configuration with the cone conditions and the three units. -/
theorem vectorCubeGreen_analyticAt_move {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hm' : 2 ≤ m')
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hIn : GwIn hme heM hD hG hq (Quad.move U v).U) (A : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => vectorCubeGreen hM hR hme heM hD hG (Quad.move U v').U q A) v := by
  obtain ⟨hQG, hKF, hKM, hKG⟩ := hIn
  have hT2 : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM := hm'
  have hn := hn_of_mM _ hT2
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  have hLB := cubeT_cone hme heM hD hq he _ hQG
  obtain ⟨hGs, -⟩ := propagators_analyticAt_cone hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
    (scalarCubeDir (S := S) hM hR hme heM hD q) hn (fun v' => (Quad.move U v').U)
    (move_val_analyticAt U v) hPts hLB hKF hKM hKG
  have eG : ∀ W : Config N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG W q =
      GsD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) W 1
        (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)).ne') :=
    fun W => vectorCubeGreen_cubeT hme heM hD hG W hq
  simp only [eG]
  exact hGs A

open Classical in
/-- **The family of `1_{Ω_D}K(h_□)G_□h_□`** with the radius `0`, sources (`1`-forms) to sources, exponent `0`. -/
theorem gwK_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (RW : ℕ) {cw c b θ : ℝ} (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → GwIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind1 U (gwKc hme heM hD hG U q) (enl q 4) b 0 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw) b 0 θ ω
        (fun _ => b) (fun q => oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q Φ) := by
  have hn1 : ∀ U (f : Form1 N (SequenceAverages.N0 S)) y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family_gen G 0 (Nat.zero_le _) sourceKind1 sourceKind1 cw b 0 θ hb hθ hn1
    (hb_zero _ _ source1_zero hn1 hb 0 θ) (fun u => funext fun μ => funext fun x => by simp [sourceKind1, Ad]) _
    ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact congrArg (fun T => HL (indD S ΩD) * T) (gwK_loc5 hme heM hD hG hq he hML hRM hmM
      (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU)
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    have hI := hIn q hq _ α α₁ hα hα₁ hc hs
    have hCone := hI.1
    refine ((LinearMap.toContinuousLinearMap (HL (N := N) (indD S ΩD))).analyticAt _).comp
      (gwK_analyticAt hme heM hD hG hq hML hRM hmM U v
      (vectorCubeGreen_analyticAt_move hme heM hD hG hq he hm2 U v hI) (fun c hc B => ?_) f)
    simp only [SequenceAverages.Qseq_apply]
    exact SFAnalytic.Qcomp_analyticAt_active (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
      (fun l _ => hnn l) B c.1.1 c.property.1 c.1.2.2 _ (layer_cone hD hq hRM hmM _ hCone c hc)
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    have hcov := cube_cov_inputs hme heM hD hG hq (le_refl m') he hML hRM hmM Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1
    exact (congrArg (HL (indD S ΩD)) (gwK_gauge hme heM hD hG hq hML hRM hmM Φ.U u hcov.1 hcov.2.1 f)).trans
      (HL_AdF1 _ u _)
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

open Classical in
/-- **The family of `1_{Ω_D}K(h_□)G_□h_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, with the number `gwKbS` and the rate `7δ_sf/8`;
the numbers depend on `G`, `N`, and `h₀ = (L − 1)/2` only. -/
theorem gwK_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c cb : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ C1 C2 : ℝ, 0 ≤ C2 ∧
      ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 3 ≤ S.mM →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (gwKbS S S N KoW CW' Koₜ Cₜ C1 C2 (18 * (S.L : ℝ) ^ 2 * cb)) 0 (7 / 8 * dsf1 S N) ω
          (fun _ => gwKbS S S N KoW CW' Koₜ Cₜ C1 C2 (18 * (S.L : ℝ) ^ 2 * cb))
          (fun q => oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q Φ) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m1, hm1, c1, hc1, KoW, CW', Koₜ, Cₜ, C1, C2, hC20, hHBu⟩ := gwK_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m3, hm3, a3, ha3, hUG⟩ := clipped_cube_unitG G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min c1 (min c2 (min (1 / 32) (a3 / (18 * Lr ^ 2)))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcd]; exact lt_min hc1 (lt_min hc2 (lt_min (by norm_num) (by positivity)))
  refine ⟨max m1 (max m2 m3), le_trans hm1 (le_max_left _ _), c, c1, hcpos, KoW, CW', Koₜ, Cₜ, C1, C2, hC20, ?_⟩
  intro S hSh hRM21 hnn hML hM3 hM hR e m' hme heM he hm hRe ΩD hD hWD RW cw hcw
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
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hmM : 2 ≤ S.mM := by omega
  have hκ : 0 < 7 / 8 * dsf1 S N := mul_pos (by norm_num) (dsf1_pos S N)
  have hb : 0 ≤ gwKbS S S N KoW CW' Koₜ Cₜ C1 C2 (18 * (S.L : ℝ) ^ 2 * c1) := by
    have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
    have hv : 0 ≤ gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
    have hg : 0 ≤ gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
    unfold gwKbS vectorEllipticConstant
    positivity
  refine gwK_family hme heM hD G hG he hmm hML hRM hmM hnn RW (c := c) hcw hb hκ ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    obtain ⟨hCone, hKF, hKM, -⟩ := hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
    have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ :=
      (smallOn_of_smallCfg hs).mono (tcube_mono S q.1 _ (by norm_num))
    have hKG := hUG S hSL hM hR hme heM he hm3' hRe' hD Fact.out U α α₁ hα hα₁ (hac.trans h32)
      ((mul_le_mul_of_nonneg_left hac (by positivity)).trans hca) q hq hSmall5
    exact ⟨hCone, hKF, hKM, hKG⟩
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hRM21 hnn hML hM3 hM hR hme heM he hm1' hRe hD hq U hα hα₁ (hac.trans hc1') hs
    rw [gwKbS_cubeT (inD_of_inDdir S hM hR hD hq) hme heM,
      dsf1_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl N] at h
    exact h

end WalkFamilies
end CoreLean

end
