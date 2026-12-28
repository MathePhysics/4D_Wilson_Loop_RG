module

public import CoreLean.FF7
public import CoreLean.GWK8
public import CoreLean.SBW40

@[expose] public section

/-! # `lem:g-walks`: the family of `𝓕_□ = h_□G_□h_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968, 9984): the terms `𝓕_□` form a family of walk
terms with the walks `((□, 0))` on `𝔔_w`, from sources (`1`-forms) to fields (`1`-forms with the norm `N_y`) with the
exponent `1`. `𝓕_□` reads the configuration on `□̃⁵` (`vectorCubeGreen_locT`); it is holomorphic along the moves since
`G_□` is (`vectorCubeGreen_analyticAt_move`) and `h_□` is fixed; it is covariant since `G_□` is (`cube_cov_inputs`) and
`h_□` is a real scalar; its block bound in `□̃⁴` is `gwF_HB_adm`, whose numbers do not depend on the cube
(`ffK_cubeT`, `gwFh_cubeT`).
* `field1_zero`, `HL_act`, `gwF_loc5`, `gwF_analyticAt`, `gwF_gauge`, `gwF_family`, `ffK_cubeT`, `gwFh_cubeT`,
  `gwF_family_U`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse Transports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma field1_zero {S : SeqDom} (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (y : Bp S) :
    (fieldKind1 (N := N) (S := S) β).blk U 0 y = 0 :=
  le_antisymm (fieldNorm4_of_vanish β y 0 fun _ _ _ => rfl) ((fieldKind1_isBlockNorm β).nonneg U 0 y)

omit [NeZero N] in
/-- `h_□` commutes with the action of gauge transformations. -/
lemma HL_act {n : ℕ} (h : Site n → ℝ) (u : Site n → GLN) (J : Fin 4 → Site n → Mat) :
    HL h (fun μ x => Ad (u x) (J μ x)) = fun μ x => Ad (u x) (HL h J μ x) := by
  funext μ x
  rw [HL_at, HL_at, Ad_smul]

section Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

omit [NeZero N] in
include hq in
lemma ffK_cubeT (Bv Bg Bh C1 C2 : ℝ) :
    ffK S (cubeT hM hR hq hme heM) N Bv Bg Bh C1 C2 = ffK S S N Bv Bg Bh C1 C2 := by
  unfold ffK ffh ffg ffv
  rw [dsf1_congr (S := cubeT hM hR hq hme heM) (S' := S) rfl N]

omit [NeZero N] in
include hq in
lemma gwFh_cubeT (KoW CW' Koₜ Cₜ α β : ℝ) :
    gwFh (cubeT hM hR hq hme heM) N KoW CW' Koₜ Cₜ α β = gwFh S N KoW CW' Koₜ Cₜ α β := by
  unfold gwFh
  rw [dsf1_congr (S := cubeT hM hR hq hme heM) (S' := S) rfl N]
  rfl

end Constants

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

lemma gwF_loc5 {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (hm2 : 2 ≤ m') (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwF hM hR hme heM hD hG U q = gwF hM hR hme heM hD hG U' q := by
  unfold gwF
  rw [vectorCubeGreen_locT hme heM hD hG hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU]

lemma gwF_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e) (hm2 : 2 ≤ m') (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hIn : GwIn hme heM hD hG hq (Quad.move U v).U) (f : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => gwF hM hR hme heM hD hG (Quad.move U v').U q f) v := by
  have hA := vectorCubeGreen_analyticAt_move hme heM hD hG hq he hm2 U v hIn (HL (hWDir S hM hR hD q) f)
  exact ((LinearMap.toContinuousLinearMap (HL (N := N) (hWDir S hM hR hD q))).analyticAt _).comp hA

lemma gwF_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN)
    (hcov : ∀ A : Form1 N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A)) (f : Form1 N (SequenceAverages.N0 S)) :
    gwF hM hR hme heM hD hG (U.gauge u) q (fun μ x => Ad (u x) (f μ x)) =
      fun μ x => Ad (u x) (gwF hM hR hme heM hD hG U q f μ x) := by
  show HL (hWDir S hM hR hD q) (vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q
      (HL (hWDir S hM hR hD q) (fun μ x => Ad (u x) (f μ x)))) = _
  rw [HL_act]
  have h1 := hcov (HL (hWDir S hM hR hD q) f)
  have e1 : AdF1 u (HL (hWDir S hM hR hD q) f) = fun μ x => Ad (u x) (HL (hWDir S hM hR hD q) f μ x) := rfl
  rw [e1] at h1
  rw [h1]
  exact HL_act _ u _

open Classical in
/-- **The family of `𝓕_□`** on `𝔔_w(c_w)`, given the inputs of the holomorphy and the block bound at the configurations
small on `□̃⁹`. -/
theorem gwF_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (RW : ℕ) {β cw c b θ : ℝ} (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → GwIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind1 (N := N) (S := S)) (fieldKind1 β) U (gwF hM hR hme heM hD hG U q) (enl q 4) b 1 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw) b 1 θ ω
        (fun _ => b) (fun q => oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q Φ) := by
  have hn1 : ∀ U (f : Form1 N (SequenceAverages.N0 S)) y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family_gen G 0 (Nat.zero_le _) sourceKind1 (fieldKind1 β) cw b 1 θ hb hθ hn1
    (hb_zero _ _ (field1_zero β) hn1 hb 1 θ) (fun u => funext fun μ => funext fun x => by simp [fieldKind1, Ad]) _
    ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwF_loc5 hme heM hD hG hq he hm2 U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact gwF_analyticAt hme heM hD hG hq he hm2 U v (hIn q hq _ α α₁ hα hα₁ hc hs) f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β', β₁, hβ', hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    have hcov := cube_cov_inputs hme heM hD hG hq (le_refl m') he hML hRM hmM Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β' β₁ hβ' hβ₁ hc' hs').1
    exact gwF_gauge hme heM hD hG Φ.U u hcov.1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

open Classical in
/-- **The family of `𝓕_□`** on `𝔔_w(c_w)` for every `c_w ≤ c`, from sources to fields with the exponent `1`, the number
`4a₀^{-2}K` and the rate `7δ_sf/16`; the numbers depend on `G`, `N`, `β` and `h₀ = (L − 1)/2` only. -/
theorem gwF_family_U (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c cb : ℝ, 0 < c ∧ ∃ KoW CW' Koₜ Cₜ KoW₂ CW₂ Koₜ₂ Cₜ₂ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
      ∀ S : SeqDom, hS S = h₀ → 12 * S.L ^ 2 ≤ S.L ^ S.mM → 3 ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) {cw : ℝ}, cw ≤ c →
      ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
        (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (Qw (hM := hM) (hR := hR) (N := N) G cw)
          (4 * ((SequenceAverages.a0 S)⁻¹ * ffK S S N
            (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb)) (gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
            (gwFh S N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb) β) C1 C2) / SequenceAverages.a0 S) 1
          (7 / 8 * dsf1 S N / 2) ω
          (fun _ => 4 * ((SequenceAverages.a0 S)⁻¹ * ffK S S N
            (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb)) (gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * cb))
            (gwFh S N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * cb) β) C1 C2) / SequenceAverages.a0 S)
          (fun q => oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1) ∧
        ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
          IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
            oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1) Φ
            (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
              oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q Φ) := by
  obtain ⟨m1, hm1, c1, hc1, KoW, CW', Koₜ, Cₜ, KoW₂, CW₂, Koₜ₂, Cₜ₂, C1, C2, hC10, hC20, hHBu⟩ :=
    gwF_HB_adm G hGc hG hconn h₀ hh₀ hβ0 hβ1
  obtain ⟨m2, hm2, c2, hc2, hInU⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m3, hm3, a3, ha3, hUG⟩ := clipped_cube_unitG G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = ((2 * h₀ + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min c1 (min c2 (min (1 / 32) (a3 / (18 * Lr ^ 2)))) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hcd]; exact lt_min hc1 (lt_min hc2 (lt_min (by norm_num) (by positivity)))
  refine ⟨max m1 (max m2 m3), le_trans hm1 (le_max_left _ _), c, c1, hcpos, KoW, CW', Koₜ, Cₜ, KoW₂, CW₂, Koₜ₂,
    Cₜ₂, C1, C2, hC10, hC20, ?_⟩
  intro S hSh hML hM3 hTor hRM21 hsum hnn hM hR e m' hme heM he hm hRe ΩD hD hWD RW cw hcw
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
  have hκ : 0 < 7 / 8 * dsf1 S N / 2 := by have := dsf1_pos S N; positivity
  have hb : 0 ≤ 4 * ((SequenceAverages.a0 S)⁻¹ * ffK S S N
      (gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1)) (gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1))
      (gwFh S N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1) β) C1 C2) / SequenceAverages.a0 S := by
    have ha0 := SequenceAverages.a0_pos S
    have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
    have hv : 0 ≤ gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
    have hg : 0 ≤ gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1) := abs_nonneg _
    have hh : 0 ≤ gwFh S N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1) β := abs_nonneg _
    have hdk : 0 ≤ 7 / 8 * dsf1 S N := by have := dsf1_pos S N; positivity
    have hK0 := vghc_nonneg S.L N (C₁ := C1) (C₂ := C2) (ρ := 7 / 8 * dsf1 S N)
      (Bv := gwKv S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1))
      (Bg := gwKg S N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * c1))
      (B := gwFh S N KoW₂ CW₂ Koₜ₂ Cₜ₂ (18 * (S.L : ℝ) ^ 2 * c1) β) (A := 2) (Z₀ := 1)
      (Zβ := 2 ^ 15 * (S.L : ℝ) ^ 2) hC10 hC20 hdk hv hg hh (by norm_num) zero_le_one (by positivity)
    unfold ffK ffh ffg ffv
    positivity
  refine gwF_family hme heM hD G hG he hmm hML hRM hmM RW (c := c) hcw hb hκ ?_ ?_
  · intro q hq U α α₁ hα hα₁ hac hs
    obtain ⟨hCone, hKF, hKM, -⟩ := hInU S hSh hnn hM hR hme heM he hm2' hRe hD hq U hα hα₁ (hac.trans hc2') hs
    have hSmall5 : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁ :=
      (smallOn_of_smallCfg hs).mono (tcube_mono S q.1 _ (by norm_num))
    have hKG := hUG S hSL hM hR hme heM he hm3' hRe' hD Fact.out U α α₁ hα hα₁ (hac.trans h32)
      ((mul_le_mul_of_nonneg_left hac (by positivity)).trans hca) q hq hSmall5
    exact ⟨hCone, hKF, hKM, hKG⟩
  · intro q hq U α α₁ hα hα₁ hac hs
    have h := hHBu S hSh hML hM3 hTor hRM21 hsum hM hR hme heM he hm1' hRe hD hq U hα hα₁ (hac.trans hc1') hs
    rw [ffK_cubeT (inD_of_inDdir S hM hR hD hq) hme heM, gwKv_cubeT (inD_of_inDdir S hM hR hD hq) hme heM,
      gwKg_cubeT (inD_of_inDdir S hM hR hD hq) hme heM, gwFh_cubeT (inD_of_inDdir S hM hR hD hq) hme heM,
      dsf1_congr (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (S' := S) rfl N] at h
    exact h

end WalkFamilies
end CoreLean

end
