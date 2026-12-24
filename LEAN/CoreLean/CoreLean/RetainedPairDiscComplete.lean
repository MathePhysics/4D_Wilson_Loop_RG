module

public import CoreLean.RetainedPairDiscGreenWeight
public import CoreLean.RetainedPairDiscLandau
public import CoreLean.RetainedAverageWeightedLie
public import CoreLean.RetainedLandauDivergenceSetup

@[expose] public section

/-! The pair-disc applications at a wide regular background. -/
namespace CoreLean.WalkLocal

open Lattices LatticeKappa SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  SequenceIndex MultiscaleAverages WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun v : Matˣ => LogM (v : Mat)
local notation "RM[" S "]" => ((SeqDom.R S * SeqDom.L S ^ SeqDom.mM S : ℕ) : ℝ)

set_option maxHeartbeats 5100000 in
set_option maxRecDepth 4096 in
/-- The three pair-disc clauses and their physical applications, with
uniform constants and the exact disc radius. The analytic applications
use the wide regular hypotheses of their respective earlier results. -/
theorem retained_pair_disc_all_exponents_at_global_separation
    (T : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, 2 ≤ mW ∧ ∃ abar r B₀ : ℝ, 0 < abar ∧ abar ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧
      0 ≤ B₀ ∧ B_base ≤ B₀ ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
    ∀ S : SeqDom, S.L = T.L → mW ≤ S.mM → 21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM[S] → 32 * Real.log S.L / r ≤ RM[S] →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      (S.L : ℝ)^S.mM * α₀ ≤ abar / 2 →
    ∀ (X : Form1 N (SequenceAverages.N0 S)), (∀ μ x, X μ x ∈ G.lieC) →
      (∀ μ x, x ∉ nearD S (S.ef ⁻¹' ΩD) → X μ x = 0) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S Set.univ U (aC S • X) α₁ →
    ∀ εp c4 : ℝ, 0 ≤ εp → Real.sqrt N * εp ≤ 1 / 512 → (S.L : ℝ)^2 * εp ≤ c4 →
      (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
    ∀ C_Q : ℝ, 2 ≤ C_Q → ∀ z : ℂ, ‖z‖ * α₁ ≤ retainedPairDiscRadius S.L abar c4 →
      RetainedPairDiscApplicationsAt hG ΩD U X z α₀ α₁ εp abar c4 r β ε B₀ Bβ B'₀ B'β C_Q ∧
      RetainedAverageWeightedOnLie S hG (retainedPairDiscField S U X z) r C_Q := by
  obtain ⟨mP, aP, r, B₀, haP, haPsf, hr, hrδ, hB₀, hBbase, hProp⟩ :=
    retained_propagators_of_wide_regular T G hGc hG hconn (B_base := B_base) hCn ha_sf hδ_base
  obtain ⟨mA, aA, haA, _, hAnalytic⟩ := retained_background_disc_analytic_and_rows G hGc hG hconn T.L T.three_le_L ha_sf
  obtain ⟨aS, haS, hSetup⟩ := retained_landau_divergence_setup_of_wide_regular G hG hGc hconn T.three_le_L
  let h := hS T
  have hh : 1 ≤ h := by
    have H := T.three_le_L
    dsimp [h, hS]
    omega
  obtain ⟨e₀, he₀, hLocal⟩ := retainedAverage_local_of_level_data (N := N) h hh
  obtain ⟨aQ, haQ, hLevels⟩ := layerAverageLevelData_of_wide_regular G hGc hconn T.L T.three_le_L he₀
  let mW := max 2 (max mP mA)
  let abar := min (min aP (aA / 2)) (min aS aQ)
  have habar : 0 < abar := lt_min (lt_min haP (by positivity)) (lt_min haS haQ)
  have hbarP : abar ≤ aP := (min_le_left _ _).trans (min_le_left _ _)
  have hbarA : abar ≤ aA / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hbarS : abar ≤ aS := (min_le_right _ _).trans (min_le_left _ _)
  have hbarQ : abar ≤ aQ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨mW, le_max_left _ _, abar, r, B₀, habar, hbarP.trans haPsf, hr, hrδ, hB₀, hBbase, ?_⟩
  intro β hβ hβ₁
  obtain ⟨Bβ, hBβ, hProp⟩ := hProp β hβ.le hβ₁
  refine ⟨Bβ, hBβ, ?_⟩
  intro ε hε hε₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, hProp⟩ := hProp ε hε hε₁
  refine ⟨B'₀, B'β, hB'₀, hB'β, ?_⟩
  intro S hSL hmW hR hTor hSum hLog ΩD hGrid hWide U α₀ hα₀ hU hRegU hα₀size
    X hXc hXoff α₁ hα₁ hReg εp c4 hεp hεsmall hεlayer hP C_Q hCQ z hz
  let D := S.ef ⁻¹' ΩD
  let Y := retainedPairDiscRelative S X z
  let V := retainedPairDiscField S U X z
  let cz := retainedPairDiscRadius S.L abar c4
  let W : Form1 N (SequenceAverages.N0 S) := aC S • X
  have hm₂ : 2 ≤ S.mM := (le_max_left _ _).trans hmW
  have hn := hn_of_mM S hm₂
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRpos : 0 < S.R := (Nat.mul_pos (by decide : 0 < 21) S.Lpos).trans_le hR
  have hHolderRM : (S.L : ℝ)^2 ≤ RM[S] := by
    exact_mod_cast (Nat.pow_le_pow_right S.Lpos hm₂).trans
      (Nat.le_mul_of_pos_left _ hRpos)
  have hGeom := retained_pair_disc_geometry hG U hU X hXc hα₁ hεp hReg hα₀size hP hεsmall hεlayer hRM z hz
  have hcz : 0 ≤ cz := (mul_nonneg (norm_nonneg _) hα₁).trans hz
  have hTotal : (S.L : ℝ)^S.mM * α₀ + cz ≤ abar := hGeom.total
  have hYL (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S D) : Y i x ∈ G.lieC := hGeom.lie i x
  have hYR : RegCovFieldOn S (nearD S D) U Y cz :=
    ⟨fun j μ x _ => hGeom.regular.value j μ x (Set.mem_univ x),
      fun j μ ν x _ _ => hGeom.regular.difference j μ ν x (Set.mem_univ x) (Set.mem_univ _)⟩
  have hWR : RegCovFieldOn S (nearD S D) U W α₁ :=
    ⟨fun j μ x _ => hReg.value j μ x (Set.mem_univ x),
      fun j μ ν x _ _ => hReg.difference j μ ν x (Set.mem_univ x) (Set.mem_univ _)⟩
  have hWL (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S D) : W i x ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ (hXc i x)
  have hRelative (w : ℂ) : truncD S D (w • W) = retainedPairDiscRelative S X w := by
    have H : w • W = retainedPairDiscRelative S X w := smul_comm _ _ _
    rw [H, retained_pair_disc_relative_truncD_eq D X hXoff w]
  have hY : truncD S D Y = Y := retained_pair_disc_relative_truncD_eq D X hXoff z
  have hMove : AverageHolo.moveC U (truncD S D Y) = V := by
    change AverageHolo.moveC U (truncD S D Y) = AverageHolo.moveC U Y
    rw [hY]
  have hPa := hProp S hSL ((le_max_left _ _).trans ((le_max_right _ _).trans hmW)) hR hTor ΩD hGrid hWide
    U α₀ hα₀ hU hRegU Y hYL cz hcz hYR (hTotal.trans hbarP)
  have hTr : 32 * (S.L : ℝ) * cz ≤ 1 := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hL₂ : (S.L : ℝ) ≤ (S.L : ℝ)^2 := le_self_pow₀ hL (by omega)
    have hMon : cz ≤ 1 / (512 * (S.L : ℝ)^2) := (min_le_right _ _).trans (min_le_right _ _)
    have H := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * (S.L : ℝ)^2)).1 hMon
    have H' := mul_le_mul_of_nonneg_right hL₂ hcz
    nlinarith only [H, H']
  obtain ⟨_, hV, _, hQ⟩ := hSetup S hSL hR hm₂ ΩD hWide U α₀ hα₀ hU hRegU Y hYL cz hcz hTr hYR (hTotal.trans hbarS)
  rw [hMove] at hV hQ
  have hData := hLevels S hSL hR hn hWide U α₀ hα₀ hU hRegU Y hYL cz hcz hYR (hTotal.trans hbarQ)
  rw [hMove] at hData
  have hS' : hS S = h := by simp [h, hS, hSL]
  have hLocal := hLocal S hS' V hn he₀.le le_rfl (fun c => Classical.choice (hData c)) C_Q hCQ
  have hRM' : 4 * (S.L : ℝ) ≤ RM[S] := by exact_mod_cast hRM
  have hWeighted := retained_average_weighted_of_local hG V hr hRM' hLocal
  let radius := ‖z‖ + aA / (2 * (α₁ + 1))
  have hRad : ‖z‖ < radius := lt_add_of_pos_right _ (by positivity)
  have hBall : z ∈ Metric.ball (0 : ℂ) radius := by simpa only [Metric.mem_ball, dist_zero_right] using hRad
  have hMargin : aA / (2 * (α₁ + 1)) * α₁ ≤ aA / 2 := by
    have hDiv : α₁ / (α₁ + 1) ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < α₁ + 1)).2 (by linarith)
    calc
      _ = (aA / 2) * (α₁ / (α₁ + 1)) := by field_simp [show α₁ + 1 ≠ 0 by positivity]
      _ ≤ (aA / 2) * 1 := mul_le_mul_of_nonneg_left hDiv (by positivity)
      _ = _ := mul_one _
  have hDiscSize : (S.L : ℝ)^S.mM * α₀ + radius * α₁ ≤ aA := by
    have H := hTotal.trans hbarA
    dsimp only [radius]
    nlinarith only [H, hz, hMargin]
  have hDisc := hAnalytic S hSL ((le_max_right _ _).trans ((le_max_right _ _).trans hmW)) hR hTor hn ΩD hGrid hWide
    U α₀ hα₀ hU hRegU W hWL α₁ hα₁ hWR radius hDiscSize z hBall
  have hQA (f : Form1 N (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (retainedPairDiscField S U X w) f) z := by
    have H := hDisc.1 f
    change AnalyticAt ℂ (fun w => Qseq S (fun _ => True) logM (AverageHolo.moveC U (truncD S D (w • W))) f) z at H
    simpa only [hRelative, retainedPairDiscField] using H
  have hGA (f : Form1 N (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun w => GsD S hG (fun _ => True) logM (retainedPairDiscField S U X w) 1 D (aC_ne S) f) z := by
    have H := hDisc.2.1 f
    change AnalyticAt ℂ (fun w => GsD S hG (fun _ => True) logM
      (AverageHolo.moveC U (truncD S D (w • W))) 1 D (aC_ne S) f) z at H
    simpa only [hRelative, retainedPairDiscField] using H
  exact ⟨retained_pair_disc_applications_of_certificates hG ΩD U hU X z hGeom hXoff hWide hRM hHolderRM
    hLog hSum hr hβ hβ₁ hε hε₁ hB₀ hBβ hB'₀ hPa hQA hGA hQ hV hWeighted,
    retained_average_weighted_on_lie_of_local hG V hr hRM' hLocal⟩

set_option maxHeartbeats 1200000 in
/-- The pair-disc applications at the separation used for the operators at a pair. -/
theorem retained_pair_disc_all_exponents (T : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, 2 ≤ mW ∧ ∃ abar r B₀ : ℝ, 0 < abar ∧ abar ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧
      0 ≤ B₀ ∧ B_base ≤ B₀ ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
    ∀ S : SeqDom, S.L = T.L → mW ≤ S.mM → 21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ θ : ℝ, 0 < θ → θ ≤ r / 16 → S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM[S] →
      12 * θ⁻¹ * Real.log S.L ≤ RM[S] →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      (S.L : ℝ)^S.mM * α₀ ≤ abar / 2 →
    ∀ (X : Form1 N (SequenceAverages.N0 S)), (∀ μ x, X μ x ∈ G.lieC) →
      (∀ μ x, x ∉ nearD S (S.ef ⁻¹' ΩD) → X μ x = 0) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S Set.univ U (aC S • X) α₁ →
    ∀ εp c4 : ℝ, 0 ≤ εp → Real.sqrt N * εp ≤ 1 / 512 → (S.L : ℝ)^2 * εp ≤ c4 →
      (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
    ∀ C_Q : ℝ, 2 ≤ C_Q → ∀ z : ℂ, ‖z‖ * α₁ ≤ retainedPairDiscRadius S.L abar c4 →
      RetainedPairDiscApplicationsAt hG ΩD U X z α₀ α₁ εp abar c4 r β ε B₀ Bβ B'₀ B'β C_Q := by
  obtain ⟨mW, hmW, abar, r, B₀, habar, ha, hr, hδ, hB₀, hBbase, h⟩ :=
    retained_pair_disc_all_exponents_at_global_separation T G hG hGc hconn hCn ha_sf hδ_base
  refine ⟨mW, hmW, abar, r, B₀, habar, ha, hr, hδ, hB₀, hBbase, ?_⟩
  intro β hβ hβ₁
  obtain ⟨Bβ, hBβ, h⟩ := h β hβ hβ₁
  refine ⟨Bβ, hBβ, ?_⟩
  intro ε hε hε₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, h⟩ := h ε hε hε₁
  refine ⟨B'₀, B'β, hB'₀, hB'β, ?_⟩
  intro S hSL hmW hR hTor θ hθ hθr hSep hLog ΩD hGrid hWide U α₀ hα₀ hU hRegU hα₀size
    X hXc hXoff α₁ hα₁ hReg εp c4 hεp hεsmall hεlayer hP C_Q hCQ z hz
  exact (h S hSL hmW hR hTor (retained_pair_disc_global_separation hθ hθr hSep)
    (retained_pair_disc_log_separation hθ hθr hLog) ΩD hGrid hWide U α₀ hα₀ hU hRegU hα₀size
    X hXc hXoff α₁ hα₁ hReg εp c4 hεp hεsmall hεlayer hP C_Q hCQ z hz).1

set_option maxHeartbeats 1200000 in
/-- The common exponents used by the Landau divergence application. -/
theorem retained_pair_disc (T : SeqDom) (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, 2 ≤ mW ∧ ∃ abar r B₀ : ℝ, 0 < abar ∧ abar ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧
      0 ≤ B₀ ∧ B_base ≤ B₀ ∧
    ∀ β : ℝ, 0 < β → β < 1 → ∃ Bβ B'₀ B'β : ℝ, 0 ≤ Bβ ∧ 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
    ∀ S : SeqDom, S.L = T.L → mW ≤ S.mM → 21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ θ : ℝ, 0 < θ → θ ≤ r / 16 → S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM[S] →
      12 * θ⁻¹ * Real.log S.L ≤ RM[S] →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)),
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
      WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → IsGField G U →
      S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      (S.L : ℝ)^S.mM * α₀ ≤ abar / 2 →
    ∀ (X : Form1 N (SequenceAverages.N0 S)), (∀ μ x, X μ x ∈ G.lieC) →
      (∀ μ x, x ∉ nearD S (S.ef ⁻¹' ΩD) → X μ x = 0) →
    ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S Set.univ U (aC S • X) α₁ →
    ∀ εp c4 : ℝ, 0 ≤ εp → Real.sqrt N * εp ≤ 1 / 512 → (S.L : ℝ)^2 * εp ≤ c4 →
      (∀ j ≤ S.k, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j) (εp * (a0 S / sp S.L S.k j)^2)) →
    ∀ C_Q : ℝ, 2 ≤ C_Q → ∀ z : ℂ, ‖z‖ * α₁ ≤ retainedPairDiscRadius S.L abar c4 →
      RetainedPairDiscApplications hG ΩD U X z α₀ α₁ εp abar c4 r β B₀ Bβ B'₀ B'β C_Q := by
  obtain ⟨mW, hmW, abar, r, B₀, habar, ha, hr, hδ, hB₀, hBbase, h⟩ :=
    retained_pair_disc_all_exponents T G hG hGc hconn hCn ha_sf hδ_base
  refine ⟨mW, hmW, abar, r, B₀, habar, ha, hr, hδ, hB₀, hBbase, ?_⟩
  intro β hβ hβ₁
  obtain ⟨Bβ, hBβ, h⟩ := h β hβ hβ₁
  obtain ⟨B'₀, B'β, hB'₀, hB'β, h⟩ := h β hβ hβ₁.le
  exact ⟨Bβ, B'₀, B'β, hBβ, hB'₀, hB'β, h⟩

end

end CoreLean.WalkLocal
