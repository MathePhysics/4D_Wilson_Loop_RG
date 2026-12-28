module

public import CoreLean.NearRemainderProof
public import CoreLean.StepOldInv

@[expose] public section

/-! # The coefficient of a family with real sums is real

BALABAN_CORE.tex, `thm:small-field-step`(iv), "Reality", the last statement: if `𝗌(B) - 𝗌(0)` is real for the real `B` near `0`,
then `β(𝐄)` is real. This is `lem:minimal-sums`(iv), `minimal_sums_complete`, which is stated for families of regular terms; its
proof uses the holomorphy and the gauge invariance of the terms only, and here it is given for a family with these two
properties (`beta_real`):
* the pairs `𝔭_X(B)` lie in the spaces and every minimal configuration for `e^{iB}` is a gauge transform of the one of the
  chart, which does not concern a family (`minimal_sums_complete` with the family `0`, `zeroTerms`);
* the function `𝗌 = polPhi` is holomorphic near `0`, the terms being holomorphic on the pairs and the pair of the
  chart depending holomorphically on `B` (`polPhi_analyticAt`);
* `minimal_sums_iv`. -/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The family `0` of regular terms. -/
def zeroTerms {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ : ℝ) :
    RegularTerms Q j α₀ α₁ 0 0 where
  E := fun _ _ _ => 0
  holo := fun _ _ _ _ => ⟨univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ _ =>
    ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun _ _ _ _ => rfl⟩⟩
  gauge_inv := fun _ _ _ _ _ _ _ _ => rfl
  bound := fun _ _ _ _ _ _ => by rw [norm_zero, zero_mul]
  sum_covariant := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ _ => rfl⟩
  grid_covariant := fun _ _ _ _ _ _ _ _ _ _ => rfl
  perm_covariant := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
  interior_local := fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- **`𝗌 = polPhi` is holomorphic** where the pairs of the chart lie in the spaces, for terms which are holomorphic there. -/
theorem polPhi_analyticAt {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ} {E : TermFamily (N := N) S}
    (hE : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, HolomorphicOnPairs S G (fun q => E X q z) (pairSpace₂ Q j X α₀ α₁))
    {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG} (hB : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (hp : ∀ X, currentPair S hG X (zoneE (S := S) c (dataL hG _ B)) ∈ pairSpace₂ Q j X α₀ α₁) :
    AnalyticAt ℂ (polPhi S c E) B := by
  rw [polPhi_eq_sum]
  refine Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX => ?_
  obtain ⟨hXl, hyX⟩ := (mem_polDomains S hj _ X).1 hX
  obtain ⟨O, -, hOm, hFO⟩ := hE X hXl (levelPoint S j y) ⟨RetainedGauge.levelPoint_mem_lattice S hj y, hyX⟩
  have hmem : fieldPair hG X (liftForm hG (zoneHK c B)) ∈ pairSpace₂ Q j X α₀ α₁ := by
    have h := hp X
    rw [zoneE_eq c hB] at h
    exact h
  have h1 : AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) (zoneHK c B) :=
    holo_pairs_analyticAt (fun q => E X q (levelPoint S j y)) O hFO (fun A' => fieldPair hG X (liftForm hG A')) _
      (fieldPair_coords_analyticAt hG X _) (Eventually.of_forall fun A' => fieldPair_manifold hG X A')
      (fieldPair_manifold hG X _) (hOm _ hmem)
  have h2 : AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y) ∘ zoneHK c) B := h1.comp (zoneHK_analyticAt c hB)
  refine h2.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB)] with B' hB'
  exact (nearTerm_eq c E X _ (mem_ball_zero_iff.1 hB')).symm

/-- **`thm:small-field-step`(iv), the reality of the coefficient** (see the module documentation): for a family `E` of terms
which are holomorphic on the spaces and gauge invariant and whose sums at the minimal configurations of the torus are real up to
their value at the trivial data (`RealSums`), the numbers `Π(b, b')` of an expansion of the polarisation and the coefficient
`β(𝐄)` are real, if `𝔤` is simple. -/
theorem beta_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hsimple : SimpleLie hG) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ E : TermFamily (N := N) S,
      (∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, HolomorphicOnPairs S G (fun q => E X q z) (pairSpace₂ Q j X α₀ α₁)) →
      (∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
        ∀ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) → E X (gaugePair S w q) z = E X q z) →
      RealSums hG S Q.P.aV0 j hj E →
      ∀ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          polForm S c E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
        (∀ b b', P b b' = P b' b) → (∀ b b', (P b b').im = 0) ∧ (Cover.polBeta S Q hj P).im = 0 := by
  classical
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨a₆, κs, K, κ', ρ', ρr, ha₆, -, -, -, -, -, H⟩ := minimal_sums_complete G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a E hE hinv hR
  obtain ⟨⟨ϱ, hϱe, hϱ, hmem, hmin, -, hF⟩, -⟩ := H S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀a hα₁a
  obtain ⟨-, hU, -⟩ := hF (zeroTerms Q j α₀ α₁).toOldFamily
  have hϱr : ϱ ≤ Q.P.C_d * cubeEps S Q := hϱe.trans_le (min_le_right _ _)
  -- the sums at the minimal configurations are values of `𝗌`
  have hsum : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ϱ →
      ∀ U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)), MinimalField (fullSeq S j hj) hG Q.P.aV0
        (fun c' => expU (Complex.I • dataL hG _ B ((zoneFullBond S Q hj).symm c'))) U →
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z = polPhi S c E B := fun B hBl hB U hUm => by
    obtain ⟨w, hwG, hUw⟩ := (hU B hBl hB U hUm).1
    unfold polPhi
    rw [sum_levelPoint S hj]
    refine finsum_congr fun z => finsum_congr fun hz => ?_
    unfold regularSumAt
    refine finsum_congr fun X => finsum_congr fun hX => ?_
    rw [hUw]
    show E X (currentPair S hG X ((zoneE (S := S) c (dataL hG _ B)).gauge w)) z = _
    rw [← currentPair_gauge S hG X _ w fun x => hComplex (hwG x)]
    exact hinv X hX.1 z ⟨hz, hX.2⟩ _ (hmem B hB X).1 w hwG
  obtain ⟨ε, hε, hR⟩ := hR
  have h0 : ‖(0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)‖ < ϱ := by rw [norm_zero]; exact hϱ
  have h0l : ∀ cb, ((0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) cb : Mat) ∈ G.lie := fun _ => G.zero_mem_lie
  refine (minimal_sums_iv S c E hϱ (lt_min hε hϱ)
    (fun B hB => polPhi_analyticAt c hE (hB.trans_le hϱr) fun X => (hmem B hB X).1) fun B' hB' hB'n => ?_).2 hsimple
  have hm1 := hmin B' hB' (hB'n.trans_le (min_le_right _ _))
  have hm0 := hmin 0 h0l h0
  have e : (fun c' => expU (Complex.I • dataL hG _ (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
      ((zoneFullBond S Q hj).symm c'))) = fun _ => (1 : GLN) := funext fun c' => by
    rw [dataL_apply]
    show expU (Complex.I • (0 : Mat)) = 1
    rw [smul_zero, expU_zero]
  rw [← hsum B' hB' (hB'n.trans_le (min_le_right _ _)) _ hm1, ← hsum 0 h0l h0 _ hm0]
  rw [e] at hm0
  refine hR (fun c' => dataL hG _ B' ((zoneFullBond S Q hj).symm c')) (fun c' => ?_) (fun c' => ?_) _ _ hm1 hm0
  · rw [dataL_apply]; exact hB' _
  · rw [dataL_apply]; exact (norm_le_pi_norm B' _).trans (hB'n.le.trans (min_le_left _ _))

/-- **The reality of the coefficient of a family on a class of pairs** (`thm:collected-step`(iii)): the statement of `beta_real` for a family of old terms, whose
terms are holomorphic along the families of the pairs of its class. -/
theorem beta_real_old (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hsimple : SimpleLie hG) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (F : OldFamily Q j α₀ α₁ E₀ κ), RealSums hG S Q.P.aV0 j hj F.E →
      ∀ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
        (∀ b b', P b b' = P b' b) → (∀ b b', (P b b').im = 0) ∧ (Cover.polBeta S Q hj P).im = 0 := by
  classical
  obtain ⟨a₆, κs, K, κ', ρ', ρr, ha₆, -, -, -, -, -, H⟩ := minimal_sums_complete G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, ha₆, ?_⟩
  intro S Q hSL hSame hϱb hM hβd j hj1 hj c α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ F hR
  obtain ⟨⟨ϱ, -, hϱ, -, hmin, -, hF⟩, -⟩ := H S Q hSL hSame hϱb hM hβd hj1 hj c hα₀ hα₁ hα₀a hα₁a
  obtain ⟨-, hU, -, hF⟩ := hF F
  obtain ⟨ε, hε, hR⟩ := hR
  have h0 : ‖(0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)‖ < ϱ := by rw [norm_zero]; exact hϱ
  have h0l : ∀ cb, ((0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) cb : Mat) ∈ G.lie := fun _ => G.zero_mem_lie
  refine (hF (lt_min hε hϱ) fun B' hB' hB'n => ?_).2 hsimple
  have hm1 := hmin B' hB' (hB'n.trans_le (min_le_right _ _))
  have hm0 := hmin 0 h0l h0
  have e : (fun c' => expU (Complex.I • dataL hG _ (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
      ((zoneFullBond S Q hj).symm c'))) = fun _ => (1 : GLN) := funext fun c' => by
    rw [dataL_apply]
    show expU (Complex.I • (0 : Mat)) = 1
    rw [smul_zero, expU_zero]
  rw [← (hU B' hB' (hB'n.trans_le (min_le_right _ _)) _ hm1).2, ← (hU 0 h0l h0 _ hm0).2]
  rw [e] at hm0
  refine hR (fun c' => dataL hG _ B' ((zoneFullBond S Q hj).symm c')) (fun c' => ?_) (fun c' => ?_) _ _ hm1 hm0
  · rw [dataL_apply]; exact hB' _
  · rw [dataL_apply]; exact (norm_le_pi_norm B' _).trans (hB'n.le.trans (min_le_left _ _))

end RetainedSmallField
end CoreLean

end

end
