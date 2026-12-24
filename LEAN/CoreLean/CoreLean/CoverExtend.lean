module

public import CoreLean.CoverTerms
public import CoreLean.PolarisationIso

@[expose] public section

/-! # The second derivatives of the small parts

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`: "… for real `B`, and by Lemma `lem:real-points`(i)
for complex `B` near `0`, both sides being holomorphic. We differentiate at `B = sB₁ + tB₂`".

The lift of the data `B ↦ B ∘ p` is a continuous linear map which does not increase the norm (`liftDataL`). The sums
`Φ_s`, `Φ'_s` over the small domains are holomorphic near `0`, finite sums of the terms of `prop:near-derivatives`
(`polarisation_ward_data`); the identity `Φ'_s(B ∘ p) = DΦ_s(B)` of the real data near `0` (`cover_small_terms`) holds
near `0` (`real_points_lieC`), and so do its second derivatives at `0`; the derivative of the composition with the
lift is the derivative at the lifted directions (`iteratedFDeriv_comp_clm`). Hence
`D²Φ'_s(0)[B₁ ∘ p, B₂ ∘ p] = D·D²Φ_s(0)[B₁, B₂]` (`cover_small_D2`).
* `liftDataL`, `norm_liftDataL_le`, `iteratedFDeriv_comp_clm`, `cover_small_D2`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace Cover

open Lattices DomainGrid SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages RetainedVariational
  RetainedSmallField PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The lift `B ↦ B ∘ p` of the data**, a continuous linear map. -/
def liftDataL {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S') {j : ℕ}
    (hj : j ≤ S.k) (hj' : j ≤ S'.k) (hc : IsCover S S' d) :
    (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) →L[ℂ] (LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun c'' =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (zoneT S Q univ j hj) => G.lieCSubmodule hG) (coverBond Q Q' hj hj' hc c'')

lemma liftDataL_apply {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S')
    {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) (hc : IsCover S S' d) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    liftDataL Q Q' hj hj' hc B = liftData Q Q' hj hj' hc B := rfl

lemma norm_liftDataL_le {S S' : SeqDom} {d : ℕ} {hG : G.LieInput} (Q : PairSetting hG S) (Q' : PairSetting hG S')
    {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) (hc : IsCover S S' d) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    ‖liftDataL Q Q' hj hj' hc B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm B _

/-- **The second derivative of a composition with a linear map**, for a function smooth on an open set. -/
lemma iteratedFDeriv_comp_clm {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G'] [NormedSpace ℂ G'] {f : E → F} (g : G' →L[ℂ] E) {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℂ 2 f s) {x : G'} (hx : g x ∈ s) :
    iteratedFDeriv ℂ 2 (f ∘ g) x = (iteratedFDeriv ℂ 2 f (g x)).compContinuousLinearMap fun _ => g := by
  have hs' : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have h := g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hx (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hs' hx, iteratedFDerivWithin_of_isOpen 2 hs hx] at h
  exact h

/-- **`D²Φ'_s(0)[B₁ ∘ p, B₂ ∘ p] = D·D²Φ_s(0)[B₁, B₂]`** (see the module documentation). -/
theorem cover_small_D2 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ (S' : SeqDom) (Q' : PairSetting hG S'), S'.L = R₀.L → Q'.P.SameNumbers P₀ → Q'.P.ϱ ≤ Q'.layer.ϱb →
      2 * (27 + S'.L) * S'.L ^ Q'.mc ≤ S'.L ^ S'.mM → Q'.βd ≤ Q'.P.βb →
    ∀ {d : ℕ} (hc : IsCover S S' d) {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (hj' : j ≤ S'.k)
      (c : ZoneChart S Q univ j hj) (c' : ZoneChart S' Q' univ j hj') {α₀ α₁ E₀ κ E₀' κ' : ℝ},
      0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
      ∀ (F : RegularTerms Q j α₀ α₁ E₀ κ) (F' : RegularTerms Q' j α₀ α₁ E₀' κ'),
      gridSide S (S.L ^ S.mM) j < ellT S.L S.mT / 2 →
      (∀ X' : Set (Tor (ellT S'.L S'.mT)), IsLocDomain S' j X' → SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X' →
        IsLocDomain S j (torCovT (coverMul hc) '' X') ∧
        ∀ z' ∈ S'.TL j ∩ X', ∀ q ∈ pairSpace₂ Q j (torCovT (coverMul hc) '' X') α₀ α₁,
          pullPair hc X' q ∈ pairSpace₂ Q' j X' α₀ α₁ →
          F'.E X' (pullPair hc X' q) z' = F.E (torCovT (coverMul hc) '' X') q (torCovT (coverMul hc) z')) →
    ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      iteratedFDeriv ℂ 2 (polPhiSm S' c' F'.E (ellT S.L S.mT)) 0
          ![liftDataL Q Q' hj hj' hc B₁, liftDataL Q Q' hj hj' hc B₂] =
        ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
          criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) *
          iteratedFDeriv ℂ 2 (polPhiSm S c F.E (ellT S.L S.mT)) 0 ![B₁, B₂] := by
  classical
  obtain ⟨a₆t, ha₆t, hCT⟩ := cover_small_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆w, c₂₀w, ha₆w, hc₂₀w, hWD⟩ := polarisation_ward_data G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min a₆t a₆w, lt_min ha₆t ha₆w, ?_⟩
  intro S Q hSL hSame hϱ hM hβd S' Q' hSL' hSame' hϱ' hM' hβd' d hc j hj1 hj hj' c c' α₀ α₁ E₀ κ E₀' κ' hα₀ hα₁
    hα₀a hα₁a F F' hss hagree B₁ B₂
  set D : ℂ := ((Finset.univ.filter fun y' : Site (nn (hS S') S'.mT S'.k j) =>
    criticalRegularPeriodReduction (coverDvd hc j) y' = 0).card : ℂ) with hDd
  set L := liftDataL Q Q' hj hj' hc with hLd
  obtain ⟨ε, hε, hsum⟩ := hCT S Q hSL hSame hϱ hM S' Q' hSL' hSame' hϱ' hM' hc hj1 hj hj' c c' hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) F F' hss hagree
  obtain ⟨hAn, -⟩ := hWD S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
    (hα₁a.trans (min_le_right _ _)) F
  obtain ⟨hAn', -⟩ := hWD S' Q' hSL' hSame' hϱ' hM' hβd' hj1 hj' c' hα₀ hα₁ (hα₀a.trans (min_le_right _ _))
    (hα₁a.trans (min_le_right _ _)) F'
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min ε (2 * c₂₀w * min α₀ α₁) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hε (by positivity)
  have hρε : ρ ≤ ε := by rw [hρd]; exact min_le_left _ _
  have hρw : ρ ≤ 2 * c₂₀w * min α₀ α₁ := by rw [hρd]; exact min_le_right _ _
  -- the two small sums are holomorphic on the ball
  have han : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ρ →
      AnalyticAt ℂ (polPhiSm S c F.E (ellT S.L S.mT)) B := fun B hB => by
    unfold polPhiSm
    exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX =>
      hAn y X (Finset.mem_filter.1 hX).1 B (hB.trans_le hρw)
  have han' : ∀ B' : LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG, ‖B'‖ < ρ →
      AnalyticAt ℂ (polPhiSm S' c' F'.E (ellT S.L S.mT)) B' := fun B' hB' => by
    unfold polPhiSm
    exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX =>
      hAn' y X (Finset.mem_filter.1 hX).1 B' (hB'.trans_le hρw)
  have hdiff : ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ρ →
      DifferentiableAt ℂ (polPhiSm S c F.E (ellT S.L S.mT)) B := fun B hB => (han B hB).differentiableAt
  have hdiff' : ∀ B' : LBond (zoneT S' Q' univ j hj') → G.lieCSubmodule hG, ‖B'‖ < ρ →
      DifferentiableAt ℂ (polPhiSm S' c' F'.E (ellT S.L S.mT)) B' := fun B' hB' => (han' B' hB').differentiableAt
  -- the identity on the ball
  have hball : ∀ Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ρ,
      polPhiSm S' c' F'.E (ellT S.L S.mT) (L Z) - D * polPhiSm S c F.E (ellT S.L S.mT) Z = 0 := by
    refine real_points_lieC G hGc hG (W := ℂ)
      (F := fun Z => polPhiSm S' c' F'.E (ellT S.L S.mT) (L Z) - D * polPhiSm S c F.E (ellT S.L S.mT) Z)
      isOpen_ball (convex_ball _ _)
      (V := {Z | Z ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) ρ ∧ ∀ cb, (Z cb : Mat) ∈ G.lie})
      (fun Z hZ => hZ.1) (fun Z hZ => hZ.2) ?_ ⟨0, mem_ball_self hρ, fun _ => G.zero_mem_lie⟩ ?_ ?_
    · intro Z₀ hZ₀
      have h0 := mem_ball_zero_iff.1 hZ₀.1
      refine ⟨ρ - ‖Z₀‖, by linarith only [h0], fun Z hZr hZn => ⟨?_, hZr⟩⟩
      rw [mem_ball_zero_iff]
      have := norm_le_insert' Z Z₀
      linarith only [this, hZn]
    · intro Z hZ
      rw [mem_ball_zero_iff] at hZ
      exact (((hdiff' (L Z) ((norm_liftDataL_le Q Q' hj hj' hc Z).trans_lt hZ)).comp Z L.differentiableAt).sub
        ((hdiff Z hZ).const_mul D)).differentiableWithinAt
    · rintro Z ⟨hZ, hZr⟩
      rw [mem_ball_zero_iff] at hZ
      rw [sub_eq_zero]
      exact hsum Z hZr (hZ.trans_le hρε)
  have hev : (polPhiSm S' c' F'.E (ellT S.L S.mT) ∘ L) =ᶠ[𝓝 0] (D • polPhiSm S c F.E (ellT S.L S.mT)) := by
    filter_upwards [ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) hρ] with Z hZ
    exact sub_eq_zero.1 (hball Z hZ)
  -- the derivatives
  have hcd' : ContDiffOn ℂ 2 (polPhiSm S' c' F'.E (ellT S.L S.mT)) (ball 0 ρ) :=
    AnalyticOnNhd.contDiffOn (fun B' hB' => han' B' (mem_ball_zero_iff.1 hB')) isOpen_ball.uniqueDiffOn
  have hcd : ContDiffAt ℂ 2 (polPhiSm S c F.E (ellT S.L S.mT)) 0 :=
    (han 0 (by rw [norm_zero]; exact hρ)).contDiffAt
  have hL0 : L 0 = 0 := map_zero L
  have hcomp := iteratedFDeriv_comp_clm L isOpen_ball hcd' (x := 0) (by rw [hL0]; exact mem_ball_self hρ)
  have e1 := congrArg (fun f => f ![B₁, B₂]) hcomp
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL0] at e1
  have hv : (fun i => L (![B₁, B₂] i)) = ![L B₁, L B₂] := by funext i; fin_cases i <;> rfl
  rw [hv] at e1
  rw [← e1, (hev.iteratedFDeriv ℂ 2).eq_of_nhds, iteratedFDeriv_const_smul_apply hcd,
    smul_apply, smul_eq_mul]

end Cover
end CoreLean

end
