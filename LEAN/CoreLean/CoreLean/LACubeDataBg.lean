module

public import CoreLean.CubeGaugeProof
public import CoreLean.BGA5
public import CoreLean.BGC1
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # The data of a cube at the background

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "Let `□ ∈ 𝒢_l` with
`2 ⩽ l ⩽ n + 1` and `ζ_□ ≢ 0`, and let the pair be the background […]. In the first case the restriction of the pair to
`□₀` is a representative of the set of Definition `def:cube-gauge` for the cubes at scale `l − 1` with the radii
`ᾱ₀ = ᾱ₁ = B₃ε₁` (Lemma `lem:background-cubes`) […], and in both its configuration is `e^{ia₀𝔥}` in the covariant gauge
of the cube."

`cube_data_background`: for a good cube `k` at scale `m` and the background `U` (regular and critical, regular at the
radius `α_b`), the gauge of the cube with its chart (`cube_gauge_chart_statement`) and the representative
`(U|_{□₀}, J(U)|_{□₀})` with the form `A' = 0` (`background_cubes`) give every field of `CubeTermsData` which concerns
the gauge: `g.w = c.w`, the decomposition `w = w_rw_c`, the representative, the bounds `eq:cube-gauge` of `𝔥` on `□^{∼4}`
(at the Hölder exponent `β_d`), `U^Θ = e^{ia₀𝔥}`, and `Θ ∈ G`, `𝔥 ∈ 𝔤`. The pair `cubeMkPair m k 0 U|_{□₀} J|_{□₀}` is the
restriction of the background (`cubeMkPair_zero`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The pair of a cube with the form `A' = 0` is `(U, J)`. -/
theorem cubeMkPair_zero (S : SeqDom) (m : ℕ) (k : Fin 4 → Fin (stepQ S m))
    (U : SupportedConfig S (fineSet S (cube0 S m k)) N) (J : XBonds S (cube0 S m k) → Mat) :
    cubeMkPair m k 0 U J = (U, J) := by
  unfold cubeMkPair
  congr 1
  funext b
  simp [expU]

/-- **The data of a cube at the background which concern the gauge** (see the module documentation). -/
theorem cube_data_background (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁₁ C₁₇ cbg : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧ 0 < cbg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 * S.L ≤ S.R * S.L ^ S.mM → 0 ≤ Q.βd → Q.βd ≤ P₀.βb →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ αb : ℝ, 0 < αb → RetainedBaseFieldBounds (S := S) hG W U αb →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ cbg → αb ≤ cbg → (S.L : ℝ) ^ 2 * αb ≤ cbg →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * αb)) ≤ cbg → Q.P.C_d' * (2 * αb) ≤ Q.P.aV1' → 2 * αb ≤ Q.P.aV1 →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₁₁ → C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb)) ≤ 1 / 2 →
    ∀ (m : ℕ) (hn : m + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S m)), IsGood S m k →
    ∃ (c : CubeChart Q m hn k) (g : CubeGauge Q m hn k αb αb (baseSite S m k)),
      (∀ q U' A', g.w q U' A' = c.w q U') ∧
      (∀ q U' A', CubePairRep Q (m + 1) hn (cube0 S m k) αb αb q U' A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ∧
      CubePairRep Q (m + 1) hn (cube0 S m k) αb αb
        (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
          (restrictForm S (cube0 S m k) (current (aC S) hG U)))
        (restrictSupport S (fineSet S (cube0 S m k)) U) 0 ∧
      sp S.L S.k (m + 1) * sup1On S (cube4 S m k)
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * αb ∧
      sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k) (fun _ _ => 1)
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * αb ∧
      sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k) (m + 1) (fun _ _ => 1) Q.βd
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * αb ∧
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hn Q.mc_le (cube0 S m k)) (fun _ _ => 1)
          (fun _ => 1) (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * αb ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
        (pairConfig S (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U)))).gauge
          (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          μ x =
        expU ((Complex.I * aC S) • g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0
          μ x)) ∧
      (∀ x, cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0 x ∈
          G.carrier) ∧
      (∀ μ y, g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0 μ y ∈
          G.lie) := by
  obtain ⟨c₁₁, C₁₇, hc₁₁, hC₁₇, hCG⟩ := cube_gauge_chart_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀ (le_refl P₀.βb)
  obtain ⟨cbg, hcbg, hBG⟩ := background_cubes G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₁₁, C₁₇, cbg, hc₁₁, hC₁₇, hcbg, fun S Q hSL hSame hϱ hM h10 hRM hβd0 hβdb W hW U hUG hreg hcrit αb hαb hregα
    hb1 hb2 hb3 hb4 hb5 hb6 hc11 hc17 m hn k hgood => ?_⟩
  obtain ⟨c, g, hcg, hbounds, -⟩ := hCG S Q hSL hSame hϱ hM h10 m hn hαb.le hαb.le hc11 k
  have hqe : cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
      (restrictForm S (cube0 S m k) (current (aC S) hG U)) = restrictPair S (cube0 S m k) U (current (aC S) hG U) :=
    cubeMkPair_zero S m k _ _
  have hdec : ∀ q U' A', CubePairRep Q (m + 1) hn (cube0 S m k) αb αb q U' A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb)) := by
    intro q U' A' h
    obtain ⟨wr, wc, hwr, hw⟩ := (hbounds q U' A' h).2.2.2.2
    exact ⟨wr, wc, hwr, fun x hx => ⟨(hw x hx).1, (hw x hx).2.trans (le_of_eq (by ring))⟩⟩
  obtain ⟨hq, -, hreal⟩ := hBG S Q hSL hSame hϱ hM h10 hRM hW U hUG hreg hcrit αb hαb hregα hb1 hb2 hb3 hb4 hb5 hb6 m hn k
    hgood
  obtain ⟨hΘ, h𝔥, hgauge⟩ := hreal g C₁₇ hC₁₇.le hc17 hdec
  rw [← hqe] at hq hΘ h𝔥 hgauge
  obtain ⟨h1, h2, h3, h4, -⟩ := hbounds _ _ _ hq
  exact ⟨c, g, fun q U' A' => (hcg q U' A').1, hdec, hq, h1, h2, h3 Q.βd hβd0 hβdb, h4, hgauge, hΘ, h𝔥⟩

end RetainedSmallField
end CoreLean
