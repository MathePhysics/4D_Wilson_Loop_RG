module

public import CoreLean.CubeChartData
public import CoreLean.CubePointHelpers

@[expose] public section

/-! # `prop:cube-gauge`: the facts of the deviation and of the charts on `□₀`, stated explicitly

`cube_dev_facts` and `cube_chart_facts` (LP4r) at the cube of a step: `l = n + 1`, the cube `□` of `π_n`, so that
`□₀ = □^{∼5}`, the sequence `T_□`, and the base `U'` restricted to the bonds of `□₀`, with the statements written out
without local definitions.
* `cube_dev_explicit`, `cube_chart_explicit`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **`cube_dev_facts` at the cube of a step**, explicitly. -/
theorem cube_dev_explicit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
      (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) →
    ∀ A : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat,
      (∀ b, A b ∈ G.lieC) → (∀ b, sp S.L S.k (n + 1) * ‖A b‖ ≤ c₁) →
      SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub)
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) A) ∧
      ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub)
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) A)‖ ≤
        K * ((S.L : ℝ) * c₁) ∧
      (∀ cb, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub)
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) A) cb ∈
        G.lieC) ∧
      (∀ cb : LBond (cubeT S Q n hn k), AnalyticAt ℂ
        (fun A'' : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat =>
          ((layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub)
              A'')) cb : Matˣ) : Mat)) A) ∧
      ((∀ b, A b ∈ G.lie) → ∀ cb, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub)
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) A) cb ∈
        G.lie) := by
  obtain ⟨c, K, hc, hK, hD⟩ := cube_dev_facts G hG hGc R₀ P₀ hP₀
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k Ub hUbG c₀ c₁ hc₀ hc₁ h1 h2 hPl A hAl hAb
  have h := hD S Q hSL hSame hϱ hM (n + 1) (by omega) hn (stepCube S n k) (isScaleCube_stepCube S n k)
    Ub hUbG c₀ c₁ hc₀ hc₁ h1 h2 hPl A hAl hAb
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

open Classical in
/-- **`cube_chart_facts` at the cube of a step**, explicitly. -/
theorem cube_chart_explicit (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {cax : ℝ} (hcax : 0 < cax) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
      (Ub : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G Ub → ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ → 0 < c₁ →
      (S.L : ℝ) ^ 2 * c₀ ≤ c → (S.L : ℝ) * c₁ ≤ c →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
        hs ((plaq Ub μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) →
    (∀ V : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N,
      SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) V →
      ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) V‖ <
        Q.P.C_d * (2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁)) →
      ∃ d : SupportChart hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub) V,
        d.ε₁ = 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁)) ∧
    (∀ B : LBond (cubeT S Q n hn k) → Mat, ‖B‖ ≤ 2 * ((S.L : ℝ) ^ 2 * c₀) + 2 * (K + 1) * ((S.L : ℝ) * c₁) →
      (∀ cb, B cb ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
      (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
      RetainedSupportedMinimalOrbitAt hG (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (retainedBackgroundMovedData (supportData hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Ub)) B) Q.P.aV0 α) := by
  obtain ⟨c, hc, hCh⟩ := cube_chart_facts G hG hGc hconn R₀ P₀ hP₀ hcax hK
  refine ⟨c, hc, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k Ub hUbG c₀ c₁ hc₀ hc₁ h1 h2 hPl
  exact hCh S Q hSL hSame hϱ hM (n + 1) (by omega) hn (stepCube S n k) (isScaleCube_stepCube S n k)
    Ub hUbG c₀ c₁ hc₀ hc₁ h1 h2 hPl

end RetainedSmallField
end CoreLean

end
