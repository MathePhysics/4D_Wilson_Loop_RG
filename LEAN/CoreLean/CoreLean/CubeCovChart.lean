module

public import CoreLean.CubeCovW
public import CoreLean.CubeObjects

@[expose] public section

/-! # `prop:cube-gauge`, CG7d1: the covariance of `𝔥` and `w''` at the chart of `□₀`

Proof of `prop:cube-gauge`, "The covariance (iii)": "Hence `𝔥' = Ad_c𝔥`, `w''' = cw''c^{−1}`". The trivial pair of the
chart is the trivial configuration (`cube_U_one`) with the trivial data (`cubeV0_one`), so that the moved form and the
moved transformation of the chart are those of `movedForm_Ad` and `movedTransformation_Ad`, with the covariance data
of the chart (`CubeChart.cov`). For two pairs whose deviations satisfy `B''' = Ad_cB''`, `c ∈ G^c`, and lie in the ball
of the chart, `𝔥' = Ad_c𝔥` (`CubeChart.h_Ad`) and `w''' = cw''c^{−1}` (`CubeChart.w''_Ad`).
* `cube_U_one`, `cubeV0_one`, `CubeChart.h_Ad`, `CubeChart.w''_Ad`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput}

/-- The trivial pair of `□₀` is the trivial configuration. -/
theorem cube_U_one (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k) =
      RelativeAverage.oneC :=
  supportedConfigValue_baseOne (N := N) _ _

/-- The data of the trivial pair of `□₀` are trivial. -/
theorem cubeV0_one (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    ∀ b, cubeV0 S Q n hn k b = 1 := by
  intro b
  change layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
    (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) b = 1
  rw [cube_U_one]
  unfold layerData
  rw [averaged_oneC]
  rfl

namespace CubeChart

variable {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
  (c : CubeChart Q n hn k)

/-- **`𝔥' = Ad_c𝔥`** for deviations with `B''' = Ad_cB''` in the ball of the chart. -/
theorem h_Ad (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    (hh : 1 ≤ hS (cubeT S Q n hn k))
    (hnl : ∀ l, 4 * hS (cubeT S Q n hn k) + 4 ≤
      nn (hS (cubeT S Q n hn k)) (cubeT S Q n hn k).mT (cubeT S Q n hn k).k l)
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hr : 0 < Q.P.C_d * cubeEps S Q)
    (q q' : PairOn (N := N) S (cube0 S n k)) {g : GLN} (hg : g ∈ G.complexified)
    (hB : B Q n hn k q' = fun d => Ad g (B Q n hn k q d)) (hBl : ∀ d, B Q n hn k q d ∈ G.lieC)
    (hBn : ‖B Q n hn k q‖ < Q.P.C_d * cubeEps S Q) (hBn' : ‖B Q n hn k q'‖ < Q.P.C_d * cubeEps S Q) :
    c.h q' = AdF1 (fun _ => g) (c.h q) := by
  have hU := cube_U_one Q n hn k
  have hmove := c.move
  have hinner := c.inner
  have hcov := c.cov
  unfold h
  rw [hU] at hmove hinner hcov ⊢
  obtain ⟨hPhase, hRows, F₁, α, a₅, B₅, ha₅, hC⟩ := hcov
  rw [hB]
  exact movedForm_Ad hG hGc (cubeT S Q n hn k) hh hnl hRM hComplex _ (cubeΩ S Q n hn k) c.hΩ
    (cubeV0_one Q n hn k) c.D c.F₀ F₁ ha₅ hr hmove hC hinner hPhase hRows g hg _ hBl hBn (hB ▸ hBn')

/-- **`w''' = cw''c^{−1}`** for deviations with `B''' = Ad_cB''` in the ball of the chart. -/
theorem w''_Ad (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    (hh : 1 ≤ hS (cubeT S Q n hn k)) (hL : 11 ≤ (cubeT S Q n hn k).L)
    (hnl : ∀ l, 4 * hS (cubeT S Q n hn k) + 4 ≤
      nn (hS (cubeT S Q n hn k)) (cubeT S Q n hn k).mT (cubeT S Q n hn k).k l)
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hr : 0 < Q.P.C_d * cubeEps S Q)
    (q q' : PairOn (N := N) S (cube0 S n k)) {g : GLN} (hg : g ∈ G.complexified)
    (hB : B Q n hn k q' = fun d => Ad g (B Q n hn k q d)) (hBl : ∀ d, B Q n hn k q d ∈ G.lieC)
    (hBn : ‖B Q n hn k q‖ < Q.P.C_d * cubeEps S Q) (hBn' : ‖B Q n hn k q'‖ < Q.P.C_d * cubeEps S Q) :
    ∀ x, c.w'' q' x = g * c.w'' q x * g⁻¹ := by
  have hU := cube_U_one Q n hn k
  have hmove := c.move
  have hinner := c.inner
  have hcov := c.cov
  unfold w'' Z h
  rw [hU] at hmove hinner hcov ⊢
  obtain ⟨hPhase, hRows, F₁, α, a₅, B₅, ha₅, hC⟩ := hcov
  rw [hB]
  exact movedTransformation_Ad hG hGc (cubeT S Q n hn k) hh hL hnl hRM hComplex _ (cubeΩ S Q n hn k) c.hΩ
    (cubeV0_one Q n hn k) c.D c.F₀ F₁ ha₅ hr hmove hC hinner hPhase hRows g hg _ hBl hBn (hB ▸ hBn')

end CubeChart

end RetainedSmallField
end CoreLean

end
