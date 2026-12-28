module

public import CoreLean.LP4m
public import CoreLean.CubeObjects
public import CoreLean.CubeAnalytic
public import CoreLean.CubePointHelpers

@[expose] public section

/-! # `prop:cube-gauge`, CG10e: (ii), holomorphy and reality of `w` and `𝔥`

`def:cube-gauge`(ii): "`w` and `𝔥` are holomorphic functions of `A'`, and `w` has its values in `G` and `𝔥` in `𝔤`
when `𝐔` is a gauge field." With `𝔥(A') = 𝒜(B''(A'))` and `w(A') = w''(A')^{−1}ĝ(A')u(A')`, `ĝu = ū`:
* `B''` is analytic in `A'` at a representative (`deviation_param_analyticAt`, `X` analytic by `cubeX_analyticAt`),
  `𝒜` and `B ↦ w_B` are analytic at `B''` (the clause `move` of the cube chart), and the gauge of contours and its
  inverse are analytic (`cubeU_analyticAt`, `units_inv_analyticAt`): `cube_point_analytic`;
* at a real `A'`, `B''` is real (`cube_h_rep`), so that `𝒜(B'') ∈ 𝔤` and `w_{B''} ∈ G` (the clause `move`), and the gauge
  of contours has its values in `G` (`cubeU_mem`): `cube_point_real`.
The base of the chart is the trivial configuration read on the support, which is `id` (`supportedConfigValue_baseOne`);
`w''` is defined at `id`, and the two agree (`w''_eq_chart`).
* `w''_eq_chart`, `cube_point_analytic`, `cube_point_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
  {k : Fin 4 → Fin (stepQ S n)}

/-- `w''` is the transformation of the chart at the base read on the support. -/
theorem w''_eq_chart (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k)) (x : Site (SequenceAverages.N0 S)) :
    c.w'' q x = principalAdmissibleTransformation (cubeT S Q n hn k) .mean
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
      (AverageHolo.moveC (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeOne S Q n hn k)) (aC (cubeT S Q n hn k) • c.h q)) x := by
  have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  rw [hone]
  rfl

open Classical in
/-- **The analyticity of `𝔥` and `w` in `A'` at a point with the facts of a representative.** -/
theorem cube_point_analytic (c : CubeChart Q n hn k) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J A₀ : XBonds S (cube0 S n k) → Mat)
    (hW : ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
      ‖cubeW S n k U J A₀ b.val.1 b.val.2 - 1‖ < 1)
    (hdef : SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k)
      (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k (cubeMkPair n k A₀ U J))))
    (hdat : ∀ cb : LBond (cubeT S Q n hn k), AnalyticAt ℂ
      (fun A'' : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat =>
        ((layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportMove (cubeOne S Q n hn k) A'')) cb : Matˣ) : Mat))
        (CubeChart.X Q n hn k (cubeMkPair n k A₀ U J)))
    (hsm : ‖CubeChart.B Q n hn k (cubeMkPair n k A₀ U J)‖ < Q.P.C_d * cubeEps S Q)
    (hBl : ∀ cb, CubeChart.B Q n hn k (cubeMkPair n k A₀ U J) cb ∈ G.lieC) :
    (∀ μ y, AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => c.h (cubeMkPair n k A' U J) μ y) A₀) ∧
    (∀ x, AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((c.w (cubeMkPair n k A' U J) U x : GLN) : Mat)) A₀) := by
  -- `X` and `B''` are analytic
  have hX : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => CubeChart.X Q n hn k (cubeMkPair n k A' U J))
      A₀ := by
    rw [analyticAt_pi_iff]
    intro b
    exact cubeX_analyticAt n k U J b.val.1 b.val.2 A₀ (hW b)
  have hB := deviation_param_analyticAt (hG := hG) (Q := cubeDQ S Q n hn k) (P := Q.P) (hm := Q.m₁_le)
    (Y := cube0 S n k) (cubeOne S Q n hn k) (fun A' => CubeChart.X Q n hn k (cubeMkPair n k A' U J)) A₀ hX hdef hdat
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨hAan, -, hu, -⟩ := hAll (CubeChart.B Q n hn k (cubeMkPair n k A₀ U J)) hsm hBl
  -- `𝔥` is analytic
  have hH : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => c.h (cubeMkPair n k A' U J)) A₀ :=
    hAan.comp_of_eq hB rfl
  refine ⟨fun μ y => (analyticAt_pi_iff.1 ((analyticAt_pi_iff.1 hH) μ)) y, fun x => ?_⟩
  -- `w''` is analytic
  have hw'' : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((c.w'' (cubeMkPair n k A' U J) x : GLN) : Mat)) A₀ := by
    have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((c.w'' (cubeMkPair n k A' U J) x : GLN) : Mat)) =
        fun A' => ((principalAdmissibleTransformation (cubeT S Q n hn k) .mean
          (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k))
          (AverageHolo.moveC (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k)) (aC (cubeT S Q n hn k) • c.h (cubeMkPair n k A' U J))) x : GLN) : Mat) := by
      funext A'; rw [w''_eq_chart]
    rw [e]
    exact (hu x).1.comp_of_eq hB rfl
  -- `w = w''^{−1}·ū·u^{−1}·u`
  have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((c.w (cubeMkPair n k A' U J) U x : GLN) : Mat)) =
      fun A' => (((c.w'' (cubeMkPair n k A' U J) x)⁻¹ : GLN) : Mat) *
        ((cubeU S n k (cubeMkPair n k A' U J)
          (crd (cubeT S Q n hn k) 0 (determiningBlockOfFine (cubeT S Q n hn k) x).val.2) : GLN) : Mat) *
        (((cubeU S n k (cubeMkPair n k A' U J) x)⁻¹ : GLN) : Mat) *
        ((cubeU S n k (cubeMkPair n k A' U J) x : GLN) : Mat) := by
    funext A'
    simp only [CubeChart.w, CubeChart.ghat, blockConst, Units.val_mul, mul_assoc]
  rw [e]
  exact (((CoreLean.RelativeAverage.inv_analyticAt hw'').mul (cubeU_analyticAt n k U J _ A₀)).mul
    (CoreLean.RelativeAverage.inv_analyticAt (cubeU_analyticAt n k U J x A₀))).mul (cubeU_analyticAt n k U J x A₀)

open Classical in
/-- **The reality of `𝔥` and `w` at a real point.** -/
theorem cube_point_real (c : CubeChart Q n hn k) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hU : ∀ b, U b ∈ G.carrier) (J A' : XBonds S (cube0 S n k) → Mat) (hA : ∀ b, A' b ∈ G.lie)
    (hsm : ‖CubeChart.B Q n hn k (cubeMkPair n k A' U J)‖ < Q.P.C_d * cubeEps S Q)
    (hBl : ∀ cb, CubeChart.B Q n hn k (cubeMkPair n k A' U J) cb ∈ G.lieC)
    (hBr : ∀ cb, CubeChart.B Q n hn k (cubeMkPair n k A' U J) cb ∈ G.lie) :
    (∀ x, c.w (cubeMkPair n k A' U J) U x ∈ G.carrier) ∧ ∀ μ y, c.h (cubeMkPair n k A' U J) μ y ∈ G.lie := by
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll (CubeChart.B Q n hn k (cubeMkPair n k A' U J)) hsm hBl
  obtain ⟨hhr, hur, -⟩ := hR hBr
  refine ⟨fun x => ?_, fun μ y => hhr μ y⟩
  have hw : c.w'' (cubeMkPair n k A' U J) x ∈ G.carrier := by rw [w''_eq_chart]; exact hur x
  have hu := cubeU_mem n k hU J hA
  unfold CubeChart.w CubeChart.ghat blockConst
  exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem hw)
    (G.carrier.mul_mem (hu _) (G.carrier.inv_mem (hu x)))) (hu x)

end RetainedSmallField
end CoreLean

end
