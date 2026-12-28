module

public import CoreLean.LP4m
public import CoreLean.CubeReal
public import CoreLean.CubeAnalytic

@[expose] public section

/-! # `prop:cube-gauge`, CG6e-3: the two sides of the identity are analytic in `A'`

Proof of `prop:cube-gauge`, "The transformation": "Hence `g` extends to a holomorphic function of `A' ∈ 𝒜`, and the
identity `(𝐔₀^u)^g = W`, which holds at the real points of the ball `𝒜`, holds on `𝒜` by Lemma `lem:real-points`(i)."
Both sides are compositions of analytic maps:
* the left side `𝐔₀^ū` at a bond: on the bonds of `□₀`, `𝐔₀` is `U₀(B(A'))` for a fixed chart at the base `U`
  (`cubeDerived_eq_fixed`), `B(A')` the deviation of `e^{ia₀A'}U` from `D(U)`, analytic where the data of
  `e^{ia₀A''}U` are analytic in `A''` (`deviation_param_analyticAt`), and `B ↦ U₀(B)` is analytic
  (`chart_moved_analyticAt`); `ū` is analytic (`cubeU_analyticAt`): `fixed_side_analyticAt`;
* the right side `W` at a bond: `W(A') = U_□(B''(A'))`, `U_□` the configuration of the cube's chart (`toSupportChart_moved`),
  `B''(A')` the deviation of `e^{ia₀X(A')}` from the trivial data, `X(A')` analytic (`cubeX_analyticAt`):
  `cube_side_analyticAt`.
* `formT`, `restrict_pair_eq_move`, `fixed_side_analyticAt`, `cube_side_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput}

variable (S) in
/-- A form on the bonds of `□₀` as a form on the bonds of `T_□`. -/
def formT (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (A' : XBonds S (cube0 S n k) → Mat) :
    supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat :=
  fun b => A' ⟨b.val, b.2⟩

/-- `𝐔 = e^{ia₀A'}U` on the bonds of `T_□`. -/
theorem restrict_pair_eq_move (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat) :
    restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (pairConfig S (cubeMkPair n k A' U J)) =
      supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A') := by
  funext b
  change supportedConfigValue S (fineSet S (cube0 S n k)) (cubeMkPair n k A' U J).1 b.val.1 b.val.2 =
    expU ((Complex.I * aC S) • A' ⟨b.val, b.2⟩) *
      supportedConfigValue S (fineSet S (cube0 S n k)) U b.val.1 b.val.2
  have hb : (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S (cube0 S n k)) := b.2
  unfold supportedConfigValue
  split_ifs with h1
  · rfl
  · exact absurd hb h1

open Classical in
/-- **The left side `𝐔₀^ū` is analytic in `A'`** at a bond, `𝐔₀` read through a fixed chart at the base `U`. -/
theorem fixed_side_analyticAt (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat)
    {V₀ : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N}
    (d₀ : SupportChart hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) V₀)
    (A₀ : XBonds S (cube0 S n k) → Mat)
    (hdef : SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A₀)))
    (hdat : ∀ cb : LBond (cubeT S Q n hn k), AnalyticAt ℂ
      (fun A'' : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat =>
        ((layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U)) A'')) cb : Matˣ) : Mat)) (formT S Q n hn k A₀))
    (hsm : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A₀))‖ < Q.P.C_d * d₀.ε₁)
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A₀)) c ∈ G.lieC)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((((d₀.moved (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A')))).gauge
        (blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A' U J)))) μ x : GLN) : Mat)) A₀ := by
  -- the deviation
  have hlin : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => formT S Q n hn k A') A₀ := by
    rw [analyticAt_pi_iff]
    intro b
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S (cube0 S n k) => Mat)
      (⟨b.val, b.2⟩ : XBonds S (cube0 S n k))).analyticAt A₀
  have hB := deviation_param_analyticAt (hG := hG) (Q := cubeDQ S Q n hn k) (P := Q.P) (hm := Q.m₁_le)
    (Y := cube0 S n k) _ (fun A' => formT S Q n hn k A') A₀ hlin hdef hdat
  -- the chart's configuration along it
  have hmv : ∀ ν y, AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((d₀.moved (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A'))) ν y : GLN) : Mat)) A₀ :=
    fun ν y => (chart_moved_analyticAt d₀ _ hsm hBl ν y).comp_of_eq hB rfl
  -- the block values of the gauge of contours
  have hub : ∀ y, AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A' U J)) y : GLN) : Mat)) A₀ :=
    fun y => cubeU_analyticAt n k U J _ A₀
  have e : (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((((d₀.moved (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A')))).gauge
        (blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A' U J)))) μ x : GLN) : Mat)) =
      fun A' => ((blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A' U J)) x : GLN) : Mat) *
        ((d₀.moved (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U))
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A'))) μ x : GLN) : Mat) *
        (((blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A' U J))
          (x + unit (SequenceAverages.N0 S) μ))⁻¹ : GLN) : Mat) := by
    funext A'
    simp only [Config.gauge, Units.val_mul]
    rfl
  rw [e]
  exact ((hub x).mul (hmv μ x)).mul (CoreLean.RelativeAverage.inv_analyticAt (hub _))

open Classical in
/-- **The right side `W` is analytic in `A'`** at a bond. -/
theorem cube_side_analyticAt {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J : XBonds S (cube0 S n k) → Mat)
    (hmem : ∀ c, cubeV0 S Q n hn k c ∈ G.carrier)
    (hdata : SupportedRegularData (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeV0 S Q n hn k) (cubeEps S Q))
    (hmin : SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (cubeV0 S Q n hn k) (cubeOne S Q n hn k))
    (A₀ : XBonds S (cube0 S n k) → Mat)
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
    (hBl : ∀ c, CubeChart.B Q n hn k (cubeMkPair n k A₀ U J) c ∈ G.lieC)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => ((c.W (cubeMkPair n k A' U J) μ x : GLN) : Mat)) A₀ := by
  -- `X(A')` is analytic
  have hX : AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => CubeChart.X Q n hn k (cubeMkPair n k A' U J)) A₀ := by
    rw [analyticAt_pi_iff]
    intro b
    exact cubeX_analyticAt n k U J b.val.1 b.val.2 A₀ (hW b)
  have hB := deviation_param_analyticAt (hG := hG) (Q := cubeDQ S Q n hn k) (P := Q.P) (hm := Q.m₁_le)
    (Y := cube0 S n k) (cubeOne S Q n hn k) (fun A' => CubeChart.X Q n hn k (cubeMkPair n k A' U J)) A₀ hX hdef hdat
  set d := c.toSupportChart hmem hdata hmin (supportMove (cubeOne S Q n hn k)
    (CubeChart.X Q n hn k (cubeMkPair n k A₀ U J))) hdef hsm
  have e : (fun A' : XBonds S (cube0 S n k) → Mat => ((c.W (cubeMkPair n k A' U J) μ x : GLN) : Mat)) =
      fun A' => ((d.moved (CubeChart.B Q n hn k (cubeMkPair n k A' U J)) μ x : GLN) : Mat) := by
    funext A'
    exact congrArg (fun C : Config N (SequenceAverages.N0 S) => ((C μ x : GLN) : Mat))
      (c.toSupportChart_moved (hmem := hmem) (hdata := hdata) (hmin := hmin) (hdef := hdef) (hsmall := hsm)
        (cubeMkPair n k A' U J)).symm
  rw [e]
  exact (chart_moved_analyticAt d _ hsm hBl μ x).comp_of_eq hB rfl

end RetainedSmallField
end CoreLean

end
