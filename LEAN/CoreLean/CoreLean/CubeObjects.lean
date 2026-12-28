module

public import CoreLean.CubeChartData

@[expose] public section

/-! # `prop:cube-gauge`, CG5a: the objects of the proof as functions of the representative

Proof of `prop:cube-gauge`, "The data and the form" and "The transformation". The background-field data of `□₀` at the
trivial pair (`cube_chart_data`) do not depend on the representative; a choice of them is a `CubeChart`. For a pair `q`
on the bonds of `□₀`:
* `X(q)`: the form `(ia₀)^{−1}log 𝐔^u` on the bonds of `T_□`, `u` the gauge of contours from `x_□` (`CubeChart.X`);
* `B''(q)`: the deviation of the data of `e^{ia₀X(q)}` from the trivial data (`CubeChart.B`);
* `𝔥(q) = 𝓗(𝔟_{B''})`: the form of `lem:support-moved-minimiser` at the trivial base (`CubeChart.h`);
* `w''(q) = w_{B''}` and `W(q) = (e^{ia₀𝔥})^{w''}`, the configuration `eq:moved-minimiser` (`CubeChart.w''`,
  `CubeChart.W`);
* `ĝ = ūu^{−1}` (`CubeChart.ghat`, `ū` the value of `u` at the point of the determining set of each block): the
  transformation of `lem:axial-representative` which puts `𝐔₀^u` into the axial gauge of `id`, `𝐔₀` the derived
  minimiser of the representative, which is in the axial gauge, so that its transports `W(y, x)` are `id`;
* `w = w''^{−1}ĝu` (`CubeChart.w`), so that `𝐔₀^w = ((𝐔₀^u)^ĝ)^{w''^{−1}}` (`gauge_gauge`).
* `CubeChart`, `CubeChart.X`, `CubeChart.B` (these two do not depend on the chart), `CubeChart.h`, `CubeChart.Z`, `CubeChart.w''`, `CubeChart.W`,
  `CubeChart.ghat`, `CubeChart.w`, `gauge_gauge`, `CubeChart.gauge_w`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput}

/-- **The background-field data of `□₀` at the trivial pair** (`cube_chart_data`). -/
structure CubeChart (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) where
  hΩ : (cubeT S Q n hn k).IsWide (cubeΩ S Q n hn k)
  D : Form1 N (SequenceAverages.N0 (cubeT S Q n hn k)) →
    retainedLayerBonds (cubeT S Q n hn k) (cubeΩ S Q n hn k) → Mat
  F₀ : lieForms (n := SequenceAverages.N0 (cubeT S Q n hn k)) hG → Form1 N (SequenceAverages.N0 (cubeT S Q n hn k))
  move : RetainedSupportMovedMinimiserAt (S := cubeT S Q n hn k) hG
    (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) hΩ
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.aV0 Q.P.Cmm
  inner : RetainedSupportedInnerBackgroundAt (S := cubeT S Q n hn k) hG (cubeΩ S Q n hn k)
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.δ Q.P.βb Q.P.B₆ Q.P.B₆'
  cont : RetainedSupportMovedBackgroundContinuationAt (S := cubeT S Q n hn k) hG
    (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) hΩ
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (cubeV0 S Q n hn k) D F₀ (cubeEps S Q) Q.P.aV0 Q.P.C_d Q.P.C_d'
  cov : RetainedSupportInnerCovariance hG (cubeT S Q n hn k) (cubeΩ S Q n hn k)
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q)

namespace CubeChart

variable {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
  (c : CubeChart Q n hn k)

variable (Q n hn k) in
/-- `X(q) = (ia₀)^{−1}log 𝐔^u` on the bonds of `T_□`. -/
def X (q : PairOn (N := N) S (cube0 S n k)) :
    supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat :=
  fun b => (Complex.I * aC S)⁻¹ • LogM (((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat)

variable (Q n hn k) in
/-- `B''(q)`: the deviation of the data of `e^{ia₀X(q)}` from the trivial data. -/
def B (q : PairOn (N := N) S (cube0 S n k)) : LBond (cubeT S Q n hn k) → Mat :=
  supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k)
    (supportMove (cubeOne S Q n hn k) (X Q n hn k q))

/-- `𝔥(q) = 𝓗(𝔟_{B''(q)})`. -/
def h (q : PairOn (N := N) S (cube0 S n k)) : Form1 N (SequenceAverages.N0 S) :=
  retainedSupportMovedForm (S := cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
    (cubeΩ S Q n hn k) c.hΩ
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (cubeV0 S Q n hn k) c.D c.F₀ (B Q n hn k q)

/-- `Z(q) = e^{ia₀𝔥(q)}`. -/
def Z (q : PairOn (N := N) S (cube0 S n k)) : Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC RelativeAverage.oneC (aC S • c.h q)

/-- `w''(q) = w_{B''(q)}`. -/
def w'' (q : PairOn (N := N) S (cube0 S n k)) : Site (SequenceAverages.N0 S) → GLN :=
  principalAdmissibleTransformation (cubeT S Q n hn k) .mean RelativeAverage.oneC (c.Z q)

/-- `W(q) = Z(q)^{w''(q)}`, the configuration `eq:moved-minimiser`. -/
def W (q : PairOn (N := N) S (cube0 S n k)) : Config N (SequenceAverages.N0 S) :=
  (c.Z q).gauge (c.w'' q)

variable (Q n hn k) in
/-- `ĝ = ūu^{−1}`, `ū(x) = u(y)` on the block `Δ(y)` of each point `y` of the determining set of `T_□`: the element of
`lem:axial-representative` which puts `𝐔₀^u` into the axial gauge of `id`. It is `W_{𝐔₀^u}(y, x) = ū(x)W_{𝐔₀}(y, x)u(x)^{−1}`
with `W_{𝐔₀} = id`, `𝐔₀` being in the axial gauge (the step "the factorisation of `w`" of the core's proof). -/
def ghat (q : PairOn (N := N) S (cube0 S n k)) (_U : SupportedConfig S (fineSet S (cube0 S n k)) N) :
    Site (SequenceAverages.N0 S) → GLN :=
  fun x => blockConst (cubeT S Q n hn k) (cubeU S n k q) x * (cubeU S n k q x)⁻¹

/-- `w = w''^{−1}ĝu`. -/
def w (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N) :
    Site (SequenceAverages.N0 S) → GLN :=
  fun x => (c.w'' q x)⁻¹ * ghat Q n hn k q U x * cubeU S n k q x

end CubeChart

omit [NeZero N] in
/-- `(𝐕^a)^b = 𝐕^{ba}`. -/
theorem gauge_gauge {m : ℕ} (V : Config N m) (a b : Site m → GLN) :
    (V.gauge a).gauge b = V.gauge (fun x => b x * a x) := by
  funext μ x
  simp only [Config.gauge, mul_inv_rev, mul_assoc]

/-- **`𝐔₀^w = ((𝐔₀^u)^ĝ)^{w''^{−1}}`.** -/
theorem CubeChart.gauge_w {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) :
    (cubeDerived Q n hn k q U).gauge (c.w q U) =
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)).gauge
        (fun x => (c.w'' q x)⁻¹) := by
  rw [gauge_gauge, gauge_gauge]
  rfl

end RetainedSmallField
end CoreLean

end
