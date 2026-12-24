module

public import CoreLean.CubeObjects

@[expose] public section

/-! # `prop:cube-gauge`, CG6a: clause (i) from the identity `(𝐔₀^u)^ĝ = W`

Proof of `prop:cube-gauge`, "The transformation": "With `w ≔ w''^{−1}gu` and the convention `(𝐕^a)^b = 𝐕^{ba}`,
`𝐔₀^w = W^{w''^{−1}} = e^{ia₀𝔥}` on the bonds of `□₀`, which is (i)". Since `W = Z^{w''}`, `W^{w''^{−1}} = Z = e^{ia₀𝔥}`
(`W_gauge_inv`); so the identity `(𝐔₀^u)^ĝ = W` on the bonds of `□₀` gives `𝐔₀^w = e^{ia₀𝔥}` there, bond by bond,
since the value of a gauge transform at a bond reads the configuration at that bond only (`gauge_eq_of_identity`).
* `W_gauge_inv`, `gauge_eq_of_identity`. -/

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

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
  {k : Fin 4 → Fin (stepQ S n)}

/-- **`W^{w''^{−1}} = e^{ia₀𝔥}`.** -/
theorem CubeChart.W_gauge_inv (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k)) :
    (c.W q).gauge (fun x => (c.w'' q x)⁻¹) = AverageHolo.moveC RelativeAverage.oneC (aC S • c.h q) := by
  unfold CubeChart.W
  rw [gauge_gauge]
  funext μ x
  simp only [Config.gauge, inv_mul_cancel, inv_one, one_mul, mul_one]
  rfl

/-- **Clause (i) from the identity `(𝐔₀^u)^ĝ = W` on the bonds of `□₀`.** -/
theorem CubeChart.gauge_eq_of_identity (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hid : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)) μ x = c.W q μ x)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    (cubeDerived Q n hn k q U).gauge (c.w q U) μ x = expU ((Complex.I * aC S) • c.h q μ x) := by
  rw [c.gauge_w]
  have e : ((((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)).gauge
      (fun x => (c.w'' q x)⁻¹)) μ x = ((c.W q).gauge (fun x => (c.w'' q x)⁻¹)) μ x := by
    show (fun x => (c.w'' q x)⁻¹) x *
        (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)) μ x *
        ((fun x => (c.w'' q x)⁻¹) (x + unit (SequenceAverages.N0 S) μ))⁻¹ =
      (fun x => (c.w'' q x)⁻¹) x * c.W q μ x * ((fun x => (c.w'' q x)⁻¹) (x + unit (SequenceAverages.N0 S) μ))⁻¹
    rw [hid μ x hx]
  rw [e, c.W_gauge_inv]
  simp only [AverageHolo.moveC, RelativeAverage.oneC, mul_one, Pi.smul_apply, smul_smul]

end RetainedSmallField
end CoreLean

end
