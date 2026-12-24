module

public import CoreLean.CubeRealHyps
public import CoreLean.LP5i

@[expose] public section

/-! # `prop:cube-gauge`, CG6e-1: the derived minimiser through one fixed chart

Proof of `prop:cube-gauge`, "The transformation": "the derived minimiser `𝐔₀ = U_{n+1,□₀}(𝐔; U)` of Definition
`def:derived-minimiser` is defined, holomorphic in `A'` on the ball `𝒜`". The derived minimiser at a configuration `𝐕` is
the configuration `U(B)` of a chart chosen at `(U, 𝐕)`. The chart's configuration as a function of the deviation does not
depend on `𝐕`: a chart at `(U, 𝐕₀)` is a chart at `(U, 𝐕)` for every `𝐕` whose deviation is defined and small
(`SupportChart.transfer`), with the same function `B ↦ U(B)`; and two charts at one pair have the same configuration
`U(B)` on the bonds of the support on a common polydisc (`same_base_moved`). So on the bonds of `□₀`, the derived
minimiser at `𝐕` is `U₀(B_𝐕)`, `U₀` the configuration function of one fixed chart at the base `U`
(`cubeDerived_eq_fixed`), which is holomorphic in `B` (`chart_moved_analyticAt`).
* `SupportChart.transfer`, `SupportChart.transfer_moved`, `cubeDerived_eq_fixed`. -/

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

section Transfer

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **A chart at `(U, 𝐕₀)` is a chart at `(U, 𝐕)`** when the deviation of `𝐕` is defined and small. -/
def SupportChart.transfer {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) (hdef : SupportDeviationDefined hG Q P hm Y U V')
    (hsmall : ‖supportDeviation hG Q P hm Y U V'‖ < P.C_d * d.ε₁) : SupportChart hG Q P hm Y U V' :=
  ⟨d.ε₁, d.U₀, d.hΩ, d.D, d.F₀, d.nonneg, d.admissible, d.data_mem, d.data, hdef, hsmall, d.minimal, d.axial,
    d.move, d.continuation⟩

theorem SupportChart.transfer_moved {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) (hdef : SupportDeviationDefined hG Q P hm Y U V')
    (hsmall : ‖supportDeviation hG Q P hm Y U V'‖ < P.C_d * d.ε₁) (B : LBond T → Mat) :
    (d.transfer V' hdef hsmall).moved B = d.moved B := rfl

theorem SupportChart.transfer_ε₁ {U V : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (V' : SupportedConfig T Yf N) (hdef : SupportDeviationDefined hG Q P hm Y U V')
    (hsmall : ‖supportDeviation hG Q P hm Y U V'‖ < P.C_d * d.ε₁) : (d.transfer V' hdef hsmall).ε₁ = d.ε₁ := rfl

end Transfer

variable {S : SeqDom} {hG : G.LieInput}

/-- **On the bonds of `□₀` the derived minimiser is the configuration of a fixed chart at the base `U`.** -/
theorem cubeDerived_eq_fixed (hGc : IsClosed G.mats) (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    {V₀ : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N}
    (d₀ : SupportChart hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U)) V₀)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hComplex : G.carrier ≤ G.complexified) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) N) (α : ℝ),
      0 ≤ α → (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) X α →
      AxialTransportData G (cubeT S Q n hn k) .mean
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) X))
    {r : ℝ} (hr : 0 < r) (hr₀ : r ≤ Q.P.C_d * d₀.ε₁) (hrD : r ≤ Q.P.C_d * (Classical.choice hD).ε₁)
    (hOrbit : ∀ B : LBond (cubeT S Q n hn k) → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
      (((cubeT S Q n hn k).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
      RetainedSupportedMinimalOrbitAt hG (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (retainedBackgroundMovedData (supportData hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U))) B) Q.P.aV0 α)
    (hBn : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))‖ < r)
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lieC) :
    restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeDerived (S := S) Q n hn k q U) =
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (d₀.moved (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U))
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)))) := by
  rw [cubeDerived_eq_moved Q n hn k q U hD]
  set dD := (Classical.choice hD).toSupport
  have hsm : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))‖ <
      Q.P.C_d * d₀.ε₁ := lt_of_lt_of_le hBn hr₀
  have h := same_base_moved hGc dD (d₀.transfer _ dD.defined hsm) hcol hRM hComplex hAxC hr hrD hr₀ hOrbit _ hBn hBl
  rw [h]
  rfl

end RetainedSmallField
end CoreLean

end
