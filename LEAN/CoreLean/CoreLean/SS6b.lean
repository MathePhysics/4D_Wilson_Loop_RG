module

public import CoreLean.SS6a
public import CoreLean.LP4u

@[expose] public section

/-! # `prop:space-stability`(ii), SS6b: one chart for a disc of configurations

Proof of (ii), "The data": "the deviation `B_τ` of the data of `𝐔_τ` from `V₀` [...] is defined, holomorphic in `τ`,
and `‖B_τ‖_∞ ≤ ½ε₁ ≤ C_dε₁`. By Definition `def:derived-minimiser` and Theorem `thm:background-field`(ii) and (iii),
`U_{m,Z}(𝐔_τ; U) = (e^{ia₀𝓗_τ}U₀)^{w_τ}` [...] holomorphic in `τ` on the disc." A chart of the minimal sequence of `Z`
at `(U, 𝐔)` serves every `𝐔'` whose deviation from the data of `U` is defined and small: only the fields `defined` and
`small` of a chart depend on `𝐔` (`SupportChart.retarget`), and its configuration `U(B)` does not
(`SupportChart.retarget_moved`). So the derived configuration of `𝐔'` is `U(B_{𝐔'})` of the one chart on the bonds of
`Z` (`derivedMinimiser_one_chart`, with `derivedMinimiser_eq_chart`).
* `SupportChart.retarget`, `SupportChart.retarget_moved`, `derivedMinimiser_one_chart`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Retarget

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **A chart at `(U, 𝐔)` retargeted to `(U, 𝐔')`**: the same base, Dirichlet data and constant. -/
def SupportChart.retarget {U V V' : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (hdef : SupportDeviationDefined hG Q P hm Y U V')
    (hsm : ‖supportDeviation hG Q P hm Y U V'‖ < P.C_d * d.ε₁) : SupportChart hG Q P hm Y U V' :=
  { d with defined := hdef, small := hsm }

theorem SupportChart.retarget_moved {U V V' : SupportedConfig T Yf N} (d : SupportChart hG Q P hm Y U V)
    (hdef : SupportDeviationDefined hG Q P hm Y U V')
    (hsm : ‖supportDeviation hG Q P hm Y U V'‖ < P.C_d * d.ε₁) : (d.retarget hdef hsm).moved = d.moved := rfl

end Retarget

/-- **The derived configuration of `𝐔'` is `U(B_{𝐔'})` of one chart** at `(U, 𝐔)` on the bonds of the support, for
every `𝐔'` whose deviation is defined, in `𝔤^c`, and of norm less than `ρ ≤ C_dε₁`. -/
theorem derivedMinimiser_one_chart (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT)
    (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT))) (Ub Z₀ Z : Config N (SequenceAverages.N0 S))
    (hcol : SupportCollar (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X))
    (hRM : 2 * (derivedReblock S hG P mc n hn hmc hm X).L ≤ (derivedReblock S hG P mc n hn hmc hm X).R *
      (derivedReblock S hG P mc n hn hmc hm X).L ^ (derivedReblock S hG P mc n hn hmc hm X).mM)
    {cax : ℝ}
    (hAxC : ∀ (W : SupportedConfig (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) N) (α : ℝ), 0 ≤ α →
      (((derivedReblock S hG P mc n hn hmc hm X).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (derivedReblock S hG P mc n hn hmc hm X) hG
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) W α →
      AxialTransportData G (derivedReblock S hG P mc n hn hmc hm X) .mean
        (supportedConfigValue (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) W))
    (dw : SupportChart hG (derivedSeq S hG P mc n hn hmc X) P hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z₀))
    {ρ : ℝ} (hρ : 0 < ρ) (hρw : ρ ≤ P.C_d * dw.ε₁)
    (hOrbit : ∀ B : LBond (derivedReblock S hG P mc n hn hmc hm X) → Mat, ‖B‖ < ρ → (∀ c, B c ∈ G.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((derivedReblock S hG P mc n hn hmc hm X).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
          (retainedBackgroundMovedData (supportData hG (derivedSeq S hG P mc n hn hmc X) P hm X
            (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
              (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)) B) P.aV0 α)
    (hdef : SupportDeviationDefined hG (derivedSeq S hG P mc n hn hmc X) P hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z))
    (hBρ : ‖supportDeviation hG (derivedSeq S hG P mc n hn hmc X) P hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)‖ < ρ)
    (hBl : ∀ c, supportDeviation hG (derivedSeq S hG P mc n hn hmc X) P hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z) c ∈ G.lieC) :
    ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      derivedMinimiser S hG P mc n hn hmc hm X Ub Z μ x =
        dw.moved (supportDeviation hG (derivedSeq S hG P mc n hn hmc X) P hm X
          (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
            (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
          (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
            (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)) μ x :=
  derivedMinimiser_eq_chart hGc hComplex S P mc n hn hmc hm X Ub Z hcol hRM hAxC
    (dw.retarget hdef (lt_of_lt_of_le hBρ hρw)) hρ hρw hOrbit hBρ hBl

end RetainedSmallField
end CoreLean

end
