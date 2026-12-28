module

public import CoreLean.LP5i
public import CoreLean.LP4f

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4u: the derived minimiser is the configuration of any chart

`U_{n,X}(𝐔; U)` is the configuration of the chart chosen in its definition; by `same_base_moved` every chart of
`𝖲_X` at `(U|_X, 𝐔|_X)` gives the same configuration on the bonds of `X`, provided the moved data have orbits of small
constant on a polydisc containing the deviation.
* `derivedMinimiser_eq_chart`. -/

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

open Classical in
/-- **The derived minimiser is the configuration of any chart** (see the module documentation). -/
theorem derivedMinimiser_eq_chart (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ) (hn : n ≤ S.k) (hmc : mc ≤ S.mT)
    (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT))) (Ub Z : Config N (SequenceAverages.N0 S))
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
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z))
    {ρ : ℝ} (hρ : 0 < ρ) (hρw : ρ ≤ P.C_d * dw.ε₁)
    (hOrbit : ∀ B : LBond (derivedReblock S hG P mc n hn hmc hm X) → Mat, ‖B‖ < ρ → (∀ c, B c ∈ G.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ (((derivedReblock S hG P mc n hn hmc hm X).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
        RetainedSupportedMinimalOrbitAt hG (derivedReblock S hG P mc n hn hmc hm X)
          (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
          (retainedBackgroundMovedData (supportData hG (derivedSeq S hG P mc n hn hmc X) P hm X
            (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
              (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)) B) P.aV0 α)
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
            (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)) μ x := by
  intro μ x hx
  have hne : Nonempty (DerivedChart S hG P mc n hn hmc hm X
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)) := ⟨dw.toDerived⟩
  have e1 : derivedMinimiser S hG P mc n hn hmc hm X Ub Z = (Classical.choice hne).config := by
    unfold derivedMinimiser derivedMinimiserOn
    rw [dif_pos hne]
  rw [e1, DerivedChart.config_eq]
  set dc := (Classical.choice hne).toSupport
  set B := supportDeviation hG (derivedSeq S hG P mc n hn hmc X) P hm X
    (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Ub)
    (restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
      (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) Z)
  have hr : 0 < min ρ (P.C_d * dc.ε₁) := lt_min hρ (lt_of_le_of_lt (norm_nonneg _) dc.small)
  have hsame := same_base_moved hGc dc dw hcol hRM hComplex hAxC hr (min_le_right _ _)
    ((min_le_left _ _).trans hρw) (fun B' hB' hB'r => hOrbit B' (lt_of_lt_of_le hB' (min_le_left _ _)) hB'r) B
    (lt_min hBρ dc.small) hBl
  exact congrFun hsame ⟨(μ, x), hx⟩

end RetainedSmallField
end CoreLean

end
