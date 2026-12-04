import CoreLean.RetainedBasePairSetting
import CoreLean.RetainedDivergenceOperatorChart

/-! Uniform application of the pair and divergence operators in the physical base setting. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge SFBounds LatticePaths BlockHolonomies
  SmallFieldBlocks PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The physical pair and divergence estimates in the rebased sequence.
The standing torus-size condition of the wide walk branch is supplied separately. -/
def RetainedBaseDivergenceApplication (hG : G.LieInput)
    (P : RetainedPropagatorCorollaryParameters S.L)
    (cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κ γb CT β cDiv Bd : ℝ) : Prop :=
  let R₁ := (P.size.R_sf : ℝ)
  let M₁ := (S.L : ℝ)^P.size.m₁
  let Creg := (1 + R₁ / 5) * B₂ * (S.L : ℝ)^3
  let K₁ := (20 * (S.L : ℝ) + 3 * R₁) * M₁ * (S.L : ℝ)^3
  let K₂ := 30 * (N : ℝ) * (S.L : ℝ)^3 * M₁ * Creg
  let cSet := min (c₅ / K₁) (retainedRegularSettingCutoff P N cPair cAvg c₆ cS / (1 + K₂))
  ∀ (hm : P.size.m₁ ≤ S.mM), 6 * (S.L : ℝ) * R₁ * M₁ ≤ RM →
  ∀ (ΩD : Set Torus), S.Ω 1 ⊆ ΩD →
    (∃ C : Set Torus, C ⊆ Lat (ellT S.L S.mT) (sM S 0) ∧
      ΩD = ⋃ c ∈ C, cell (sM S 0) c) →
  ∀ (Z : Set Fine), RetainedBaseNeighbourhood S P.size.m₁ P.size.R_sf ΩD Z →
  ∀ (U : Cfg) (α : ℝ), 0 ≤ α →
    (∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U μ x ∈ G.carrier) →
    RetainedBaseFieldBounds (S := S) hG Z U α → K₁ * α ≤ c₅ →
  ∃ hCells : RetainedBaseCells S P.size.m₁,
    let T := retainedBaseReblock S P.size.m₁ hm hCells
    let U₀ := retainedBaseGaugeExtension Z U
    let α₀ := Creg * α
    let εp := 30 * Real.sqrt N * (S.L : ℝ)^3 * M₁ * α₀
    ∀ (_ : S.IsWide ΩD), 16 ≤ ellT S.L S.mT →
      max ϱ (max (S.toContSeq.r1 (1 / 2) (θ / 2)) (6 * (S.L : ℝ) * R₁ * M₁)) ≤ RM →
    ∀ (X : Forms) (α₁ : ℝ), 0 ≤ α₁ → RetainedBaseComplexBounds G Z U X α₁ →
      α + α₁ ≤ cSet →
    let V := AverageHolo.moveC U₀ (truncD T (T.ef ⁻¹' ΩD) X)
    ∀ (J : Forms) (γ : ℝ), RetainedPairDivergenceSetting (S := T) G V J β γ → γ ≤ cDiv →
      (10 * T.L ^ T.mM < T.L ^ T.mT ∨
        (P.size.m_sf ≤ T.mM ∧ ∃ u : Fine → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U₀ = (RelativeAverage.oneC (N := N)).gauge u)) →
      RetainedPairOperatorsAt (S := T) hG ΩD U₀ X J P.rate
        (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κ γb CT α₁ γ ∧
      ∃ (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T))
        (p : Form1 N (SequenceAverages.N0 T)),
        RetainedPairDivergenceWitness (S := T) G V J β γ K ψ p ∧
        RetainedDivergenceOperatorsAt (S := T) hG ΩD U₀ X K ψ p P.rate
          (retainedGlobalBoundConstant T P.rate (P.coefficient N)) θ Bd κ γb CT α₁ β γ CQ

/-- The uniform base-setting conclusion through the pair and divergence operator propositions. -/
def RetainedBaseDivergenceSettingTheorem (hG : G.LieInput) (L : ℕ) (cAvg c₆ cS : ℝ) : Prop :=
  ∃ (P : RetainedPropagatorCorollaryParameters L) (cPair θ ϱ CQ κ γb CT c₅ B₂ : ℝ),
    0 < cPair ∧ 0 < θ ∧ 0 < P.rate ∧ θ ≤ P.rate / 16 ∧ 3 ≤ CQ ∧
    1 ≤ κ ∧ 0 < γb ∧ 0 ≤ CT ∧ 0 < c₅ ∧ 0 ≤ B₂ ∧
    (∀ (S : SeqDom) (hSL : S.L = L),
      RetainedBaseSettingTheorem (S := S) hG (hSL.symm ▸ P) cPair cAvg c₆ cS θ ϱ c₅ B₂) ∧
    ∀ β : ℝ, 0 < β → β < 1 →
      ∃ cDiv Bd : ℝ, 0 < cDiv ∧ cDiv ≤ cPair ∧ 0 < Bd ∧
        ∀ (S : SeqDom) (hSL : S.L = L),
          RetainedBaseDivergenceApplication (S := S) hG (hSL.symm ▸ P)
            cPair cAvg c₆ cS θ ϱ c₅ B₂ CQ κ γb CT β cDiv Bd

end

end CoreLean.WalkLocal
