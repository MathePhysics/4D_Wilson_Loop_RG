module

public import CoreLean.RetainedNearbyCriticalStatement
public import CoreLean.RetainedCriticalComparisonStatement
public import CoreLean.RetainedLandauBoxStatement

@[expose] public section

/-! The nearby-data result on the common block size of the base and
critical theorems. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows[" S "]" => LBond S → Mat
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The logarithm of the data quotient is taken on its defined branch. -/
def RetainedNearbyConstraintDefined (S : SeqDom) (V V₀ : LBond S → Matˣ) : Prop :=
  ∀ c, spectrum ℂ
    (constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c : Mat) ⊆ Complex.slitPlane

/-- The common chart at the chosen real reference on one physical sequence. -/
def RetainedNearbyCriticalPairAt (hG : G.LieInput) (S : SeqDom) (U : Cfg[S])
    (α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∃ d : RetainedCriticalSolutionData hG U (Cpf * α) a₄ B_H C₆,
      RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧
      RetainedCriticalSliceMinimumAt d ∧ RetainedCriticalComparisonAt d a₅ ∧
      ∀ V : LBond S → Matˣ, (∀ c, V c ∈ G.carrier) →
      RetainedNearbyConstraintDefined S V (layerData S U) →
      let b := principalConstraintField S V (layerData S U)
      let s := Cpf * α + nearbyCriticalLayerNorm S b
      nearbyCriticalLayerNorm S b ≤ a₅ →
      (S.L : ℝ) * B₅ * s < c₄ →
      (1 + 10 * B₅) * s ≤ cb →
      512 * (B₅ + Real.sqrt N * Cpf) * s ≤ 1 →
      b = constraintField S .mean V (layerData S U) ∧
      (∀ c, b c ∈ G.lie) ∧
      RetainedNearbyCriticalConclusion hG S U V s B₅ CJ
        (fun b => retainedCriticalSolution d (fun c => b c.val))
        (fun b => retainedCriticalSolutionOne d (fun c => b c.val))

/-- The nearby critical chart at fixed constants on the common block scale. -/
def RetainedNearbyCriticalAtScale (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    max ρs (4 * (S.L : ℝ)) ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → RegularField S hG U α →
    (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox →
    (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * α ≤ a₅ →
    (S.L : ℝ)^2 * α ≤ c₄ →
    RetainedNearbyCriticalPairAt hG S U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ

/-- The torus Landau estimate of the plaquette-fields lemma with
the same block scale, separation and physical box coefficient. -/
def RetainedNearbyLandauAtScale (hG : G.LieInput) (L m₁ R₁ : ℕ)
    (ρs cBox Cpf c₅ B₂ : ℝ) : Prop :=
  ∀ (S : SeqDom), S.L = L → S.mM = m₁ →
    ρs ≤ ((S.R * S.L ^ m₁ : ℕ) : ℝ) →
    10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (U W : Cfg[S]) (α δ : ℝ), 0 < α → 0 ≤ δ →
    RegularField S hG U α → RegularField S hG W α →
    (20 * (S.L : ℝ) + 3 * R₁) * (S.L : ℝ)^m₁ * (S.L : ℝ)^3 * α ≤ cBox →
    InAxialGauge S .mean U W →
    (∀ c, ‖((layerData S W c * (layerData S U c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
    (((S.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * α + δ ≤ c₅ →
    RetainedLandauGaugeAt S hG Set.univ U W (Cpf * α + δ) B₂

/-- The nearby real critical configuration at the same two actual
solutions of the critical-configuration theorem. -/
def RetainedNearbyCriticalTheorem (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ),
    2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ 0 < ρs ∧ 0 < cBox ∧ 1 ≤ Cpf ∧
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    RetainedNearbyCriticalAtScale hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ

/-- The two torus charts and the physical box gauge use a single block
exponent and separation, with all constants chosen before the domain. -/
def RetainedNearbyCommonCharts (hG : G.LieInput) (L : ℕ) : Prop :=
  ∃ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ c₅ B₂ : ℝ),
    2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ 0 < ρs ∧ 0 < cBox ∧ 1 ≤ Cpf ∧
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    0 < c₅ ∧ 0 ≤ B₂ ∧ RetainedBoxGaugeTheorem hG L m₁ R₁ ∧
    RetainedNearbyLandauAtScale hG L m₁ R₁ ρs cBox Cpf c₅ B₂ ∧
    RetainedNearbyCriticalAtScale hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ
/-- The common charts with a supplied lower bound on the block exponent. -/
def RetainedNearbyCommonChartsAtLeast (hG : G.LieInput) (L mMin : ℕ) : Prop :=
  ∃ (m₁ R₁ : ℕ) (ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ c₅ B₂ : ℝ),
    mMin ≤ m₁ ∧ 2 ≤ m₁ ∧ 21 * L ≤ R₁ ∧ 0 < ρs ∧ 0 < cBox ∧ 1 ≤ Cpf ∧
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < c₄ ∧ 0 < cb ∧ 0 ≤ CJ ∧
    0 < c₅ ∧ 0 ≤ B₂ ∧ RetainedBoxGaugeTheorem hG L m₁ R₁ ∧
    RetainedNearbyLandauAtScale hG L m₁ R₁ ρs cBox Cpf c₅ B₂ ∧
    RetainedNearbyCriticalAtScale hG L m₁ R₁ ρs cBox Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ

end

end CoreLean.RetainedVariational