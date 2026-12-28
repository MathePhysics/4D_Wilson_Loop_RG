module

public import CoreLean.RetainedDivergenceFixedPointStatement
public import CoreLean.RetainedVariationalProblem
public import CoreLean.RetainedRealPreimageStatement

@[expose] public section

/-! The two physical critical configurations. The lifts, the solution data, and the reconstructions are formed on a
Dirichlet domain `Ω_D`, by default the torus; the conclusion `RetainedCriticalConfigurationsConclusion` and the minimum of
the slice are stated on the whole torus. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Ω" => (Set.univ : Set Torus)
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "𝑅𝑑[" hG ", " U "]" => ((RsD S hG (fun _ => True)
  (fun W : Matˣ => LogM (W : Mat)) U 1 (S.ef ⁻¹' Ω)) ∘ₗ Ds1L (aC S) U)

/-- The two lifts in the physical reconstruction, with the layer-data input. -/
def retainedCriticalLiftZero {ΩD : Set Torus} (hG : G.LieInput) (U : Cfg) : Rows[ΩD] →ₗ[ℂ] Forms :=
  dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD

def retainedCriticalLiftOne {ΩD : Set Torus} (hG : G.LieInput) (U : Cfg) : Rows[ΩD] →ₗ[ℂ] Forms :=
  dirichletH1 hG ΩD U (current (aC S) hG U) ∘ₗ retainedLayerExtendL ΩD

/-- The two fixed points at the reference pair, together with the physical
linearising transform on their common convergence ball. -/
structure RetainedCriticalSolutionData (hG : G.LieInput) (U : Cfg)
    (α₀ a₄ B_H C₆ : ℝ) (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) where
  B : ℝ
  θ : ℝ
  c₄ : ℝ
  κ : ℝ
  κ' : ℝ
  D : Forms → Rows[ΩD]
  F₀ : Lie[hG] → Forms
  F₁ : Lie[hG] → Forms
  source_small : α₀ ≤ a₄ / C₆
  argument_small : 2 * a₄ < retainedLinearisingRadius S.L c₄ κ κ' B
  linearising : RetainedLinearisingPairAt ΩD U
    (retainedLinearisingHpi hG ΩD U (current (aC S) hG U)) B θ c₄ κ κ' D
  base_linearising : RetainedLinearisingAt hG ΩD U 0 (current (aC S) hG U)
    (retainedLinearisingRadius S.L c₄ κ κ' B) θ
    ((1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)) D
  lift_bound : ∀ b : Rows[ΩD], (∀ c, b c ∈ G.lieC) →
    let nb := B_H * retainedLinearisingLayerNorm ΩD (fun _ => 1) b
    landauFieldNorm U (fun _ => 1) (retainedCriticalLiftZero hG U b) ≤ nb ∧
    landauFieldNorm U (fun _ => 1) (retainedCriticalLiftOne hG U b) ≤ nb
  fixed : ∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
    let J := current (aC S) hG U
    RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A) ∧
    RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapOne hG ΩD U J D A) (F₁ A)

section Solutions

variable {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The actual second-operator reconstruction, denoted by H in the text. -/
def retainedCriticalSolution (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ ΩD) (b : Rows[ΩD]) : Forms :=
  retainedDivergenceFixedSolution hG ΩD U (current (aC S) hG U)
    d.D d.F₀ (retainedCriticalLiftZero hG U) b

/-- The actual fluctuation reconstruction, denoted by H₁ in the text. -/
def retainedCriticalSolutionOne (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ ΩD) (b : Rows[ΩD]) : Forms :=
  retainedDivergenceFixedSolution hG ΩD U (current (aC S) hG U)
    d.D d.F₁ (retainedCriticalLiftOne hG U) b

end Solutions

/-- The center of the first fixed-point slice before applying the
linearising transformation. -/
def retainedCriticalSliceCentre {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ} {ΩD : Set Torus}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ ΩD) (b : Rows[ΩD]) : Forms :=
  let B := retainedCriticalLiftOne hG U b
  d.F₁ (retainedLieProjection hG B) + B

/-- The real part of the physical action pulled back by the same
linearising transformation used in both reconstructions. -/
def retainedCriticalSliceAction {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ} {ΩD : Set Torus}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆ ΩD) (A : Forms) : ℝ :=
  let T := A - retainedLinearisingHpi hG ΩD U (current (aC S) hG U) (d.D A)
  (action (AverageHolo.moveC U (aC S • T))).re

/-- The real fixed-data Landau slice inside the first convergence ball. -/
def retainedCriticalSlice (hG : G.LieInput) (U : Cfg) (a₄ : ℝ) (b : Rows) : Set Forms :=
  {A | (∀ i x, A i x ∈ G.lie) ∧ retainedLinearisingAverage Ω U A = b ∧
    𝑅𝑑[hG, U] A = 0 ∧
    landauFieldNorm U (fun _ => 1) (A - retainedCriticalLiftOne hG U b) ≤ a₄}

/-- The first fixed point is the strict minimum of the physical action
on its real Landau slice. Its inputs are the two actual fixed maps and
the physical linearising transformation at the reference pair. -/
def RetainedCriticalSliceMinimumAt {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) : Prop :=
  ∀ b : Rows, (∀ c, b c ∈ G.lie) →
    B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄ →
    let K := retainedCriticalSlice hG U a₄ b
    let B := retainedCriticalSliceCentre d b
    B ∈ K ∧ ∀ A ∈ K, A ≠ B → retainedCriticalSliceAction d B < retainedCriticalSliceAction d A

/-- The three physical conclusions for the actual solutions selected by
the two preceding fixed-point equations. -/
def RetainedCriticalConfigurationsConclusion {hG : G.LieInput} {U : Cfg}
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (a₅ B₅ : ℝ) : Prop :=
    let J := current (aC S) hG U
    let X := retainedLinearisingConstraint Ω U
    let n := landauFieldNorm U (fun _ => 1)
    let nb := retainedLinearisingLayerNorm Ω (fun _ => 1)
    let n₃ := landauValueNorm (fun _ => 1) (-3)
    let move := fun A : Forms => AverageHolo.moveC U (fun i x => aC S • A i x)
    (∀ b : Rows, (∀ c, b c ∈ G.lie) → nb b ≤ a₅ →
      let A := retainedCriticalSolution d b
      A = retainedCriticalSolutionOne d b ∧ (∀ i x, A i x ∈ G.lie) ∧
      𝑅𝑑[hG, U] A = 0 ∧ X A = b ∧ CriticalField S hG (move A) ∧
      n A + n₃ (Ds2 (aC S) U (D1 (aC S) U A)) + n₃ (fun i => Lap (aC S) U (A i)) ≤
        B₅ * (α₀ + nb b)) ∧
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑅𝑑[hG, U] A = 0 → n A ≤ a₅ →
      CriticalField S hG (move A) → A = retainedCriticalSolution d (X A)) ∧
    (CriticalField S hG U →
      retainedFluctuationCovariance hG Ω U J J = 0 ∧
      retainedSecondProjectedGreen hG Ω U J J = 0 ∧ retainedCriticalSolution d 0 = 0)

/-- The three physical conclusions at a regular reference field. -/
def RetainedCriticalConfigurationsAt (hG : G.LieInput) (U : Cfg)
    (α₀ a₄ B_H C₆ a₅ B₅ : ℝ) : Prop :=
  ∃ d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆,
    RetainedCriticalConfigurationsConclusion d a₅ B₅

/-- The uniform statement, using the geometry of the wide-torus
Landau operator theorem and its standing walk-size inequality. -/
def RetainedCriticalConfigurationsTheorem (hG : G.LieInput) (L M₁ R₁ : ℕ) (ϱb : ℝ) : Prop :=
  ∃ a₄ B_H C₆ a₅ B₅ : ℝ,
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧
    ∀ (S : SeqDom), S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      RegularField S hG U α₀ → S.toDomSeq.RegWide G S.mM U α₀ Set.univ true →
      (((S.L ^ S.mM : ℕ) : ℝ) + 1) * α₀ ≤ a₅ →
      RetainedCriticalConfigurationsAt hG U α₀ a₄ B_H C₆ a₅ B₅

end

end CoreLean.WalkLocal
