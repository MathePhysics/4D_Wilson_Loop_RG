module

public import CoreLean.RetainedVariationalRepresentative
public import CoreLean.RetainedLandauConstraintIdentity
public import CoreLean.RetainedLandauDivergenceStatement

@[expose] public section

/-! Nearby prescribed data for the actual critical solutions. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge LatticePaths
  PairConcrete WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows[" S "]" => (LBond S → Mat)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- The unweighted order-minus-one norm on all retained rows of the torus. -/
def nearbyCriticalLayerNorm (S : SeqDom) (b : Rows[S]) : ℝ :=
  sSup (Set.range fun c : LBond S => c.ac * ‖b c‖)

/-- The nearby-data conclusion at the two physical background solution maps
of the critical-configuration theorem. -/
def RetainedNearbyCriticalConclusion {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (U₀ : Cfg[S]) (V : LBond S → Matˣ) (s B₅ CJ : ℝ)
    (H H₁ : Rows[S] → Forms[S]) : Prop :=
  let b := constraintField S .mean V (layerData S U₀)
  let A := H b
  let W := AverageHolo.moveC U₀ (aC S • A)
  let u := principalAdmissibleTransformation S .mean U₀ W
  A = H₁ b ∧ (∀ μ x, A μ x ∈ G.lie) ∧
  landauFieldNorm U₀ (fun _ => 1) A +
    landauValueNorm (fun _ => 1) (-3) (Ds2 (aC S) U₀ (D1 (aC S) U₀ A)) ≤ B₅ * s ∧
  (∀ x, u x ∈ G.carrier) ∧ IsAdmissibleRepresentative S .mean U₀ W u ∧
  CriticalField S hG (W.gauge u) ∧ W.gauge u ∈ DataFibre S G V ∧
  RegularField S hG (W.gauge u) ((1 + CJ) * (1 + 10 * B₅) * s)

/-- The hypotheses and conclusion of `lem:nearby-critical` at a sequence
with the common block size and the fixed-point solutions at `(U₀, J(U₀))`. -/
def RetainedNearbyCriticalAt {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)
    (m₁ R₁ : ℕ) (ρs cBox Cpf a₅ c₄ B₅ cb CJ : ℝ)
    (U₀ : Cfg[S]) (V : LBond S → Matˣ) (H H₁ : Rows[S] → Forms[S]) (α₀ : ℝ) : Prop :=
  let M₁ := S.L ^ m₁
  let b := constraintField S .mean V (layerData S U₀)
  let s := Cpf * α₀ + nearbyCriticalLayerNorm S b
  S.mM = m₁ → max ρs (4 * (S.L : ℝ)) ≤ (S.R * M₁ : ℕ) →
  0 ≤ α₀ → RegularField S hG U₀ α₀ →
  (20 * (S.L : ℝ) + 3 * R₁) * M₁ * (S.L : ℝ)^3 * α₀ ≤ cBox →
  ((M₁ : ℝ) + 1) * Cpf * α₀ ≤ a₅ → (S.L : ℝ)^2 * α₀ ≤ c₄ →
  (∀ c, V c ∈ G.carrier) →
  (∀ c, expU (LogM (constraintDataQuotient S V (layerData S U₀) c : Mat)) =
    constraintDataQuotient S V (layerData S U₀) c) →
  (∀ c, b c ∈ G.lie) → nearbyCriticalLayerNorm S b ≤ a₅ →
  (S.L : ℝ) * B₅ * s < c₄ → (1 + 10 * B₅) * s ≤ cb →
  512 * (B₅ + Real.sqrt N * Cpf) * s ≤ 1 →
  RetainedNearbyCriticalConclusion hG S U₀ V s B₅ CJ H H₁

end

end CoreLean.RetainedVariational
