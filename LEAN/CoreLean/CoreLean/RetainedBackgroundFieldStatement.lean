module

public import CoreLean.RetainedCriticalRegularConstraint
public import CoreLean.RetainedNearbyCriticalUniformStatement
public import CoreLean.RetainedMinimiserRegularStatement
public import CoreLean.HolderNorm
public import CoreLean.RetainedBasePairSetting

@[expose] public section

/-! The physical background field and its single-bond response. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal RelativeAverage
  PairConcrete LatticePaths MultiscaleAverages BlockPaths BlockFormDirichlet SmallFieldBlocks
  SFBounds Transports RetainedAxialRepresentative
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Ω" => (Set.univ : Set Torus)

/-- The prescribed layer data after the actual exponential move. -/
def retainedBackgroundMovedData (V₀ : LBond S → Matˣ) (B : Rows) : LBond S → Matˣ :=
  fun c => expU (Complex.I • B c) * V₀ c

/-- The manuscript's principal logarithm of the endpoint-normalised
moved data. -/
def retainedBackgroundConstraint (V₀ : LBond S → Matˣ) (B : Rows) : Rows :=
  principalConstraintField S (retainedBackgroundMovedData V₀ B) V₀

/-- The slit-plane conditions on the data quotient and on every
transport quotient read by its two endpoint factors. -/
def RetainedBackgroundConstraintDomain (V₀ V : LBond S → Matˣ) : Prop :=
  RetainedNearbyConstraintDefined S V V₀ ∧
  ∀ (c : LBond S) n, c.scale = n + 1 → ∀ y : Torus,
    (y = c.val.2.1 ∨ y = S.bend c.scale c.val.2.1 c.val.2.2) →
    y ∉ S.Ω (n + 1) →
    let p := up (hS S) S.mT S.k n (crd S (n + 1) y)
    ∀ x : Pts (hS S), spectrum ℂ
      ((trans (layerConfig S V n) p (hS S) x *
        (trans (layerConfig S V₀ n) p (hS S) x)⁻¹ : Matˣ) : Mat) ⊆ Complex.slitPlane

/-- The complete first clause at the specified data radius, including
the physical dependency on the rows read by the constraint. -/
def RetainedBackgroundConstraintAt (V₀ : LBond S → Matˣ) (r Ccf : ℝ) : Prop :=
  retainedBackgroundConstraint V₀ 0 = 0 ∧
  (∀ B : Rows, ‖B‖ ≤ r →
    RetainedBackgroundConstraintDomain V₀ (retainedBackgroundMovedData V₀ B) ∧
    AnalyticAt ℂ (retainedBackgroundConstraint V₀) B ∧
    ∀ c : LBond S, c.ac * ‖retainedBackgroundConstraint V₀ B c‖ ≤ Ccf * ‖B‖) ∧
  ∀ (B B' : Rows) (c : LBond S), (∀ b, criticalRegularConstraintUses S c b → B b = B' b) →
    retainedBackgroundConstraint V₀ B c = retainedBackgroundConstraint V₀ B' c

/-- The physical second solution at the actual moved-data constraint. -/
def retainedBackgroundSolution {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (V₀ : LBond S → Matˣ)
    (B : Rows) : Forms :=
  retainedCriticalSolution d (fun c => retainedBackgroundConstraint V₀ B c.val)

/-- The physical forward covariant gradient in the order of the
indices of the solution norm. -/
def retainedBackgroundGradient (U : Cfg) (K : Forms) (i : Fin 4 × Fin 4) (x : Fine) : Mat :=
  Dfw (aC S) U i.1 (K i.2) x

/-- The three parts of the single-bond derivative estimate. -/
def RetainedBackgroundDerivativeBounds (U : Cfg) (c : LBond S) (δ₂ βb B₆ B₆' b : ℝ)
    (K : Forms) : Prop :=
  ∀ y : Bp S,
    let j := S.toDomSeq.sc y.val
    let a := sp S.L S.k j
    let e := Real.exp (-δ₂ * S.dF y.val (crd S 0 c.val.2.1))
    (∀ x : Fine, bc S.toDomSeq x = y.val →
      a * ‖fun i => K i x‖ + a^2 * ‖fun i => retainedBackgroundGradient U K i x‖ ≤ B₆ * e * b ∧
      a^3 * ‖fun i => Ds2 (aC S) U (D1 (aC S) U K) i x‖ +
        a^3 * ‖fun i => Lap (aC S) U (K i) x‖ ≤ B₆ * e * b) ∧
    ∀ ζ : Fine → ℝ, (∀ x, S.L ^ j ≤ Blocks.dinf y.val x → ζ x = 0) →
      ∀ β : ℝ, 0 ≤ β → β ≤ βb →
      a^(2 + β) * holderNorm S.L S.k U β
        (fun i x => (ζ x : ℂ) • retainedBackgroundGradient U K i x) ≤
      B₆' * (holderNorm S.L j (oneC : Cfg) β (fun (_ : Unit) x => (ζ x : ℂ) • (1 : Mat)) + ‖ζ‖) * e * b

/-- The four background-field conclusions for the two actual solutions at
the field and its current. -/
def RetainedBackgroundFieldAt {hG : G.LieInput} {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (V₀ : LBond S → Matˣ)
    (ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ) : Prop :=
  let φ := retainedBackgroundSolution d V₀
  RetainedBackgroundConstraintAt V₀ (C_d * ε) Ccf ∧ φ 0 = 0 ∧
  ∀ B : Rows, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ C_d * ε →
    let A := φ B
    let Z := AverageHolo.moveC U (aC S • A)
    let w := principalAdmissibleTransformation S .mean U Z
    let W := Z.gauge w
    let VB := retainedBackgroundMovedData V₀ B
    let n₃ := landauValueNorm (S := S) (fun _ => 1) (-3)
    AnalyticAt ℂ φ B ∧
    A = retainedCriticalSolutionOne d (fun c => retainedBackgroundConstraint V₀ B c.val) ∧
    InLandauGauge S hG Ω U A ∧
    landauFieldNorm U (fun _ => 1) A + n₃ (Ds2 (aC S) U (D1 (aC S) U A)) +
      n₃ (fun i => Lap (aC S) U (A i)) ≤ B₆ * ‖B‖ ∧
    (∀ x, AnalyticAt ℂ (fun D : Rows => (principalAdmissibleTransformation S .mean U
       (AverageHolo.moveC U (aC S • φ D)) x : Mat)) B) ∧
    (B = 0 → w = fun _ => 1) ∧ (∀ x, w x ∈ G.complexified) ∧
    InAxialGauge S .mean U W ∧ layerData S W = VB ∧
    ((∀ c, B c ∈ G.lie) → (∀ x, w x ∈ G.carrier) ∧
      RetainedGauge.Admissible S .mean U w ∧ RegularData S VB (C_d' * ε) ∧
      MinimalField S hG aV0 VB W ∧ CriticalField S hG W ∧
      ∀ W' : Cfg, W' ∈ DataFibre S G VB → RegularField S hG W' aV0 →
        CriticalField S hG W' → InAxialGauge S .mean U W' → W' = W) ∧
    (∀ c' : LBond S, ∀ ΔB : Rows, (∀ c, ΔB c ∈ G.lieC) → (∀ c ≠ c', ΔB c = 0) →
      RetainedBackgroundDerivativeBounds U c' δ₂ βb B₆ B₆' ‖ΔB‖ (fderiv ℂ φ B ΔB))

/-- The background-field theorem on the physical grid of the real
minimiser and the regularity corollary. -/
def RetainedBackgroundFieldTheorem (hG : G.LieInput) (L m₁ R₂ : ℕ)
    (aV0 aV1 B₃ Cpf a₄ B_H C₆ a₅ B₅ βd δMax : ℝ) : Prop :=
  ∃ C_d C_d' Ccf B₆ B₆' aV1' δ₂ : ℝ,
    1 ≤ C_d ∧ 1 + 4 * C_d ≤ C_d' ∧ 0 < Ccf ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    0 < aV1' ∧ aV1' ≤ aV1 ∧ 0 < δ₂ ∧ δ₂ ≤ δMax ∧ 1 ≤ R₂ ∧
    ∀ (S : SeqDom), S.L = L → (hm : m₁ ≤ S.mM) → S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM →
      27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ (V₀ : LBond S → Matˣ) (U : Config N (SequenceAverages.N0 S)) (ε : ℝ),
      0 ≤ ε → C_d' * ε ≤ aV1' → RegularData S V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      RegularField S hG U (B₃ * ε) → MinimalField S hG aV0 V₀ U → CriticalField S hG U →
      ∃ d : RetainedCriticalSolutionData (S := T) hG U (Cpf * B₃ * ε) a₄ B_H C₆,
        RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧
        RetainedBackgroundFieldAt d V₀ ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ ((1 + βd) / 2)

end

end CoreLean.RetainedVariational