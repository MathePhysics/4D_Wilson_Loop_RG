import CoreLean.Potentials
import CoreLean.RetainedRealPreimageStatement
import CoreLean.RetainedLandauOperatorsStatement

/-! The action and the two potentials in the retained linearising variable. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The physical data record for the supported pair operators. -/
abbrev retainedFunctionalData (ΩD : Set Torus) (V : Cfg) (J : Forms) : Data S N :=
  ⟨fun _ => True, LogU, V, J, 1, S.ef ⁻¹' ΩD⟩

/-- The physical Landau constraint on fine fields. -/
abbrev retainedFunctionalGauge (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) :
    Forms →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
  RsD S hG (fun _ => True) LogU V 1 (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V

/-- The potential defined with the physical Hessian. -/
def retainedPotential (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (A : Forms) : ℂ :=
  let H := retainedLinearisingHpi hG ΩD V J
  let D₃ := fun W => D W - retainedConstraintQuadratic ΩD V W W
  Vpot (aC S) hG V J H D D₃ (hessOp (aC S) hG V) A

/-- The potential defined with the Hessian minus the first gauge correction. -/
def retainedPotentialPi (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (A : Forms) : ℂ :=
  let H := retainedLinearisingHpi hG ΩD V J
  let D₃ := fun W => D W - retainedConstraintQuadratic ΩD V W W
  let Δπ := hessLin (aC S) hG (aC_ne S) V - dirichletDeltaPi S hG (retainedFunctionalData ΩD V J)
  Vpot (aC S) hG V J H D D₃ Δπ A

/-- The action identity and the two gauge-slice consequences of the
linearising substitution at a physical retained Landau pair. -/
def RetainedFunctionalAtBackground (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (a₃ : ℝ) (D : Forms → Rows[ΩD]) : Prop :=
  let H := retainedLinearisingHpi hG ΩD V J
  let K := retainedFunctionalGauge hG ΩD V
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Δ'π := dirichletDeltaPi S hG (retainedFunctionalData ΩD V J)
  let Δ₂ := dirichletDelta2 hG ΩD V J
  let Δ₂π := dirichletDelta2pi hG ΩD V J
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  (∀ A' : Forms, (∀ i x, A' i x ∈ G.lieC) → landauValueNorm (fun _ => 1) (-1) A' ≤ a₃ →
    let A := A' - H (D A')
    let diff := -B A' (Δ'π (H (D A'))) + (1 / 2 : ℂ) * B (H (D A')) (Δ'π (H (D A')))
    action (expMul (aC S) A V) + B A (J - current (aC S) hG V) =
      action V + B A' J + (1 / 2 : ℂ) * B A' ((Δ - Δ₂) A') + retainedPotential hG ΩD V J D A' ∧
    retainedPotential hG ΩD V J D A' - retainedPotentialPi hG ΩD V J D A' = diff ∧
    (J = current (aC S) hG V → K A' = 0 → K A = 0 ∧ diff = 0 ∧ B A' (Δ₂ A') = B A' (Δ₂π A'))) ∧
  ∀ A₁ A₂ : Forms, K A₁ = 0 → K A₂ = 0 →
    B A₁ (Δ'π A₂) = 0 ∧ B A₁ (Δ₂π A₂) = B A₁ (Δ₂ A₂)

/-- The action identities at the configuration of a regular retained pair. -/
def RetainedFunctionalAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (a₃ : ℝ) (D : Forms → Rows[ΩD]) : Prop :=
  RetainedFunctionalAtBackground hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J a₃ D

end

end CoreLean.WalkLocal
