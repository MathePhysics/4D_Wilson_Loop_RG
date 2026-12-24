module

public import CoreLean.RetainedLinearisingStatement
public import CoreLean.RetainedLinearisingOperators

@[expose] public section

/-! The real-preimage lemma for the actual retained linearising transformation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)

/-- A real image under the physical transformation has a real preimage.
The real remainder assumption applies on the image of the linearising ball,
where the fixed-point equation evaluates the remainder. -/
def RetainedRealPreimageAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (a₃ δ₂ C₅ : ℝ) (D : Forms → Rows[ΩD]) : Prop :=
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  let H := retainedLinearisingHpi hG ΩD V J
  let T := fun A : Forms => A - H (D A)
  let C := retainedConstraintRemainder ΩD V
  let Rd := RsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V 1
    (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V
  let B := {A : Forms | (∀ i x, A i x ∈ G.lieC) ∧ landauValueNorm (fun _ => 1) (-1) A ≤ a₃}
  RetainedLinearisingAt hG ΩD U X J a₃ δ₂ C₅ D →
  (∀ ν : Rows[ΩD], (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie) →
  (∀ A ∈ T '' B, (∀ i x, A i x ∈ G.lie) → ∀ c, C A c ∈ G.lie) →
  ∀ (A A' : Forms), (∀ i x, A i x ∈ G.lie) → A' ∈ B → T A' = A →
    (∀ i x, A' i x ∈ G.lie) ∧
    retainedLinearisingAverage ΩD V A' = retainedLinearisingConstraint ΩD V A ∧
    (Rd A = 0 → Rd ∘ₗ H = 0 → Rd A' = 0)

end

end CoreLean.WalkLocal
