module

public import CoreLean.RetainedFunctionalStatement
public import CoreLean.PotentialOrders

@[expose] public section

/-! The two physical potentials and their trace gradients on the complex Lie ball. -/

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
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Project an ambient form onto its fine complex Lie part. -/
def retainedLieProjection (hG : G.LieInput) : Forms →L[ℂ] Lie[hG] :=
  ((piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S)))).codRestrict (Lie[hG])
    (QLieC.piF1_mem hG Set.univ)).toContinuousLinearMap

/-- The value at each fine bond of the gradient representing the
derivative on complex Lie-valued directions. -/
def retainedPotentialGradient (hG : G.LieInput) (f : Lie[hG] → ℂ) (A : Lie[hG]) : Forms :=
  fun i x => gradRep (aC S) hG i x ((fderiv ℂ f A).comp (retainedLieProjection hG))

/-- The Taylor coefficients of orders zero, one and two vanish. -/
def RetainedPotentialCubic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ) : Prop :=
  f 0 = 0 ∧ fderiv ℂ f 0 = 0 ∧ fderiv ℂ (fderiv ℂ f) 0 = 0

/-- Holomorphy and the stated Taylor orders of a potential and its physical gradient. -/
def RetainedPotentialProperties (hG : G.LieInput) (a₃ : ℝ) (f : Lie[hG] → ℂ) : Prop :=
  let ball := {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) < a₃}
  let Nf := retainedPotentialGradient hG f
  AnalyticOnNhd ℂ f ball ∧ AnalyticOnNhd ℂ Nf ball ∧
  RetainedPotentialCubic f ∧ Nf 0 = 0 ∧ fderiv ℂ Nf 0 = 0 ∧
    ∀ A ∈ ball, ∀ B : Lie[hG],
      HasDerivAt (fun z : ℂ => f (A + z • B)) (pairForm1 (aC S) (B : Forms) (Nf A)) 0

/-- Both physical potentials of a regular retained pair have the cubic
Taylor order, and both of their gradients have the quadratic order. -/
def RetainedPotentialsAt (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (a₃ : ℝ) (D : Forms → Rows[ΩD]) : Prop :=
  let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
  RetainedPotentialProperties hG a₃ (fun A : Lie[hG] => retainedPotential hG ΩD V J D A.val) ∧
    RetainedPotentialProperties hG a₃ (fun A : Lie[hG] => retainedPotentialPi hG ΩD V J D A.val)

end

end CoreLean.WalkLocal
