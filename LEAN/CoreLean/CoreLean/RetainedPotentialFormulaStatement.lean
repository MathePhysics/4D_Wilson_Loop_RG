module

public import CoreLean.RetainedPotentialStatement

@[expose] public section

/-! The physical transposes and gradient formulas for the retained potentials. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet ConcretePairing CompressedInverse
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The transpose of the actual retained lift in the fine and layer
space-time trace pairings. -/
def retainedLinearisingHpiTranspose (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms) :
    Forms →ₗ[ℂ] Rows[ΩD] :=
  retainedLayerRestrictL ΩD ∘ₗ
    transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) (dirichletHpi hG ΩD V J)

/-- The ambient expression using the two actual derivative transposes. -/
def retainedPotentialGradientExpression (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (Δ : Module.End ℂ Forms) (A' : Forms) : Forms :=
  let H := retainedLinearisingHpi hG ΩD V J
  let Ht := retainedLinearisingHpiTranspose hG ΩD V J
  let A := A' - H (D A')
  let d := fderiv ℂ D A'
  let d₃ := fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A'
  N0 (aC S) hG V A - Δ (H (D A')) -
    retainedConstraintTranspose ΩD d.toLinearMap (Ht (N0 (aC S) hG V A + Δ A)) -
    retainedConstraintTranspose ΩD d₃.toLinearMap (Ht J)

/-- The physical gradient identities on the fine complex Lie space. -/
def RetainedPotentialGradientFormulas (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (A' : Lie[hG]) : Prop :=
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Δπ := Δ - dirichletDeltaPi S hG (retainedFunctionalData ΩD V J)
  let P := piF1 hG (Set.univ : Set (Site (SequenceAverages.N0 S)))
  retainedPotentialGradient hG (fun B : Lie[hG] => retainedPotential hG ΩD V J D B.val) A' =
      P (retainedPotentialGradientExpression hG ΩD V J D Δ A'.val) ∧
  retainedPotentialGradient hG (fun B : Lie[hG] => retainedPotentialPi hG ΩD V J D B.val) A' =
      P (retainedPotentialGradientExpression hG ΩD V J D Δπ A'.val)

/-- The Hessian identity for the physical minimiser, in the supported
fine space of the compressed Green inverse. -/
def RetainedPotentialHessianMinimiser (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms) : Prop :=
  let R := S.ef ⁻¹' ΩD
  let P := piF1 hG R
  let d := retainedFunctionalData ΩD V J
  let H := retainedLinearisingHpi hG ΩD V J
  let F := dirichletGpi S hG d
  let K := retainedFunctionalGauge hG ΩD V
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Δ'π := dirichletDeltaPi S hG d
  let Qs := QseqStar S (fun _ => True) LogU V
  ∀ ν : Rows[ΩD],
    let μ := retainedLayerInverseL hG ΩD V F (retainedLayerExtendL ΩD ν)
    P (Δ (H ν)) = P (Qs μ + Δ'π (H ν) - D0L (aC S) V (K (H ν)) -
      constraintOp S (fun _ => True) LogU V 1 (H ν))

end

end CoreLean.WalkLocal
