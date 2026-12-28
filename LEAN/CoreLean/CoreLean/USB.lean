module

public import CoreLean.UnitFormLocal

@[expose] public section

/-! # `lem:unit-second-entry`: the operators of the first renormalisation step on the walk sequence and the old sequence

The walk sequence `T = walkSeq S n m_w` is the old sequence with the block size `M_w` in place of `M`; the operators
of the step (`G₁`, `H₁`, `Δ^{(2)}`, `H_π`, ...) do not depend on the block size, and they agree at `T` and at the old
sequence by definition. The agreement of the composite operators is checked here level by level, from the agreement
of the leaves (`C2`, `GsD`, `DeltaAD`, the Dirichlet gauge function and the transposed gauge projection), so that each
check unfolds one definition only.
* `bridge_Gpi`, `bridge_Hpi`, `bridge_HpiT`, `bridge_Delta2`, `bridge_Delta2pi`, `bridge_G1Op`, `bridge_G1`,
  `bridge_H1`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

variable {S : SeqDom} {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "O" => oldSeq S n

variable (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
  (J : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
  (ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))

/-- The data of the step at `T`. -/
abbrev dT : Data T N := ⟨fun _ => True, logM, U, J, 1, SeqDom.ef T ⁻¹' ΩD⟩
/-- The data of the step at the old sequence. -/
abbrev dO : Data O N := ⟨fun _ => True, logM, U, J, 1, SeqDom.ef O ⁻¹' ΩD⟩

theorem bridge_gauge : dirichletGaugeFunction T hG (dT mw hmw hC U J ΩD) = dirichletGaugeFunction O hG (dO mw hmw hC U J ΩD) :=
  rfl

theorem bridge_DeltaAD : DeltaAD T hG (fun _ => True) logM U 1 (SeqDom.ef T ⁻¹' ΩD) (aC_ne T) =
    DeltaAD O hG (fun _ => True) logM U 1 (SeqDom.ef O ⁻¹' ΩD) (aC_ne O) := rfl

theorem bridge_Pcal : dirichletPcal (S := T) hG (dT mw hmw hC U J ΩD) = dirichletPcal (S := O) hG (dO mw hmw hC U J ΩD) := rfl

theorem bridge_PcalT : dirichletPcalT (S := T) hG (dT mw hmw hC U J ΩD) = dirichletPcalT (S := O) hG (dO mw hmw hC U J ΩD) :=
  rfl

theorem bridge_DeltaPi : dirichletDeltaPi T hG (dT mw hmw hC U J ΩD) = dirichletDeltaPi O hG (dO mw hmw hC U J ΩD) := rfl

theorem bridge_Gpi : dirichletGpi T hG (dT mw hmw hC U J ΩD) = dirichletGpi O hG (dO mw hmw hC U J ΩD) := by
  unfold dirichletGpi
  rw [bridge_DeltaPi]
  rfl


theorem bridge_Qs : QseqStar T (fun _ => True) logM U = QseqStar O (fun _ => True) logM U := rfl

theorem bridge_rLI (F : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) :
    retainedLayerInverseL (S := T) hG ΩD U F = retainedLayerInverseL (S := O) hG ΩD U F := rfl

theorem bridge_Hpi : dirichletHpi (S := T) hG ΩD U J = dirichletHpi (S := O) hG ΩD U J := by
  let fT := fun F : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) =>
    F ∘ₗ QseqStar T (fun _ => True) logM U ∘ₗ retainedLayerInverseL (S := T) hG ΩD U F
  let fO := fun F : Module.End ℂ (Form1 N (SequenceAverages.N0 O)) =>
    F ∘ₗ QseqStar O (fun _ => True) logM U ∘ₗ retainedLayerInverseL (S := O) hG ΩD U F
  have hf : fT = fO := rfl
  have h2 : fT (dirichletGpi T hG (dT mw hmw hC U J ΩD)) = fT (dirichletGpi O hG (dO mw hmw hC U J ΩD)) :=
    congrArg fT (bridge_Gpi hG mw hmw hC U J ΩD)
  have h3 : fT (dirichletGpi O hG (dO mw hmw hC U J ΩD)) = fO (dirichletGpi O hG (dO mw hmw hC U J ΩD)) :=
    congrFun hf _
  exact h2.trans h3

theorem bridge_HpiT : dirichletHpiTransposeCurrent (S := T) hG ΩD U J =
    dirichletHpiTransposeCurrent (S := O) hG ΩD U J := by
  unfold dirichletHpiTransposeCurrent
  rw [bridge_Hpi]
  rfl

theorem bridge_Delta2 : dirichletDelta2 (S := T) hG ΩD U J = dirichletDelta2 (S := O) hG ΩD U J := by
  unfold dirichletDelta2
  rw [bridge_HpiT]
  rfl

theorem bridge_Delta2pi : dirichletDelta2pi (S := T) hG ΩD U J = dirichletDelta2pi (S := O) hG ΩD U J := by
  unfold dirichletDelta2pi
  rw [bridge_Delta2]
  rfl

theorem bridge_G1Op : dirichletG1Operator (S := T) hG ΩD U J = dirichletG1Operator (S := O) hG ΩD U J := by
  unfold dirichletG1Operator
  rw [bridge_Delta2pi]
  rfl

theorem bridge_G1 : dirichletG1 (S := T) hG ΩD U J = dirichletG1 (S := O) hG ΩD U J := by
  unfold dirichletG1
  rw [bridge_G1Op]
  rfl

theorem bridge_H1 : dirichletH1 (S := T) hG ΩD U J = dirichletH1 (S := O) hG ΩD U J := by
  unfold dirichletH1
  rw [bridge_G1]
  rfl

end WalkFamilies
end CoreLean

end
