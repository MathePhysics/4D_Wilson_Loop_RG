module

public import CoreLean.RAF34
public import CoreLean.RetainedUnitForm

@[expose] public section

/-! # The operators of the old sequence do not depend on the block size

`prop:action-fluctuation` applies `thm:critical` to the old sequence regarded with the block size `M₁`
(`oldSeq (reblockOf S m₁ hm) n`, RAF34), and `def:unit-form` takes the operators `G₁`, `H₁` of the old sequence
(`oldSeq S n`). The two sequences have the same domains; the operators `H_π`, `Δ^{(2)}`, `G₁`, `H₁`, the current, the
lift `H₁` on the bonds of the layers, `Γ = Δ(𝐔) − Δ'_π − Δ^{(2)}_π`, and `(QG₁Q^*)^{-1} − 𝖺` are the same
(`eq:fluctuation-weight` uses both).
* `hpi_reblock`, `delta2_reblock`, `current_reblock`, `g1_reblock`, `h1_reblock`, `liftOne_reblock`,
  `gammaOp_reblock`, `firstOp_reblock`, `g1Operator_reblock`. -/

namespace CoreLean.RetainedUnit

open CoreLean Lattices CoreLean.WalkLocal CoreLean.RetainedVariational CoreLean.RetainedUnit SequenceAverages SFBounds PairConcrete
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
theorem hpi_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    dirichletHpi (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J = dirichletHpi (S := oldSeq S n) hG Set.univ U J := by
  have e1 : dirichletGpi (oldSeq (reblockOf S m₁ hm) n) hG ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, J, 1, SeqDom.ef _ ⁻¹' Set.univ⟩ =
    dirichletGpi (oldSeq S n) hG ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, J, 1, SeqDom.ef _ ⁻¹' Set.univ⟩ := rfl
  unfold dirichletHpi
  dsimp only
  rw [e1]
  rfl

theorem delta2_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    dirichletDelta2 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J = dirichletDelta2 (S := oldSeq S n) hG Set.univ U J := by
  unfold dirichletDelta2 dirichletHpiTransposeCurrent
  rw [hpi_reblock hG S n m₁ hm U J]
  rfl

theorem current_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U = current (aC (oldSeq S n)) hG U := rfl

theorem g1_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    dirichletG1 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J = dirichletG1 (S := oldSeq S n) hG Set.univ U J := by
  unfold dirichletG1 dirichletG1Operator dirichletDelta2pi
  dsimp only
  rw [delta2_reblock hG S n m₁ hm U J]
  rfl

theorem h1_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    dirichletH1 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J = dirichletH1 (S := oldSeq S n) hG Set.univ U J := by
  unfold dirichletH1
  dsimp only
  rw [g1_reblock hG S n m₁ hm U J]
  rfl

theorem liftOne_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) hG U = retainedCriticalLiftOne (S := oldSeq S n) hG U := by
  unfold retainedCriticalLiftOne
  show dirichletH1 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U (current (aC (oldSeq S n)) hG U) ∘ₗ
      retainedLayerExtendL (S := oldSeq (reblockOf S m₁ hm) n) Set.univ = _
  exact congrArg (fun H => H ∘ₗ retainedLayerExtendL (S := oldSeq S n) Set.univ)
    (h1_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U))

theorem gammaOp_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    GammaOp (S := oldSeq (reblockOf S m₁ hm) n) hG U = GammaOp (S := oldSeq S n) hG U := by
  unfold GammaOp dirichletDelta2pi
  dsimp only
  show _ - _ - dirichletPcalT (S := oldSeq (reblockOf S m₁ hm) n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Set.univ⟩ ∘ₗ
      dirichletDelta2 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U (current (aC (oldSeq S n)) hG U) ∘ₗ
      dirichletPcal (S := oldSeq (reblockOf S m₁ hm) n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Set.univ⟩ = _
  have e := delta2_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U)
  exact congrArg (fun D => hessLin (aC (oldSeq S n)) hG (aC_ne _) U -
        dirichletDeltaPi (oldSeq S n) hG (retainedFunctionalData Set.univ U (current (aC (oldSeq S n)) hG U)) -
      dirichletPcalT (S := oldSeq S n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Set.univ⟩ ∘ₗ D ∘ₗ dirichletPcal (S := oldSeq S n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Set.univ⟩) e

theorem firstOp_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    firstOp hG (reblockOf S m₁ hm) n Set.univ U J = firstOp hG S n Set.univ U J := by
  unfold firstOp
  exact congrArg (fun F => retainedLayerInverseL (S := oldSeq S n) hG Set.univ U F -
    ConcretePairing.mulW (fun c : SequenceIndex.LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹))
    (g1_reblock hG S n m₁ hm U J)

theorem g1Operator_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) :
    dirichletG1Operator (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U J =
      dirichletG1Operator (S := oldSeq S n) hG Set.univ U J := by
  unfold dirichletG1Operator dirichletDelta2pi
  dsimp only
  rw [delta2_reblock hG S n m₁ hm U J]
  rfl

end CoreLean.RetainedUnit
