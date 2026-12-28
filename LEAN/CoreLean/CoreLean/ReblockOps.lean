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
  `gammaOp_reblock`, `firstOp_reblock`, `g1Operator_reblock`, `unitForm_reblock`. The operators are taken on a Dirichlet
  domain `Ω_D`, by default the torus. -/

namespace CoreLean.RetainedUnit

open CoreLean Lattices CoreLean.WalkLocal CoreLean.RetainedVariational CoreLean.RetainedUnit SequenceAverages SFBounds PairConcrete MultiscaleAverages
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
theorem hpi_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) :
    dirichletHpi (S := oldSeq (reblockOf S m₁ hm) n) hG ΩD U J = dirichletHpi (S := oldSeq S n) hG ΩD U J := by
  have e1 : dirichletGpi (oldSeq (reblockOf S m₁ hm) n) hG ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, J, 1, SeqDom.ef _ ⁻¹' ΩD⟩ =
    dirichletGpi (oldSeq S n) hG ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, J, 1, SeqDom.ef _ ⁻¹' ΩD⟩ := rfl
  unfold dirichletHpi
  dsimp only
  rw [e1]
  rfl

theorem delta2_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) :
    dirichletDelta2 (S := oldSeq (reblockOf S m₁ hm) n) hG ΩD U J = dirichletDelta2 (S := oldSeq S n) hG ΩD U J := by
  unfold dirichletDelta2 dirichletHpiTransposeCurrent
  rw [hpi_reblock hG S n m₁ hm U J ΩD]
  rfl

theorem current_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U = current (aC (oldSeq S n)) hG U := rfl

theorem g1_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) :
    dirichletG1 (S := oldSeq (reblockOf S m₁ hm) n) hG ΩD U J = dirichletG1 (S := oldSeq S n) hG ΩD U J := by
  unfold dirichletG1 dirichletG1Operator dirichletDelta2pi
  dsimp only
  rw [delta2_reblock hG S n m₁ hm U J ΩD]
  rfl

theorem h1_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) :
    dirichletH1 (S := oldSeq (reblockOf S m₁ hm) n) hG ΩD U J = dirichletH1 (S := oldSeq S n) hG ΩD U J := by
  unfold dirichletH1
  dsimp only
  rw [g1_reblock hG S n m₁ hm U J ΩD]
  rfl

theorem liftOne_reblock (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) (ΩD := Ω) hG U = retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U := by
  unfold retainedCriticalLiftOne
  show dirichletH1 (S := oldSeq (reblockOf S m₁ hm) n) hG Ω U (current (aC (oldSeq S n)) hG U) ∘ₗ
      retainedLayerExtendL (S := oldSeq (reblockOf S m₁ hm) n) Ω = _
  exact congrArg (fun H => H ∘ₗ retainedLayerExtendL (S := oldSeq S n) Ω)
    (h1_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) Ω)

theorem gammaOp_reblock (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    GammaOp (S := oldSeq (reblockOf S m₁ hm) n) hG Ω U = GammaOp (S := oldSeq S n) hG Ω U := by
  unfold GammaOp dirichletDelta2pi
  dsimp only
  show _ - _ - dirichletPcalT (S := oldSeq (reblockOf S m₁ hm) n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Ω⟩ ∘ₗ
      dirichletDelta2 (S := oldSeq (reblockOf S m₁ hm) n) hG Ω U (current (aC (oldSeq S n)) hG U) ∘ₗ
      dirichletPcal (S := oldSeq (reblockOf S m₁ hm) n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Ω⟩ = _
  have e := delta2_reblock hG S n m₁ hm U (current (aC (oldSeq S n)) hG U) Ω
  exact congrArg (fun D => hessLin (aC (oldSeq S n)) hG (aC_ne _) U -
        dirichletDeltaPi (oldSeq S n) hG (retainedFunctionalData Ω U (current (aC (oldSeq S n)) hG U)) -
      dirichletPcalT (S := oldSeq S n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Ω⟩ ∘ₗ D ∘ₗ dirichletPcal (S := oldSeq S n) hG
      ⟨fun _ => True, fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ), U, current (aC (oldSeq S n)) hG U, 1,
        SeqDom.ef _ ⁻¹' Ω⟩) e

theorem firstOp_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) :
    firstOp hG (reblockOf S m₁ hm) n ΩD U J = firstOp hG S n ΩD U J := by
  unfold firstOp
  exact congrArg (fun F => retainedLayerInverseL (S := oldSeq S n) hG ΩD U F -
    ConcretePairing.mulW (fun c : SequenceIndex.LBond (oldSeq S n) => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹))
    (g1_reblock hG S n m₁ hm U J ΩD)

theorem g1Operator_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))
    (ΩD : Set (Tor (ellT S.L S.mT)) := Set.univ) :
    dirichletG1Operator (S := oldSeq (reblockOf S m₁ hm) n) hG ΩD U J =
      dirichletG1Operator (S := oldSeq S n) hG ΩD U J := by
  unfold dirichletG1Operator dirichletDelta2pi
  dsimp only
  rw [delta2_reblock hG S n m₁ hm U J ΩD]
  rfl

/-- **`eq:unit-form` does not depend on the block size.** -/
theorem unitForm_reblock (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) (ΩD : Set (Tor (ellT S.L S.mT))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    unitForm hG (reblockOf S m₁ hm) n ΩD U J σ B = unitForm hG S n ΩD U J σ B := by
  have e₁ := congrArg (fun F => SequenceIndex.pairLB (oldSeq S n) N (embB S n B) (F (embB S n B)))
    (firstOp_reblock hG S n m₁ hm U J ΩD)
  have e₂ := congrArg (fun F => ConcretePairing.pairForm1 (aC (oldSeq S n))
    (F (embB S n (σ.hmap fun c => σ.Ct2 B c))) J) (h1_reblock hG S n m₁ hm U J ΩD)
  unfold unitForm
  exact congrArg₂ (· + ·) (congrArg₂ (fun a b => a - 2 * b) e₁ e₂) rfl

end CoreLean.RetainedUnit
