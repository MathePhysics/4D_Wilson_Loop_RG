import CoreLean.RetainedFluctuationPropagatorGauge
import CoreLean.RetainedLandauOperatorsHessian

/-! Clause (ii) at the current of the configuration. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
-- Instantiate the two Landau directions with the actual current and coarse cone data.
/-- The complete retained fluctuation gauge and projection identities
for the physical current at the wide, logarithmically admissible background. -/
theorem retainedFluctuation_gauge_identities_at_current {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hJ : J = current (aC S) hG V)
    (hV : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hGood : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (hπ : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
        dirichletDeltaPi S hG (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N))))
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V (dirichletG1 hG ΩD V J) (ΩD := ΩD)))) :
    let D := retainedFluctuationD hG ΩD V
    let Ds := retainedFluctuationDs hG ΩD V
    let Q := retainedFluctuationQ hG ΩD V
    let F := dirichletG1 hG ΩD V J
    let Gp₀ := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let P := retainedFluctuationProjection hG ΩD V J
    let C := retainedFluctuationCovariance hG ΩD V J
    let Pt := transpose (pairForm1 (aC S)) (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) P
    R ∘ₗ Ds ∘ₗ F = R ∘ₗ Gp₀ ∘ₗ Ds ∧ F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R ∧
    R ∘ₗ Ds ∘ₗ F ∘ₗ D ∘ₗ R = R ∧ Q ∘ₗ P = 0 ∧ R ∘ₗ Ds ∘ₗ P = 0 ∧
    P ∘ₗ P = P ∧
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → Q A = 0 → R (Ds A) = 0 → P A = A) ∧
    C = P ∘ₗ F ∧ C = F ∘ₗ Pt := by
  intro D Ds Q F Gp₀ R P C Pt
  have hLandau := retained_landau_green_directions hG ΩD V J hJ hV hWide hW
    hUnits.1 hUnits.2.1 hn hRM hGood hπ hFine
  have hGauge : F ∘ₗ D ∘ₗ R = D ∘ₗ Gp₀ ∘ₗ R := hLandau.2.1
  have hQ : Q ∘ₗ D ∘ₗ Gp₀ ∘ₗ R = 0 := hLandau.2.2
  have hQGauge : Q ∘ₗ F ∘ₗ D ∘ₗ R = 0 := by
    rw [hGauge, hQ]
  exact retainedFluctuation_gauge_identities hG ΩD V J hV hWide hW hUnits hFine hLayer hGauge hQGauge

end

end CoreLean.WalkLocal
