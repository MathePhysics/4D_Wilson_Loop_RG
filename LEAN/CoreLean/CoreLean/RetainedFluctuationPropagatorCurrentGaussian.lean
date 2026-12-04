import CoreLean.RetainedFluctuationPropagatorMeasureAssembly
import CoreLean.RetainedFluctuationPropagatorPositivityPath
import CoreLean.RetainedFluctuationPropagatorRealCurrent
import CoreLean.RetainedFluctuationPropagatorLandau

/-! The probability measure and real covariance at the physical current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
set_option quotPrecheck false in
local notation "layerUnit[" S "," hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
/-- Compressing the uncorrected physical precision preserves its strict
positivity on the real supported space. -/
theorem retainedFluctuation_uncorrected_precision_positive {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hPos : RetainedPropagatorPositivity hG ΩD V) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Δ := DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    ∀ A ∈ retainedRealForms hG ΩD, A ≠ 0 → 0 < (B A (P (Δ (P A)))).re := by
  intro P Δ B A hA hA0
  have hPA : P A = A := hA.1
  have hRaw : 0 < (B (Δ A) A).re := (hPos.2.2.2.2.2 A hPA hA.2 hA0).2
  rw [hPA, ← CriticalSequence.piF1_symm, hPA]
  rwa [show B A (Δ A) = B (Δ A) A from pairForm1_symm _ _ _]

set_option maxRecDepth 4096 in
/-- Strict positivity of the corrected Green inverse gives strict
positivity of its supported real precision. -/
theorem retainedFluctuation_precision_positive_of_green {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J))) :
    let X := retainedRealForms hG ΩD
    let F := dirichletG1 hG ΩD V J
    let T := retainedFluctuationFinePrecision hG ΩD V J
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    (∀ A ∈ X, T A ∈ X) →
    (∀ A ∈ X, A ≠ 0 → 0 < (B (F A) A).re) →
    ∀ A ∈ X, A ≠ 0 → 0 < (B A (T A)).re := by
  intro X F T B hReal hPositive A hA hA0
  have hEq : F (T A) = A :=
    (retainedFluctuationFinePrecision_green hG ΩD V J hFine A).2.trans hA.1
  have hTA : T A ≠ 0 := by
    intro he
    rw [he, map_zero] at hEq
    exact hA0 hEq.symm
  have h := hPositive (T A) (hReal A hA) hTA
  rwa [hEq] at h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4300000 in
/-- The real covariance clause at the physical current, with coefficients
and unit witnesses taken on the actual retained geometry. -/
theorem retainedFluctuation_real_covariance_at_current {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hJ : J = current (aC S) hG V)
    (hV : LatticeKappa.IsGField G V) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hGood : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1))
    (hMargin : ∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0)
    (hC₂ : ∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM V A B c ∈ G.lie)
    :
    let d := data[V,J,ΩD]
    let Δ := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    let P₁ := piF1 hG (S.ef ⁻¹' ΩD)
    (∀ A ∈ retainedRealForms hG ΩD, A ≠ 0 →
      0 < (pairForm1 (aC S) (dirichletG1 hG ΩD V J A) A).re) →
    IsUnit (ckern P₁ (Δ - dirichletDeltaPi S hG d)) →
    layerUnit[S,hG,ΩD,V,dirichletGpi S hG d] →
    IsUnit (ckern P₁ (dirichletG1Operator hG ΩD V J)) →
    layerUnit[S,hG,ΩD,V,dirichletG1 hG ΩD V J] →
    RetainedFluctuationRealGaussianClaims hG ΩD V J := by
  intro d Δ P₁ hPositive hπ hLayerπ hFine hLayer
  let X := retainedRealForms hG ΩD
  let Z := retainedRealFluctuations hG ΩD V
  let P := retainedFluctuationProjection hG ΩD V J
  let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
  let Q := retainedFluctuationQ hG ΩD V
  let Ds := retainedFluctuationDs hG ΩD V
  let F := dirichletG1 hG ΩD V J
  let T := retainedFluctuationFinePrecision hG ΩD V J
  have hJr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      (J i x).conjTranspose = J i x := by
    rw [hJ]
    exact retainedFluctuation_current_hermitian hG V hV.gauge i x
  have hTX : ∀ A ∈ X, T A ∈ X :=
    retainedFluctuation_corrected_precision_real hG ΩD V J hV hVc hW hUnits hQ hJr
      h₂ hC₂ hπ hLayerπ
  have hFX : ∀ A ∈ X, F A ∈ X := retainedFluctuation_green_mem_real hG ΩD V J hFine hTX
  have hPX : ∀ A ∈ X, P A ∈ X :=
    retainedFluctuationProjection_real_gauge hG ΩD V J hV hW hUnits hLayer
      (fun A hA => hQ A hA.2) hFX
  obtain ⟨_, _, _, hQP, hRP, _, hFix, hCF, _⟩ :=
    retainedFluctuation_gauge_identities_at_current hG ΩD V J hJ hVc hWide hWc hUnits
      hn hRM hGood hπ hFine hLayer
  have hPZ (A : Forms) (hA : A ∈ X) : P A ∈ Z := by
    refine ⟨⟨hPX A hA, ?_⟩, ?_⟩
    · change Q (P A) = 0
      exact LinearMap.congr_fun hQP A
    · change R (Ds (P A)) = 0
      exact LinearMap.congr_fun hRP A
  have hFixZ (A : Forms) (hA : A ∈ Z) : P A = A :=
    hFix A hA.1.1.1 hA.1.2 hA.2
  have hPos := retainedFluctuation_precision_positive_of_green hG ΩD V J hFine hTX hPositive
  exact retainedFluctuation_real_covariance_and_gaussian hG ΩD V J hUnits hFine hLayer hRM hMargin
    (fun A hA c _ => GaugeGroup.lie_subset_lieC (hQ A hA.2 c))
    hFX hTX hPZ hFixZ hCF hPos

end

end CoreLean.WalkLocal
