import CoreLean.RetainedFluctuationPropagatorRealCurrent
import CoreLean.RetainedFluctuationPropagatorPositivityPath

/-! Positivity of the two real Landau precisions from their weighted contractions. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Use the actual Dirichlet pair to supply the real endpoint maps of the affine path.
/-- The two corrected positive precisions used in the variational clause. -/
theorem retained_landau_precisions_positive {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hQR : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Qseq S (fun _ => True) logM V A c ∈ G.lie)
    (hJR : ∀ i x, (J i x).conjTranspose = J i x)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0)
    (hC₂ : ∀ A A' : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM V A A' c ∈ G.lie)
    (base : Bp S) {ρ qπ q₁ : ℝ} (hqπ : 0 ≤ qπ) (hqπ' : qπ ≤ 1 / 2)
    (hq₁ : 0 ≤ q₁) (hq₁' : q₁ ≤ 1 / 2) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let d := data[V,J,ΩD]
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let T := DeltaAD S hG d.inN d.log V 1 D (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₁ := Cπ + dirichletDelta2pi hG ΩD V J
    let Fπ := dirichletGpi S hG d
    let size := dirichletWeightedFieldNorm V ρ base
    IsUnit (ckern P (T - Cπ)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V Fπ (ΩD := ΩD))) →
    (∀ A, P A = A → size (cinv P T (Cπ A)) ≤ qπ * size A) →
    (∀ A, P A = A → size (cinv P T (C₁ A)) ≤ q₁ * size A) →
    (∀ A, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (B A (T A)).re) →
    ∀ A, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 →
      0 < (B A ((T - Cπ) A)).re ∧ 0 < (B A ((T - C₁) A)).re := by
  intro D P d B T Cπ C₁ Fπ size hπ hLπ hCπ hC₁ hBase
  let X := retainedRealForms hG ΩD
  have hT0 := retainedFluctuation_uncorrected_precision_real hG ΩD V hV hW hUnit hQR
  have hTπ := retainedFluctuation_first_precision_real hG ΩD V J hV hW hUnit hQR hJR
  have hT₁ := retainedFluctuation_corrected_precision_real hG ΩD V J hV hVc hW hUnit hQR hJR h₂ hC₂ hπ hLπ
  have hSπ (A A' : Forms) (hA : A ∈ X) (hA' : A' ∈ X) :
      B A ((P ∘ₗ (T - Cπ) ∘ₗ P) A') = B A' ((P ∘ₗ (T - Cπ) ∘ₗ P) A) := by
    change B A (piF1 hG D ((T - Cπ) (P A'))) = B A' (piF1 hG D ((T - Cπ) (P A)))
    rw [← CriticalSequence.piF1_symm hG D (aC S), ← CriticalSequence.piF1_symm hG D (aC S), hA.1, hA'.1]
    simp only [LinearMap.sub_apply, map_sub]
    have ht : B (T A) A' = B A (T A') := DAD_symm S hG d hUnit.1 hUnit.2.1 A A' hA.1 hA'.1
    have hc : B (Cπ A) A' = B A (Cπ A') := deltaPiFor_symm S d _ _ _
    rw [← ht, ← hc, pairForm1_symm _ (T A) A', pairForm1_symm _ (Cπ A) A']
  have hStart (A : Forms) (hA : A ∈ X) (hne : A ≠ 0) :
      0 < (B A ((P ∘ₗ T ∘ₗ P) A)).re := by
    change 0 < (B A (piF1 hG D (T (P A)))).re
    rw [← CriticalSequence.piF1_symm hG D (aC S), hA.1]
    exact hBase A hA.1 hA.2 hne
  have hPoπ := retainedFluctuation_corrected_precision_positive hG ΩD V Cπ hUnit base
    (ρ := ρ) hqπ hqπ' hCπ hT0 hTπ (fun A hA A' hA' => hSπ A A' hA hA') hStart
  have hPo₁ := retainedFluctuationFinePrecision_positive hG ΩD V J hUnit base
    (ρ := ρ) hq₁ hq₁' hC₁ hT0 hT₁ hStart
  have hPrecPos (C : Module.End ℂ Forms)
      (hPos : ∀ A ∈ X, A ≠ 0 → 0 < (B A ((P ∘ₗ (T - C) ∘ₗ P) A)).re)
      (A : Forms) (hA : P A = A) (hAR : ∀ i x, A i x ∈ G.lie) (hne : A ≠ 0) :
      0 < (B A ((T - C) A)).re := by
    have hh := hPos A ⟨hA, hAR⟩ hne
    change 0 < (B A (piF1 hG D ((T - C) (P A)))).re at hh
    rwa [← CriticalSequence.piF1_symm hG D (aC S), hA] at hh
  intro A hA hAR hne
  exact ⟨hPrecPos Cπ hPoπ A hA hAR hne, hPrecPos C₁ hPo₁ A hA hAR hne⟩

end

end CoreLean.WalkLocal
