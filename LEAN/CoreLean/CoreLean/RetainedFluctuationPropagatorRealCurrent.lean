import CoreLean.RetainedFluctuationPropagatorRealLayer
import CoreLean.RetainedLandauOperatorsRealCorrection

/-! Reality of the retained precisions at a real background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "rawQ[" V "]" => Qseq S (fun _ => True) logM V
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
set_option quotPrecheck false in
local notation "layerUnit[" S "," hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

/-- The physical current is Hermitian when the configuration has unitary links. -/
theorem retainedFluctuation_current_hermitian {G : GaugeGroup N} (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (hV : V.IsGaugeField)
    (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    (current (aC S) hG V i x).conjTranspose = current (aC S) hG V i x := by
  have hCurv (μ ν : Fin 4) (z : Site (SequenceAverages.N0 S)) :
      (curv (aC S) hG V μ ν z).conjTranspose = curv (aC S) hG V μ ν z := by
    rw [curv, Matrix.conjTranspose_smul, ← proj_conjTranspose, imW_herm (plaq_unitary hV μ ν z)]
    simp [curv, aC]
  simp only [current, Ds2, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ≠ i
  · have hU := SupportCont.unitary_inv (hV μ (x - unit _ μ))
    simp [hμ, Dbw, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      SmallFieldDecay.Ad_conjTranspose hU, hCurv, Config.val, aC]
  · simp [hμ]

set_option maxRecDepth 4096 in
/-- The uncorrected compressed precision preserves real supported forms. -/
theorem retainedFluctuation_uncorrected_precision_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (hV : LatticeKappa.IsGField G V)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, rawQ[V] A c ∈ G.lie) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Δ := DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    ∀ A ∈ retainedRealForms hG ΩD, (P ∘ₗ Δ ∘ₗ P) A ∈ retainedRealForms hG ΩD := by
  intro P Δ A hA
  exact ⟨piF1_idem hG _ _, retained_landau_uncorrected_precision_real hG ΩD V hV hW
    hUnits.1 hUnits.2.1 hQ A hA.2⟩

set_option maxRecDepth 4096 in
/-- The first-order compressed precision preserves real supported forms. -/
theorem retainedFluctuation_first_precision_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, rawQ[V] A c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Δ := DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let C := dirichletDeltaPi S hG data[V,J,ΩD]
    ∀ A ∈ retainedRealForms hG ΩD, (P ∘ₗ (Δ - C) ∘ₗ P) A ∈ retainedRealForms hG ΩD := by
  intro P Δ C A hA
  exact ⟨piF1_idem hG _ _, retained_landau_first_precision_real hG ΩD V J hV hW
    hUnits.1 hUnits.2.1 hQ hJ A hA.2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- The first-order minimiser maps real layer data to real supported
forms when the first-order inverse and the layer kernel exist. -/
theorem retainedFluctuation_Hpi_real_at_gauge {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, rawQ[V] A c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Δ := DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let C := dirichletDeltaPi S hG data[V,J,ΩD]
    IsUnit (ckern P (Δ - C)) →
    layerUnit[S,hG,ΩD,V,dirichletGpi S hG data[V,J,ΩD]] →
    ∀ ν : LBond S → Mat, (∀ c, ν c ∈ G.lie) →
      dirichletHpi hG ΩD V J ν ∈ retainedRealForms hG ΩD := by
  intro P Δ C hFine hLayer
  have hPrec := retainedFluctuation_first_precision_real hG ΩD V J hV hW hUnits hQ hJ
  have hGpi := retainedFluctuation_cinv_mem_real hG ΩD V (Δ - C) hFine hPrec
  exact retainedFluctuation_Hpi_real hG ΩD V J hLayer (fun A hA => hQ A hA.2) hGpi

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
/-- The full corrected precision preserves real supported forms at a
real gauge field, using the real layer solve for its quadratic correction. -/
theorem retainedFluctuation_corrected_precision_real {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hV : LatticeKappa.IsGField G V) (hVc : ∀ i x, V i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, rawQ[V] A c ∈ G.lie)
    (hJ : ∀ i x, (J i x).conjTranspose = J i x)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0)
    (hC₂ : ∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM V A B c ∈ G.lie) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Δ := DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let C := dirichletDeltaPi S hG data[V,J,ΩD]
    IsUnit (ckern P (Δ - C)) →
    layerUnit[S,hG,ΩD,V,dirichletGpi S hG data[V,J,ΩD]] →
    ∀ A ∈ retainedRealForms hG ΩD,
      retainedFluctuationFinePrecision hG ΩD V J A ∈ retainedRealForms hG ΩD := by
  intro P Δ C hFine hLayer A hA
  have hH (ν : LBond S → Mat) (hν : ∀ c, ν c ∈ G.lie) :
      ∀ i x, dirichletHpi hG ΩD V J ν i x ∈ G.lie :=
    (retainedFluctuation_Hpi_real_at_gauge hG ΩD V J hV hW hUnits hQ hJ hFine hLayer ν hν).2
  exact ⟨piF1_idem hG _ _, retained_landau_corrected_precision_real hG ΩD V J hV hVc hW
    hUnits.1 hUnits.2.1 hQ hJ h₂ hC₂ hH A hA.2⟩

end

end CoreLean.WalkLocal
