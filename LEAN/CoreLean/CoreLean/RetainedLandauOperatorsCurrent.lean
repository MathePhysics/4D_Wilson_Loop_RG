module

public import CoreLean.RetainedLandauOperatorsTransposed
public import CoreLean.RetainedLandauOperatorsLayerAlgebra
public import CoreLean.RetainedLandauOperatorsMinimiser
public import CoreLean.RetainedFluctuationPropagatorRealCurrent

@[expose] public section

/-! The gauge identities and the positive variational problem at the physical current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" V "]" => Qseq S (fun _ => True) logM V
local notation "Qs[" V "]" => QseqStar S (fun _ => True) logM V
set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)
set_option quotPrecheck false in
local notation "LayerUnit[" hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

/-- Both corrected layer lifts reproduce complex Lie data on supported backgrounds. -/
theorem retained_landau_lifts_rightInverse {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hQ : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Q[V] A c.val ∈ G.lieC) :
    let Fπ := dirichletGpi S hG data[V,J,ΩD]
    let F₁ := dirichletG1 hG ΩD V J
    LayerUnit[hG,ΩD,V,Fπ] → LayerUnit[hG,ΩD,V,F₁] →
    ∀ (ν : retainedLayerBonds S ΩD → Mat), (∀ p, ν p ∈ G.lieC) →
      ∀ c : retainedLayerBonds S ΩD,
        Q[V] (dirichletHpi hG ΩD V J (extendLayerData S ν)) c.val = ν c ∧
          Q[V] (dirichletH1 hG ΩD V J (extendLayerData S ν)) c.val = ν c := by
  intro Fπ F₁ hπ h₁ ν hν c
  exact ⟨retained_landau_layer_rightInverse hG ΩD V Fπ hπ
    (P_cinv (piF1_idem hG _)) hQ ν hν c,
    retained_landau_layer_rightInverse hG ΩD V F₁ h₁
      (P_cinv (piF1_idem hG _)) hQ ν hν c⟩

-- Apply the same inverse and layer algebra to both positive precisions.
/-- The current clauses at a retained pair with positive real precisions. -/
theorem retained_landau_current_clauses {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hVc : ∀ i x, V i x ∈ G.complexified) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hGood : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2
      (crd S c.scale c.1.2.1))
    (hQ : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c : retainedLayerBonds S ΩD, Q[V] A c.val ∈ G.lieC) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let d := data[V,J,ΩD]
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let T := DeltaAD S hG d.inN d.log V 1 D (aC_ne S)
    let Cπ := dirichletDeltaPi S hG d
    let C₁ := Cπ + dirichletDelta2pi hG ΩD V J
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    IsUnit (ckern P (T - Cπ)) → IsUnit (ckern P (T - C₁)) →
    LayerUnit[hG,ΩD,V,Fπ] → LayerUnit[hG,ΩD,V,F₁] →
    (LatticeKappa.IsGField G V →
      (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        (Wf S V y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) ∧
      (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[V] A c ∈ G.lie) ∧
      (∀ c, ContDiffAt ℂ 2 (remMap S d.inN d.log V c) 0) ∧
      (∀ A A' : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, A' i x ∈ G.lie) →
        ∀ c, C2 S d.inN d.log V A A' c ∈ G.lie) ∧
      (∀ A, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (B A ((T - Cπ) A)).re) ∧
      (∀ A, P A = A → (∀ i x, A i x ∈ G.lie) → A ≠ 0 → 0 < (B A ((T - C₁) A)).re)) →
    RetainedLandauCurrentClauses hG ΩD V J := by
  intro D P d B
  -- Unfold the data so that the operators below carry the literal data of the cited lemmata.
  dsimp (config := { zeta := false }) only [d]
  intro T Cπ C₁ Fπ F₁ hπ h₁ hLπ hL₁ hReal hJ
  have hP := piF1_idem hG D
  have hFPπ : ∀ A, P (Fπ A) = Fπ A := P_cinv (T := T - Cπ) hP
  have hFP₁ : ∀ A, P (F₁ A) = F₁ A := P_cinv (T := T - C₁) hP
  have hPπ : ∀ A, Fπ (P A) = Fπ A := cinv_P (T := T - Cπ) hP
  have hP₁ : ∀ A, F₁ (P A) = F₁ A := cinv_P (T := T - C₁) hP
  have hSymπ : ∀ A A', B (Fπ A) A' = B A (Fπ A') :=
    dirichletGpi_symm S hG data[V,J,ΩD] hUnit.1 hUnit.2.1 hπ
  have hSym₁ : ∀ A A', B (F₁ A) A' = B A (F₁ A') :=
    fun A A' => dirichletG1_symm hG hUnit J A A' h₁
  have hGauge := retainedLandau_gauge_identities hG ΩD V J hJ hVc hWide hWc hUnit hn hRM hGood hπ h₁
  have hPolar A A' (hA : P A = A) (hA' : P A' = A') := by
    have hAℂ : ∀ i x, A i x ∈ G.lieC := by rw [← hA]; exact QLieC.piF1_mem hG D A
    have hA'ℂ : ∀ i x, A' i x ∈ G.lieC := by rw [← hA']; exact QLieC.piF1_mem hG D A'
    exact retained_landau_Pcal_hessian_current hG ΩD V hVc A A' hAℂ hA'ℂ
  refine ⟨?_, ?_, hGauge.1, hGauge.2, ?_⟩
  · intro A A' hA hA'
    subst J
    exact hPolar A A' hA hA'
  · intro A lam hA hLam hQLam
    subst J
    exact (retained_landau_hessian_gauge_invariant hG ΩD V hVc hWide hUnit.1 A hA lam hLam hQLam).2
  intro hV
  obtain ⟨hW, hQR, h₂, hC₂, hPosπ, hPos₁⟩ := hReal hV
  have hJR : ∀ i x, (J i x).conjTranspose = J i x := by
    rw [hJ]
    exact retainedFluctuation_current_hermitian hG V hV.gauge
  have hTπ := retainedFluctuation_first_precision_real hG ΩD V J hV hW hUnit hQR hJR
  have hT₁ := retainedFluctuation_corrected_precision_real hG ΩD V J hV hVc hW hUnit hQR hJR h₂ hC₂ hπ hLπ
  have hFπR := retainedFluctuation_cinv_mem_real hG ΩD V (T - Cπ) hπ hTπ
  have hF₁R := retainedFluctuation_cinv_mem_real hG ΩD V (T - C₁) h₁ hT₁
  have hFinePosπ := retained_landau_fine_inverse_positive hG D (T - Cπ) hπ
    (fun A hA hAR => (hFπR A ⟨hA, hAR⟩).2) hPosπ
  have hFinePos₁ := retained_landau_fine_inverse_positive hG D (T - C₁) h₁
    (fun A hA hAR => (hF₁R A ⟨hA, hAR⟩).2) hPos₁
  have hQs (ν : retainedLayerBonds S ΩD → Mat) (hν : ∀ c, ν c ∈ G.lie) :=
    compressed_transpose_mem_lie S hG data[V,J,ΩD] (fun A _ hAR => hQR A hAR)
      (extendLayerData S ν) (extendLayerData_mem_lie S ν hν)
  have hLayerPosπ := retained_landau_layer_positive hG ΩD V Fπ hLπ hFPπ hPπ hFinePosπ hQs
  have hLayerPos₁ := retained_landau_layer_positive hG ΩD V F₁ hL₁ hFP₁ hP₁ hFinePos₁ hQs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F hF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · dsimp only [B, Fπ] at hSymπ
      exact hSymπ
    · dsimp only [B, F₁] at hSym₁
      exact hSym₁
  · intro F hF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact hFinePosπ
    · exact hFinePos₁
  · intro F hF ν μ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact retained_landau_layer_symm ΩD V Fπ hSymπ ν μ
    · exact retained_landau_layer_symm ΩD V F₁ hSym₁ ν μ
  · intro F hF
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact hLayerPosπ
    · exact hLayerPos₁
  · intro ν hν Hν energy
    have hH := retainedFluctuation_Hpi_real hG ΩD V J hLπ (fun A hA => hQR A hA.2)
      hFπR (extendLayerData S ν) (extendLayerData_mem_lie S ν hν)
    have hQH (c : retainedLayerBonds S ΩD) : Q[V] Hν c.val = ν c :=
      (retained_landau_lifts_rightInverse hG ΩD V J hQ hLπ hL₁ ν
        (fun c => GaugeGroup.lie_subset_lieC (hν c)) c).1
    have hRH := LinearMap.congr_fun hGauge.1.2.2.2 (extendLayerData S ν)
    let R := RsD S hG (fun _ => True) logM V 1 D
    change R (piF0 hG D (Ds1L (aC S) V (P Hν))) = 0 at hRH
    rw [hH.1, retainedFluctuation_RsD_piF0 hG ΩD V] at hRH
    refine ⟨hH.1, hH.2, hRH, hQH, ?_⟩
    intro A hA hAreal hRA hQA hNe
    exact retained_landau_Hpi_unique_minimum hG ΩD V J hRM hWide hUnit.1 hUnit.2.1
      ν A hA hAreal hπ hPosπ hH.2 hRH hRA hQH hQA hNe

end

end CoreLean.WalkLocal
