import CoreLean.RetainedLandauOperatorsCurrent
import CoreLean.RetainedLandauOperatorsCurrentPositivity
import CoreLean.RetainedLandauOperatorsBackgroundPositivity
import CoreLean.RetainedLandauOperatorsComplexAverage

/-! The layer right inverses and current identities at regular retained pairs. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete CompressedInverse SmallFieldBlocks SequenceSymmetry
  WalkBridge MultiscaleAverages BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "LayerUnit[" S "," hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
-- Both corrections use the same moved real geometry and reference path.
/-- The layer right inverse and current clauses of the Landau theorem
at the regular wide pair, using the units and contractions of the corrected inverses. -/
theorem retained_landau_current_of_wide_regular (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ mW : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM →
      21 * S.L ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ ΩD : Set (Tor (ellT S.L S.mT)),
        (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Forms[S]) (α₁ : ℝ), 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
        (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      ∀ (J : Forms[S]) (base : Bp S) (ρ qπ q₁ : ℝ), 0 ≤ qπ → qπ ≤ 1 / 2 → 0 ≤ q₁ → q₁ ≤ 1 / 2 →
        let D := S.ef ⁻¹' ΩD
        let V := AverageHolo.moveC U (truncD S D X)
        let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
        let P := piF1 hG D
        let T := DeltaAD S hG d.inN d.log V 1 D (aC_ne S)
        let Cπ := dirichletDeltaPi S hG d
        let C₁ := Cπ + dirichletDelta2pi hG ΩD V J
        let Fπ := dirichletGpi S hG d
        let F₁ := dirichletG1 hG ΩD V J
        let size := dirichletWeightedFieldNorm V ρ base
        RetainedPropagatorInvertible hG ΩD V →
        IsUnit (ckern P (T - Cπ)) → IsUnit (ckern P (T - C₁)) →
        LayerUnit[S,hG,ΩD,V,Fπ] → LayerUnit[S,hG,ΩD,V,F₁] →
        (∀ A, P A = A → size (cinv P T (Cπ A)) ≤ qπ * size A) →
        (∀ A, P A = A → size (cinv P T (C₁ A)) ≤ q₁ * size A) →
        (∀ (ν : retainedLayerBonds S ΩD → Mat), (∀ c, ν c ∈ G.lieC) →
          ∀ c : retainedLayerBonds S ΩD,
            Qseq S (fun _ => True) logM V (dirichletHpi hG ΩD V J (extendLayerData S ν)) c.val = ν c ∧
              Qseq S (fun _ => True) logM V (dirichletH1 hG ΩD V J (extendLayerData S ν)) c.val = ν c) ∧
        RetainedLandauCurrentClauses hG ΩD V J := by
  obtain ⟨mW, aT, haT, hT⟩ := retained_landau_uncorrected_positive_of_moved_wide R G hGc hG hconn
  obtain ⟨aW, haW, hW⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn R.L R.three_le_L
  obtain ⟨aQ, haQ, hQ⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc R.L R.three_le_L
  obtain ⟨aComplex, haC, hComplex⟩ :=
    retained_landau_Qseq_complex_of_wide_regular G hGc hG hconn R.L R.three_le_L
  obtain ⟨aG, haG, hGeo⟩ := retained_landau_moved_real_geometry G hGc hG R.L R.three_le_L
  let a := min aT (min aW (min aQ (min aComplex aG)))
  refine ⟨mW, a, lt_min haT (lt_min haW (lt_min haQ (lt_min haC haG))), ?_⟩
  intro S hSL hm hR hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSize
    J base ρ qπ q₁ hqπ hqπ' hq₁ hq₁' D V d P T Cπ C₁ Fπ F₁ size hUnit hπ h₁ hLπ hL₁ hCπ hC₁
  obtain ⟨hSizeT, hSizeW, hSizeQ, hSizeC, hSizeG⟩ :
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aT ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aW ∧
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aQ ∧ (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aComplex ∧
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ aG := by simpa only [a, le_min_iff] using hSize
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hWideData := hW S hSL hR hn hWide U α₀ hα₀ hU hReg X hXc α₁ hα₁ hX hSizeW
  have hGood := (hQ S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSizeQ).1
  have hComplex := hComplex S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSizeC
  have hQpres (A : Forms[S]) (hA : P A = A) (c : retainedLayerBonds S ΩD) :
      Qseq S (fun _ => True) logM V A c.val ∈ G.lieC := by
    have hAℂ : ∀ i x, A i x ∈ G.lieC := by
      rw [← hA]
      exact QLieC.piF1_mem hG D A
    exact hComplex A hAℂ c.val
  refine ⟨retained_landau_lifts_rightInverse hG ΩD V J hQpres hLπ hL₁, ?_⟩
  by_cases hJ : J = current (aC S) hG V
  · have hWc y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :=
      ((hWideData.2 y hy).2.2 x).1
    apply retained_landau_current_clauses hG ΩD V J hWideData.1 hWide hWc hUnit hn hRM hGood hQpres
      hπ h₁ hLπ hL₁
    intro hV
    obtain ⟨hWR, hQR, hC₂⟩ := hGeo S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSizeG hV
    have hWunit (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq)
        (x : Site (SequenceAverages.N0 S)) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :=
      G.unitary _ (hWR y hy x)
    have h₂ (c : LBond S) := (hC₂ c (hGood c)).1
    have hC₂' (A A' : Forms[S]) (hA : ∀ i x, A i x ∈ G.lie) (hA' : ∀ i x, A' i x ∈ G.lie) (c : LBond S) :=
      (hC₂ c (hGood c)).2 A A' hA hA'
    have hJR : ∀ i x, (J i x).conjTranspose = J i x := by
      rw [hJ]
      exact retainedFluctuation_current_hermitian hG V hV.gauge
    have hBase (A : Forms[S]) (hA : P A = A) (hAR : ∀ i x, A i x ∈ G.lie) (hne : A ≠ 0) :=
      (hT S hSL hm hR hTor hn ΩD hGrid hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hXc hSizeT hV
        A ⟨hA, hAR⟩ hne).2
    have hPositive := retained_landau_precisions_positive hG ΩD V J hV hWideData.1 hWunit hUnit hQR
      hJR h₂ hC₂' base (ρ := ρ) hqπ hqπ' hq₁ hq₁' hπ hLπ hCπ hC₁ hBase
    exact ⟨hWunit, hQR, h₂, hC₂', fun A hA hAR hn => (hPositive A hA hAR hn).1,
      fun A hA hAR hn => (hPositive A hA hAR hn).2⟩
  · intro h
    exact (hJ h).elim

end

end CoreLean.WalkLocal
