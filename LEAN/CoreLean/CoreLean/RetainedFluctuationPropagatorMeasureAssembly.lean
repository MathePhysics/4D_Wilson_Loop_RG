module

public import CoreLean.RetainedFluctuationPropagatorMeasure

@[expose] public section

/-! The Gaussian probability measure on real supported fluctuations. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing BlockFormDirichlet SFBounds PairConcrete CompressedInverse MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The normalized physical Gaussian and its source moments. -/
def RetainedFluctuationGaussianMeasureClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) : Prop :=
  let X := retainedRealForms hG ΩD
  let Z := retainedRealFluctuations hG ΩD V
  letI : MeasurableSpace Z := borel Z
  let C := retainedFluctuationCovariance hG ΩD V J
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  ∀ haar : Measure Z, haar.IsAddHaarMeasure →
    let Tdens := retainedFluctuationPrecision hG ΩD V J
    let density (A : Z) := ENNReal.ofReal (Real.exp (-((B A.1 (Tdens A.1)).re / 2)))
    let normalizer := ∫⁻ A : Z, density A ∂haar
    let μ := haar.withDensity fun A => density A / normalizer
    IsProbabilityMeasure μ ∧ ∀ K ∈ X,
      (∫ A : Z, Real.exp ((B A.1 K).re) ∂μ) = Real.exp ((B K (C K)).re / 2)

/-- Symmetry, positivity, range and normalized Gaussian moments of the real covariance. -/
def RetainedFluctuationRealGaussianClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) : Prop :=
  let X := retainedRealForms hG ΩD
  let Z := retainedRealFluctuations hG ΩD V
  let C := retainedFluctuationCovariance hG ΩD V J
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  (∀ A ∈ X, ∀ A' ∈ X, (B (C A) A').re = (B A (C A')).re) ∧
  (∀ A ∈ X, 0 ≤ (B A (C A)).re) ∧
  Set.range (fun A : X => C A.1) = (Z : Set Forms) ∧
  RetainedFluctuationGaussianMeasureClaims hG ΩD V J

private theorem retainedFluctuation_gaussian_measure_of_forms {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    let X := retainedRealForms hG ΩD
    let Z := retainedRealFluctuations hG ΩD V
    let C := retainedFluctuationCovariance hG ΩD V J
    let T := retainedFluctuationFinePrecision hG ΩD V J
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let Bz := retainedFluctuationDensityPair hG ΩD V J
    (∀ x y : Z, Bz x y = (B x.1 (T y.1)).re) →
    (∀ x y : Z, Bz x y = Bz y x) →
    (∀ x : Z, x ≠ 0 → 0 < Bz x x) →
    (∀ A ∈ X, C A ∈ Z ∧ B (C A) (T (C A)) = B A (C A) ∧
      ∀ x ∈ Z, B x (T (C A)) = B x A) →
    RetainedFluctuationGaussianMeasureClaims hG ΩD V J := by
  intro X Z C T B Bz hPair hSymm hPos hForms
  dsimp only [RetainedFluctuationGaussianMeasureClaims]
  intro haar hHaar
  obtain ⟨hProb, hMoment⟩ := retainedFluctuation_measure_of_representer hG ΩD V J
    hSymm hPos haar hHaar
  refine ⟨hProb, fun K hK => ?_⟩
  obtain ⟨hCK, hForm, hSource⟩ := hForms K hK
  let w : Z := ⟨C K, hCK⟩
  have hw : (w : Forms) = C K := rfl
  have hSource' (x : Z) : Bz x w = (B x.1 K).re := by rw [hPair x w, hw, hSource x.1 x.2]
  have hForm' : Bz w w = (B K (C K)).re := by rw [hPair w w, hw, hForm]
  have h := hMoment K w hSource'
  rw [hForm'] at h
  exact h

-- Restrict the real precision to the constrained space and apply the normalized Haar identity.
/-- Clause (iii) from real support preservation and positive precision
at the physical current. The Haar measure may have any normalization. -/
theorem retainedFluctuation_real_covariance_and_gaussian {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V (dirichletG1 hG ΩD V J) (ΩD := ΩD))))
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hMargin : ∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hLie : ∀ A ∈ retainedRealForms hG ΩD, ∀ c ∈ retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V A c ∈ G.lieC) :
    let X := retainedRealForms hG ΩD
    let Z := retainedRealFluctuations hG ΩD V
    let P := retainedFluctuationProjection hG ΩD V J
    let C := retainedFluctuationCovariance hG ΩD V J
    let F := dirichletG1 hG ΩD V J
    let T := retainedFluctuationFinePrecision hG ΩD V J
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    (∀ A ∈ X, F A ∈ X) → (∀ A ∈ X, T A ∈ X) → (∀ A ∈ X, P A ∈ Z) →
    (∀ A ∈ Z, P A = A) → C = P ∘ₗ F →
    (∀ A ∈ X, A ≠ 0 → 0 < (B A (T A)).re) →
    RetainedFluctuationRealGaussianClaims hG ΩD V J := by
  intro X Z P C F T B hFX hTX hPZ hFix hCF hPos
  have hFCt := retainedFluctuationCovariance_eq_green_transpose hG ΩD V J hUnits hFine hLayer hCF
  obtain ⟨hRange, hForms⟩ := retainedFluctuation_real_range_and_form hG ΩD V J hFine
    hFX hTX hPZ hFix hCF hFCt hPos
  unfold RetainedFluctuationRealGaussianClaims
  refine ⟨fun A _ A' _ => by
    rw [retainedFluctuationCovariance_symm hG ΩD V J hUnits hFine hLayer A A'],
    fun A hA => (hForms A hA).2.1, hRange, ?_⟩
  let Bz := retainedFluctuationDensityPair hG ΩD V J
  have hPair (x y : Z) : Bz x y = (B x.1 (T y.1)).re := by
    simp only [Bz, B, T, retainedFluctuationDensityPair, LinearMap.mk₂_apply]
    rw [retainedFluctuation_precision_pair_real hG ΩD V J hRM hMargin hLie x y]
  have hSymm (x y : Z) : Bz x y = Bz y x := by
    rw [hPair, hPair, (pairForm1_symm _ _ _).trans (retainedFluctuationFinePrecision_symm hG ΩD V J hUnits hFine _ _)]
  have hPosZ (x : Z) (hx : x ≠ 0) : 0 < Bz x x := by
    rw [hPair]
    exact hPos x.1 x.2.1.1 (fun h => hx (Subtype.ext h))
  dsimp only [X, Z, C, T, B, Bz] at hPair hSymm hPosZ hForms
  exact retainedFluctuation_gaussian_measure_of_forms hG ΩD V J hPair hSymm hPosZ
    (fun K hK => ⟨(hForms K hK).1, (hForms K hK).2.2⟩)

end

end CoreLean.WalkLocal
