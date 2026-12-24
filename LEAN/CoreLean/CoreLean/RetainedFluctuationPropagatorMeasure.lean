module

public import CoreLean.RetainedFluctuationPropagatorReal
public import CoreLean.RetainedFluctuationPropagatorGaussian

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

/-- The real bilinear form of the fluctuation density on the constrained space. -/
def retainedFluctuationDensityPair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    LinearMap.BilinForm ℝ (retainedRealFluctuations hG ΩD V) :=
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let T := retainedFluctuationPrecision hG ΩD V J
  LinearMap.mk₂ ℝ (fun a b => (B a.1 (T b.1)).re)
    (fun a a' b => by simp [map_add, LinearMap.add_apply])
    (fun t a b => by
      change (B ((t : ℂ) • a.1) (T b.1)).re = t * (B a.1 (T b.1)).re
      simp [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re])
    (fun a b b' => by simp [map_add, LinearMap.add_apply])
    (fun t a b => by
      change (B a.1 (T ((t : ℂ) • b.1))).re = t * (B a.1 (T b.1)).re
      simp [map_smul, smul_eq_mul, Complex.mul_re])

-- The physical pairing is a finite sum of traces of products.
theorem retainedFluctuationDensityPair_continuous {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Continuous fun x : retainedRealFluctuations hG ΩD V =>
      retainedFluctuationDensityPair hG ΩD V J x x := by
  let T : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap (retainedFluctuationPrecision hG ΩD V J)
  let Z := retainedRealFluctuations hG ΩD V
  let ev (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : Forms →L[ℂ] Mat :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) x).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) i)
  have h₁ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : Continuous fun a : Z => a.1 i x :=
    (ev i x).continuous.comp continuous_subtype_val
  have h₂ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : Continuous fun a : Z => T a.1 i x :=
    ((ev i x).comp T).continuous.comp continuous_subtype_val
  change Continuous fun x : retainedRealFluctuations hG ΩD V => (pairForm1 (aC S) x.1 (T x.1)).re
  apply Complex.continuous_re.comp
  simp only [pairForm1_apply', wpair_apply, ntr]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_const.mul ((h₁ i x).mul (h₂ i x)).matrix_trace)

-- Identify the normalized integral against the representing constrained vector.
theorem retainedFluctuation_measure_of_representer {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hSymm : ∀ x y, retainedFluctuationDensityPair hG ΩD V J x y =
      retainedFluctuationDensityPair hG ΩD V J y x)
    (hPos : ∀ x ≠ 0, 0 < retainedFluctuationDensityPair hG ΩD V J x x) :
    let Z := retainedRealFluctuations hG ΩD V
    letI : MeasurableSpace Z := borel Z
    let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
    let T := retainedFluctuationPrecision hG ΩD V J
    ∀ haar : Measure Z, haar.IsAddHaarMeasure →
      let density (A : Z) := ENNReal.ofReal (Real.exp (-((B A.1 (T A.1)).re / 2)))
      let normalizer := ∫⁻ A : Z, density A ∂haar
      let μ := haar.withDensity fun A => density A / normalizer
      IsProbabilityMeasure μ ∧
      ∀ (K : Forms) (w : Z), (∀ A : Z, retainedFluctuationDensityPair hG ΩD V J A w = (B A.1 K).re) →
        (∫ A : Z, Real.exp ((B A.1 K).re) ∂μ) =
          Real.exp (retainedFluctuationDensityPair hG ΩD V J w w / 2) := by
  intro Z B T haar hHaar density normalizer μ
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  letI : haar.IsAddHaarMeasure := hHaar
  -- the density pair is `(B a.1 (T b.1)).re`, by definition
  have happ (a b : Z) : retainedFluctuationDensityPair hG ΩD V J a b = (B a.1 (T b.1)).re := by
    simp only [retainedFluctuationDensityPair, LinearMap.mk₂_apply, B, T]
  have hGauss := retainedFluctuation_normalized_gaussian
    (retainedFluctuationDensityPair hG ΩD V J) hSymm
    (retainedFluctuationDensityPair_continuous hG ΩD V J) hPos haar
  simp only [happ] at hGauss
  refine ⟨hGauss.1, fun K w hSource => ?_⟩
  have h := hGauss.2 w
  simp only [happ] at hSource ⊢
  simp only [← hSource]
  exact h

end
end CoreLean.WalkLocal
