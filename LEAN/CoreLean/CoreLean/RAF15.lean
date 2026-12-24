module

public import CoreLean.RAF14
public import CoreLean.RetainedFluctuationPropagatorGauge

@[expose] public section

/-! # `prop:action-fluctuation`, RAF15: `⟨𝒜₁, J⟩ = 0`

Proof of `prop:action-fluctuation`, *the functional*: "`⟨𝒜₁, J⟩ = 0`, because `U_{n+1}` is critical for the old sequence
and `Q𝒜₁ = 0`". In the library the first fixed point is `𝒜₁ = Φ₁(𝒜₁) = −𝔊J − 𝔊∇𝖵_π(𝒜₁ + 𝔄)`, with `𝔊` the fluctuation
covariance (`retainedDivergenceFixedMapOne`); `𝔊` is symmetric (`retainedFluctuationCovariance_symm`) and `𝔊J = 0` at a
critical `U` (the third clause of `thm:critical`), so `⟨𝔊X, J⟩ = ⟨X, 𝔊J⟩ = 0` for every `X`.
* `covariance_pair_current`, `fixedOne_pair_current`. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  BlockFormDirichlet RetainedGauge RetainedVariational SFBounds ConcretePairing CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Ω" => (Set.univ : Set Torus)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- `⟨𝔊X, J⟩ = 0` when `𝔊J = 0`. -/
theorem covariance_pair_current (hG : G.LieInput) {U : Cfg} {J : Forms}
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U J) (ΩD := Ω))))
    (hGJ : retainedFluctuationCovariance hG Ω U J J = 0) (X : Forms) :
    pairForm1 (aC S) (retainedFluctuationCovariance hG Ω U J X) J = 0 := by
  rw [retainedFluctuationCovariance_symm hG Ω U J hUnits hFine hLayer X J, hGJ, map_zero]

/-- **`⟨𝒜₁, J⟩ = 0`.** -/
theorem fixedOne_pair_current (hG : G.LieInput) {U : Cfg} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U (current (aC S) hG U)) (ΩD := Ω))))
    (hGJ : retainedFluctuationCovariance hG Ω U (current (aC S) hG U) (current (aC S) hG U) = 0)
    (A : Lie[hG]) (hA : landauFieldNorm U (fun _ => 1) A.val ≤ a₄) :
    pairForm1 (aC S) (d.F₁ A) (current (aC S) hG U) = 0 := by
  have hfix := (d.fixed A hA).2
  have e := hfix.2.2.2.2.2
  rw [← e]
  unfold retainedDivergenceFixedMapOne
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
  rw [covariance_pair_current hG hUnits hFine hLayer hGJ, covariance_pair_current hG hUnits hFine hLayer hGJ,
    neg_zero, sub_zero]

end

end CoreLean.WalkLocal
