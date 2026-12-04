import CoreLean.RetainedFluctuationPropagatorBounds

/-! Physical block estimates for the retained fluctuation covariance. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SmallFieldBlocks SFBounds PairConcrete SequenceOperators
  ConcretePairing CompressedInverse SequenceIndex BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

set_option maxRecDepth 4096 in
/-- The contraction compares the two Green responses to every source.
In particular there is no need to treat the scalar-gradient source as
an order-minus-three value source in the corrected estimate. -/
theorem retainedFluctuation_G1_relative_of_contraction {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD V) (base : Bp S)
    {ρ q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let Δ := DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    let D := dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J
    let norm := dirichletWeightedFieldNorm V ρ base
    let G₀ := GsD S hG d.inN d.log V 1 d.ΩD (aC_ne S)
    (∀ A, P A = A → norm (G₀ (D A)) ≤ q * norm A) →
    ∀ A : Forms, norm (dirichletG1 hG ΩD V J A) ≤ 2 * norm (G₀ A) := by
  intro P d Δ D norm G₀ hD A
  have h := compressed_inverse_of_size_contraction P Δ D (piF1_idem hG d.ΩD) hUnits.2.2 norm
    (dirichletWeightedFieldNorm_nonneg V ρ base)
    (eq_zero_of_dirichletWeightedFieldNorm_eq_zero V ρ base)
    (dirichletWeightedFieldNorm_add_le V ρ base) hq hq' hD
  exact (h.2 A).1

private theorem norm_two_sub_le {W : Type*} [Sub W] (norm : W → ℝ)
    (hSub : ∀ x y, norm (x - y) ≤ norm x + norm y) (v g l : W) :
    norm (v - g - l) ≤ (norm v + norm g) + norm l := by
  exact (hSub (v - g) l).trans (add_le_add (hSub v g) le_rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Evaluate the supported covariance as its three weighted responses.
/-- The two correcting terms and the fine Green bound combine in the actual
weighted field-and-gradient norm of the supported covariance. -/
theorem retainedFluctuation_covariance_weighted {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (base : Bp S) (f : Forms) {ρ B₅ B₆ B₇ M : ℝ} :
    let F := dirichletG1 hG ΩD V J
    let R := RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
    let v := F f
    let layer := dirichletH1 hG ΩD V J (retainedFluctuationQ hG ΩD V v)
    let gauge := F (retainedFluctuationD hG ΩD V (R (retainedFluctuationDs hG ΩD V v)))
    dirichletWeightedFieldNorm V ρ base v ≤ B₅ * M →
    dirichletWeightedFieldNorm V ρ base layer ≤ B₆ * M →
    dirichletWeightedFieldNorm V ρ base gauge ≤ B₇ * M →
    dirichletWeightedFieldNorm V ρ base (retainedFluctuationCovariance hG ΩD V J f) ≤
      (B₅ + B₆ + B₇) * M := by
  intro F R v layer gauge hv hLayer hGauge
  let norm := dirichletWeightedFieldNorm V ρ base
  have hCov : retainedFluctuationCovariance hG ΩD V J f = v - gauge - layer := rfl
  have hSub (X Y : Forms) : norm (X - Y) ≤ norm X + norm Y :=
    dirichletWeightedFieldNorm_sub_le (S := S) V ρ base X Y
  have h₁ : norm (v - gauge - layer) ≤ (norm v + norm gauge) + norm layer :=
    norm_two_sub_le norm hSub v gauge layer
  have h₂ : (norm v + norm gauge) + norm layer ≤ (B₅ * M + B₇ * M) + B₆ * M :=
    add_le_add (add_le_add hv hGauge) hLayer
  exact (congrArg norm hCov).le.trans (h₁.trans (h₂.trans_eq (by ring)))

end
end CoreLean.WalkLocal
