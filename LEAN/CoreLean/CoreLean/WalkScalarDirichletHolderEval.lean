module

public import CoreLean.WalkScalarDirichletGlobalHolder
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

/-! Linear evaluations of the scalar cutoff Hölder bounds. -/

namespace CoreLean.WalkLocal

open Lattices Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat

/-- One normalized transported difference as a linear map on scalar forms. -/
noncomputable def scalarHolderDiffEval (U : Config N (SequenceAverages.N0 S)) (j : ℕ) (β : ℝ)
    (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S))) : Form →ₗ[ℂ] Mat :=
  let weight := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β)
  let ev (z : Fine) : Form →ₗ[ℂ] Mat := LinearMap.proj z
  (weight : ℂ) • ((RelativeAverage.AdL (U.hol path)).toLinearMap.comp (ev x') - ev x)

theorem norm_scalarHolderDiffEval (U : Config N (SequenceAverages.N0 S)) (j : ℕ) (β : ℝ)
    (x x' : Fine) (path : List (Bond (SequenceAverages.N0 S))) (f : Form) :
    ‖scalarHolderDiffEval U j β x x' path f‖ =
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (U.hol path) (f x') - f x‖ := by
  let w := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β)
  change ‖(w : ℂ) • (Ad (U.hol path) (f x') - f x)‖ = w * _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [w]; positivity)]

/-- A transported difference and a value measured together in the sum norm. -/
noncomputable def scalarHolderDiffAndValueEval (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (β : ℝ) (x x' z : Fine) (path : List (Bond (SequenceAverages.N0 S))) :
    Form →ₗ[ℂ] WithLp 1 (Mat × Mat) :=
  (WithLp.linearEquiv 1 ℂ (Mat × Mat)).symm.toLinearMap.comp
    ((scalarHolderDiffEval U j β x x' path).prod (LinearMap.proj z))

theorem norm_scalarHolderDiffAndValueEval (U : Config N (SequenceAverages.N0 S))
    (j : ℕ) (β : ℝ) (x x' z : Fine) (path : List (Bond (SequenceAverages.N0 S))) (f : Form) :
    ‖scalarHolderDiffAndValueEval U j β x x' z path f‖ =
      ‖scalarHolderDiffEval U j β x x' path f‖ + ‖f z‖ := by
  rw [WithLp.prod_norm_eq_of_L1]
  rfl

/-- The local Hölder norm plus the supremum norm, and the global Hölder
norm, follow from bounds on their linear evaluations. -/
theorem scalarCutoffHolderBound_of_eval_bounds
    (U₀ V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ)
    (f : Form) {K : ℝ} (hK : 0 ≤ K)
    (hsup : ∀ z, ‖f z‖ ≤ K)
    (hlocal : ∀ x x' path, x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 →
      IsShortest x x' path → ∀ z,
      ‖scalarHolderDiffAndValueEval V (S.toDomSeq.sc y.1) β x x' z path f‖ ≤ K)
    (hglobal : ∀ x x' path, x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.k →
      IsShortest x x' path →
      ‖scalarHolderDiffEval U₀ S.k β x x' path f‖ ≤
        (SequenceAverages.a0 S * aB S y) ^ (-β) * K) :
    ScalarCutoffHolderBound U₀ V y β f K := by
  have hS : ‖f‖ ≤ K := (pi_norm_le_iff_of_nonneg hK).2 hsup
  refine ⟨?_, ?_⟩
  · have h : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) z => f z) ≤ K - ‖f‖ := by
      apply (holderNorm_le_iff (sub_nonneg.mpr hS)).2
      intro _ x x' path hne hd hp
      let D := ‖scalarHolderDiffEval V (S.toDomSeq.sc y.1) β x x' path f‖
      have hz (z : Fine) : D + ‖f z‖ ≤ K := by
        simpa only [norm_scalarHolderDiffAndValueEval] using hlocal x x' path hne hd hp z
      have hrem : 0 ≤ K - D := by linarith only [hz x, norm_nonneg (f x)]
      have hF : ‖f‖ ≤ K - D := (pi_norm_le_iff_of_nonneg hrem).2 fun z => by linarith only [hz z]
      rw [← norm_scalarHolderDiffEval]
      change D ≤ K - ‖f‖
      linarith only [hF]
    change holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) z => f z) + ‖f‖ ≤ K
    linarith only [h]
  · have hscale := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
    have hC : 0 ≤ (SequenceAverages.a0 S * aB S y) ^ (-β) * K :=
      mul_nonneg (Real.rpow_nonneg hscale _) hK
    apply (holderNorm_le_iff hC).2
    intro _ x x' path hne hd hp
    rw [← norm_scalarHolderDiffEval]
    exact hglobal x x' path hne hd hp

end CoreLean.WalkLocal
