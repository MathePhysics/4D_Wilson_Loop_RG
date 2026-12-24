module

public import CoreLean.RetainedDivergenceFixedPointStatement
public import CoreLean.FixedPointBall

@[expose] public section

/-! Complete physical coordinates for the order-star ball. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Grad" => (Fin 4 × Fin 4 → Fine → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

def retainedDivergenceFixedGradientScale (V : Cfg) : Forms →ₗ[ℂ] Grad :=
  LinearMap.pi fun q : Fin 4 × Fin 4 => LinearMap.pi fun x : Fine =>
    (((vectorBlockSpacing S x : ℝ) : ℂ)^2) •
      ((LinearMap.proj x).comp ((LinearMap.proj q.1).comp ((D0L (aC S) V).comp (LinearMap.proj q.2))))

private theorem retainedDivergenceFixedGradientScale_norm (V : Cfg) (A : Forms) :
    ‖retainedDivergenceFixedGradientScale V A‖ =
      landauValueNorm (fun _ => 1) (-2) (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (A q.2)) := by
  let d (q : Fin 4 × Fin 4) := Dfw (aC S) V q.1 (A q.2)
  let M := landauValueNorm (fun _ => 1) (-2) d
  have h (q : Fin 4 × Fin 4) (x : Fine) :
      ‖retainedDivergenceFixedGradientScale V A q x‖ =
        landauSiteWeight (fun _ => 1) x * vectorBlockSpacing S x^(-(-2 : ℝ)) * ‖d q x‖ := by
    change ‖((vectorBlockSpacing S x : ℝ) : ℂ)^2 • d q x‖ = _
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (vectorBlockSpacing_pos S x).le,
      neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    simp only [landauSiteWeight,one_mul]
  have hM : 0 ≤ M := solution_holder_norm_nonneg _ (fun _ => zero_le_one) _ _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hM).2 fun q =>
    (pi_norm_le_iff_of_nonneg hM).2 fun x => ?_) ?_
  · rw [h]
    exact landauValue_sample_le _ _ d q x
  · apply landauValueNorm_le
    intro q x
    rw [← h]
    exact (norm_le_pi_norm (retainedDivergenceFixedGradientScale V A q) x).trans
      (norm_le_pi_norm (retainedDivergenceFixedGradientScale V A) q)

/-- Embed the fine Lie space by the scaled field and its scaled
covariant first differences. -/
def retainedDivergenceFixedFieldGraph (hG : G.LieInput) (V : Cfg) :
    Lie[hG] →ₗ[ℂ] Forms × Grad :=
  ((retainedLinearisingFineScale S).toLinearMap.prod (retainedDivergenceFixedGradientScale V)).comp
    (lieForms hG).subtype

/-- The graph coordinates carry the exact maximum norm on the field
and its first differences. -/
def retainedDivergenceFixedFieldEquiv (hG : G.LieInput) (V : Cfg) :
    Lie[hG] ≃L[ℂ] (retainedDivergenceFixedFieldGraph hG V).range :=
  (LinearEquiv.ofInjective (retainedDivergenceFixedFieldGraph hG V) fun A B h =>
    Subtype.ext ((retainedLinearisingFineScale S).injective (congrArg Prod.fst h))).toContinuousLinearEquiv

theorem retainedDivergenceFixedFieldEquiv_norm (hG : G.LieInput) (V : Cfg) (A : Lie[hG]) :
    ‖retainedDivergenceFixedFieldEquiv hG V A‖ = landauFieldNorm V (fun _ => 1) A.val := by
  change max ‖retainedLinearisingFineScale S A.val‖ ‖retainedDivergenceFixedGradientScale V A.val‖ = _
  rw [retainedLinearisingFineScale_norm,retainedDivergenceFixedGradientScale_norm]
  rfl

/-- The unweighted field norm is continuous in the original finite-dimensional
field coordinates. -/
theorem landauFieldNorm_one_continuous (V : Cfg) :
    Continuous (landauFieldNorm V (fun _ => 1)) := by
  have hEq : landauFieldNorm V (fun _ => 1) = fun A : Forms =>
      max ‖retainedLinearisingFineScale S A‖ ‖retainedDivergenceFixedGradientScale V A‖ := by
    funext A
    rw [retainedLinearisingFineScale_norm, retainedDivergenceFixedGradientScale_norm]
    rfl
  rw [hEq]
  exact (retainedLinearisingFineScale S).continuous.norm.max
    (retainedDivergenceFixedGradientScale V).toContinuousLinearMap.continuous.norm

section Cauchy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A quadratic bound on the twice-larger ball gives the exact
first-derivative budget used for the two physical contractions. -/
theorem retainedDivergence_quadratic_lipschitz (f : E → F) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ f (closedBall 0 (2 * r))) (hF : ∀ A, ‖A‖ ≤ 2 * r → ‖f A‖ ≤ C * ‖A‖^2)
    {A B : E} (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ r) :
    ‖f A - f B‖ ≤ 4 * C * r * ‖A - B‖ := by
  have hR : 0 < 2 * r := by positivity
  have hDiff : DifferentiableOn ℂ f (ball 0 (2 * r)) :=
    fun A h => (hA A (ball_subset_closedBall h)).differentiableAt.differentiableWithinAt
  have hM : ∀ A ∈ ball (0 : E) (2 * r), ‖f A‖ ≤ C * (2 * r)^2 := by
    intro A h
    have h' := (mem_ball_zero_iff.1 h).le
    exact (hF A h').trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h' 2) hC)
  have hderiv (Z : E) (hz : ‖Z‖ ≤ r) : ‖fderiv ℂ f Z‖ ≤ 4 * C * r := by
    have h := CauchyBanach.norm_fderiv_le hR hDiff hM (X := Z) (by linarith only [hz])
    exact h.trans_eq (by field_simp [hr.ne']; ring)
  refine (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderiv ℂ f) ?_ ?_ (mem_closedBall_zero_iff.2 hb) (mem_closedBall_zero_iff.2 ha)
  · intro Z hZ
    have hZ' := (mem_closedBall_zero_iff.1 hZ).trans (show r ≤ 2 * r by linarith)
    exact (hA Z (mem_closedBall_zero_iff.2 hZ')).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  · intro Z hZ
    exact hderiv Z (mem_closedBall_zero_iff.1 hZ)

end Cauchy

end

end CoreLean.WalkLocal
