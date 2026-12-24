module

public import CoreLean.RetainedBackgroundFluctuationIdentity
public import CoreLean.RetainedBackgroundLayerAnalytic

@[expose] public section

/-! Holomorphic extension on the physical Lie-valued data chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)

/-- The coordinatewise complex Lie projection on the prescribed data. -/
def retainedBackgroundRowProjection (hG : G.LieInput) : Rows →L[ℂ] Rows :=
  LinearMap.toContinuousLinearMap (piFun hG (LBond S))

theorem retained_background_row_projection_mem (hG : G.LieInput) (B : Rows) :
    ∀ c, retainedBackgroundRowProjection hG B c ∈ G.lieC :=
  fun c => proj_mem hG (B c)

theorem retained_background_row_projection_fix (hG : G.LieInput) (B : Rows)
    (hB : ∀ c, B c ∈ G.lieC) : retainedBackgroundRowProjection hG B = B :=
  funext fun c => RelativeAverage.piProj_self hG (hB c)

/-- The projection can enlarge the row norm by at most `sqrt N`. -/
theorem retained_background_row_projection_norm (hG : G.LieInput) (B : Rows) :
    ‖retainedBackgroundRowProjection hG B‖ ≤ Real.sqrt N * ‖B‖ := by
  have hN := Real.sqrt_nonneg (N : ℝ)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hN (norm_nonneg B))).2
  intro c
  exact (opNorm_proj_le hG (B c)).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (norm_nonneg B)).1 le_rfl c) hN)

/-- Composition with the projection extends an analytic map near
complex Lie data to a full neighborhood of the row space. -/
theorem retained_background_analytic_projected {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (φ : Rows → E) {r R : ℝ} (hR : Real.sqrt N * r ≤ R)
    (hφ : ∀ B : Rows, ‖B‖ < R → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ φ B) :
    ∀ B : Rows, ‖B‖ < r → AnalyticAt ℂ (fun X => φ (retainedBackgroundRowProjection hG X)) B := by
  intro B hB
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (NeZero.pos N))
  have hP := (retained_background_row_projection_norm hG B).trans_lt (mul_lt_mul_of_pos_left hB hN)
  exact (hφ _ (hP.trans_le hR) (retained_background_row_projection_mem hG B)).comp_of_eq
    ((retainedBackgroundRowProjection hG).analyticAt B) rfl

end

end CoreLean.RetainedVariational
