module

public import CoreLean.SequenceOperators
public import CoreLean.RealPoints
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RegionalLevelData
public import CoreLean.RetainedGaugeTruncation
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIo: real points on a weighted box

An identity between two functions of `X : ι → Mat` (`ι` finite) which are holomorphic at the points of the weighted box
`{X | w_i‖X_i‖ < r}` with values in `𝔤^c`, and which agree at its real points, holds at all its points with values in
`𝔤^c` (`lem:real-points`(i), `real_points_i`): composed with the projection `P` onto `𝔤^c`, both functions are
holomorphic on the open convex set `P⁻¹(box)`, and the real points of that set are those of the box.
* `extend_real_identity_weighted`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The identity by real points on a weighted box.** -/
theorem extend_real_identity_weighted (hG : G.LieInput) (hGc : IsClosed G.mats) {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {r : ℝ} (hr : 0 < r) (F H : (ι → Mat) → E)
    (hF : ∀ X : ι → Mat, (∀ i, w i * ‖X i‖ < r) → (∀ i, X i ∈ G.lieC) → AnalyticAt ℂ F X)
    (hH : ∀ X : ι → Mat, (∀ i, w i * ‖X i‖ < r) → (∀ i, X i ∈ G.lieC) → AnalyticAt ℂ H X)
    (hReal : ∀ X : ι → Mat, (∀ i, w i * ‖X i‖ < r) → (∀ i, X i ∈ G.lie) → F X = H X) :
    ∀ X : ι → Mat, (∀ i, w i * ‖X i‖ < r) → (∀ i, X i ∈ G.lieC) → F X = H X := by
  let P : (ι → Mat) →L[ℂ] (ι → Mat) := LinearMap.toContinuousLinearMap (piFun hG ι)
  have hP : ∀ X i, P X i ∈ G.lieC := fun X i => proj_mem hG _
  have hFix : ∀ X : ι → Mat, (∀ i, X i ∈ G.lieC) → P X = X := fun X hX => by
    funext i; exact piProj_self hG (hX i)
  let D : Set (ι → Mat) := {X | ∀ i, w i * ‖P X i‖ < r}
  have hD : IsOpen D := by
    have : D = ⋂ i, {X : ι → Mat | w i * ‖P X i‖ < r} := by ext X; simp [D]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_const.mul ((continuous_apply i).comp P.continuous).norm) continuous_const
  have hDc : Convex ℝ D := by
    have : D = ⋂ i, {X : ι → Mat | w i * ‖P X i‖ < r} := by ext X; simp [D]
    rw [this]
    refine convex_iInter fun i => ?_
    intro X hX Y hY a b ha hb hab
    simp only [mem_setOf_eq] at hX hY ⊢
    have hlin : P (a • X + b • Y) i = a • P X i + b • P Y i := by
      rw [map_add, P.map_smul_of_tower, P.map_smul_of_tower]; rfl
    rw [hlin]
    calc w i * ‖a • P X i + b • P Y i‖ ≤ w i * (a * ‖P X i‖ + b * ‖P Y i‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hw i)
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * (w i * ‖P X i‖) + b * (w i * ‖P Y i‖) := by ring
      _ < a * r + b * r := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hX ha') (mul_le_mul_of_nonneg_left hY.le hb)
          · subst ha'
            have hb1 : b = 1 := by linarith
            subst hb1
            simp only [zero_mul, zero_add, one_mul]
            exact hY
      _ = r := by rw [← add_mul, hab, one_mul]
  let V : Set (ι → Mat) := D ∩ {X | ∀ i, X i ∈ G.lie}
  have hVo : ∀ Z₀ ∈ V, ∃ ε > 0, ∀ Z, (∀ i, Z i ∈ G.lie) → ‖Z - Z₀‖ < ε → Z ∈ V := by
    intro Z₀ hZ₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD Z₀ hZ₀.1
    exact ⟨ε, hε, fun Z hZ hd => ⟨hball (by rw [mem_ball, dist_eq_norm]; exact hd), hZ⟩⟩
  have h0 : (0 : ι → Mat) ∈ V := ⟨fun i => by simp only [map_zero, Pi.zero_apply, norm_zero, mul_zero]; exact hr,
    fun _ => G.zero_mem_lie⟩
  have hDiff : DifferentiableOn ℂ (fun X => F (P X) - H (P X)) D := by
    intro X hX
    have hPX : ∀ i, w i * ‖P X i‖ < r := hX
    have h1 : AnalyticAt ℂ (fun X => F (P X)) X := (hF (P X) hPX (hP X)).comp (P.analyticAt X)
    have h2 : AnalyticAt ℂ (fun X => H (P X)) X := (hH (P X) hPX (hP X)).comp (P.analyticAt X)
    exact (h1.sub h2).differentiableAt.differentiableWithinAt
  have hzero : ∀ Z ∈ V, (fun X => F (P X) - H (P X)) Z = 0 := by
    intro Z hZ
    have hfix : P Z = Z := hFix Z fun i => G.lie_subset_lieC (hZ.2 i)
    have hZD : ∀ i, w i * ‖Z i‖ < r := by intro i; have := hZ.1 i; rwa [hfix] at this
    simp only [hfix, hReal Z hZD hZ.2, sub_self]
  intro X hX hXl
  have hXD : X ∈ D := by intro i; rw [hFix X hXl]; exact hX i
  have h := RealPoints.real_points_i G hGc hD hDc inter_subset_left (fun Z hZ => hZ.2) hVo ⟨0, h0⟩ hDiff hzero
    X hXD hXl
  have hfix := hFix X hXl
  simp only [hfix, sub_eq_zero] at h
  exact h

end RetainedSmallField
end CoreLean

end
