module

public import CoreLean.WalkBlockDirichletUniform
public import CoreLean.WalkDirichletProjectionScalarMixed
public import CoreLean.WalkDirichletProjectionScalarBlocks
public import CoreLean.WalkVectorDirichletSizeThreshold

@[expose] public section

/-! Common summation and decay thresholds for the projection kernels. -/

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldDecay SmallFieldBlocks SFBounds BlockCalc

/-- The projection comparison and the vector kernels can use the same
positive decay parameter. Both the summation and spacing requirements
hold once the separation times the block size exceeds a fixed number. -/
theorem exists_walk_projection_size_threshold (L N : ℕ) [NeZero N] (hL : 3 ≤ L) :
    ∃ δ R₀ c : ℝ, 0 < δ ∧ 0 < R₀ ∧ 0 ≤ c ∧
      ∀ S : SeqDom, S.L = L →
        δ ≤ thetaC S N / 4 ∧ δ ≤ 7 / 64 * dsf0 S ∧ δ ≤ dsf1 S N ∧
        (R₀ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
          (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
          0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
          Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 2 ^ 20 ∧
          ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ c) := by
  by_cases he : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨1, 1, 0, zero_lt_one, zero_lt_one, le_rfl, fun S h => (he ⟨S, h⟩).elim⟩
  obtain ⟨T, hT⟩ := he
  let δ := min (thetaC T N / 4) (min (7 / 64 * dsf0 T) (dsf1 T N))
  have hδ₀ := dsf0_pos T
  have hδ₁ := dsf1_pos T N
  have hθ := thetaC_pos T N
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) hδ₁)
  obtain ⟨_, _, R, hR, _, hε⟩ := exists_vector_walk_size_thresholds L hL (b := 0) (c := 0) hδ
  let r := T.toContSeq.r1 1 (δ / 128)
  let R₀ := max r R
  let c := T.toContSeq.c1 1 (δ / 128)
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  refine ⟨δ, R₀, c, hδ, hR.trans_le (le_max_right _ _), hc, ?_⟩
  intro S hS
  have hST : S.L = T.L := hS.trans hT.symm
  have hCont (V : SeqDom) : V.toContSeq.L = V.L := rfl
  have hδS : dsf0 S = dsf0 T := by simp only [dsf0, hST]
  have hθS : thetaC S N = thetaC T N := by
    simp only [thetaC, dsf0, kappaB, CG2, Cv, SFBounds.C2, CTh, CF,
      Csc, Summation.ContSeq.c1, hCont, hST]
  have hδθ : δ ≤ thetaC S N / 4 := by rw [hθS]; exact min_le_left _ _
  have hδS₀ : δ ≤ 7 / 64 * dsf0 S := by
    rw [hδS]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδS₁ : δ ≤ dsf1 S N := by
    rw [dsf1_congr hST]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hδθ, hδS₀, hδS₁, ?_⟩
  intro hRM
  have hr : S.toContSeq.r1 1 (δ / 128) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h : S.toContSeq.r1 1 (δ / 128) = r := by
      simp only [r, Summation.ContSeq.r1, hCont, hST]
    exact h.le.trans ((le_max_left r R).trans hRM)
  have hεS := hε S hS ((le_max_right r R).trans hRM)
  have hrate {a : ℝ} (ha : δ / 128 ≤ a * dsf0 S) :
      (S.toContSeq).r1 a (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hr
    unfold Summation.ContSeq.r1
    rw [one_mul]
    have hL' : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    exact max_le_max le_rfl (div_le_div_of_nonneg_left
      (by rw [hCont]; have := Real.log_nonneg hL'; positivity) (by positivity) ha)
  refine ⟨hrate (by linarith only [hδ, hδS₀]), hrate (by linarith only [hδ, hδS₀]),
    hεS.1, hεS.2, ?_⟩
  intro y
  have h := sum_dB_le S (show 0 < δ / 128 by positivity) hr y
  simpa only [c, Summation.ContSeq.c1, hCont, hST] using h

/-- The clipped vector projection coefficient with its physical
fine-spacing factor left outside the constant. -/
noncomputable def walkClippedProjectionCoefficient (S : SeqDom) (N : ℕ) (A kl c : ℝ) : ℝ :=
  let Cv := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))
  let Cg := Real.sqrt N * max 0 (scalarGradientCoeff S N A (dsf0 S))
  4 * projectionMixedCoefficient S c Cg kl Cv

/-- The common coefficient of the two directed comparisons, before the
physical fine-spacing factor and inverse cube size. -/
noncomputable def walkProjectionDifferenceCoefficient
    (S : SeqDom) (N : ℕ) (A C₁ k kl δ c : ℝ) : ℝ :=
  let Cv₀ := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))
  let Cv₁ := 96 * Cv₀ * S.toContSeq.c1 (7 / 16) (dsf0 S)
  let x := projectionBlockCoefficient S N c Cv₁
  let xl := projectionBlockCoefficient S N c Cv₀
  let b := projectionDifferenceConstant S N A C₁ x xl k kl δ c c
  let bG := projectionMixedCoefficient S c (projectionGlobalGradientCoefficient S N A C₁)
    k (projectionGlobalSourceCoefficient S N)
  let Cg₀ := Real.sqrt N * max 0 (scalarGradientCoeff S N A (dsf0 S))
  let bL := projectionMixedCoefficient S c Cg₀ kl Cv₀
  let ρ := δ / 16
  let L := (S.L : ℝ)
  4 * (b + (16 * L ^ 3 / ρ) *
    (bG + bL * (L ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * c)))

theorem walk_projection_coefficients_congr {S T : SeqDom} (h : S.L = T.L)
    (N : ℕ) (A C₁ k kl δ c : ℝ) :
    walkProjectionDifferenceCoefficient S N A C₁ k kl δ c =
        walkProjectionDifferenceCoefficient T N A C₁ k kl δ c ∧
      walkClippedProjectionCoefficient S N A kl c = walkClippedProjectionCoefficient T N A kl c := by
  have hCont (V : SeqDom) : V.toContSeq.L = V.L := rfl
  have hδ : dsf0 S = dsf0 T := by simp only [dsf0, h]
  have hC (a b : ℝ) : S.toContSeq.c1 a b = T.toContSeq.c1 a b := by
    simp only [Summation.ContSeq.c1, hCont, h]
  have hval (d : ℝ) : scalarValueCoeff S N d = scalarValueCoeff T N d := by
    simp only [scalarValueCoeff, Cv, SFBounds.C2, CTh, CF, Csc, hC, h]
  have hgrad (d : ℝ) : scalarGradientCoeff S N A d = scalarGradientCoeff T N A d := by
    simp only [scalarGradientCoeff, Cg, Cd, SFBounds.C2, CTh, CF, Csc, hC, h]
  constructor
  · simp only [walkProjectionDifferenceCoefficient,
      projectionDifferenceConstant_congr h.symm, projectionBlockCoefficient,
      projectionMixedCoefficient, projectionGlobalGradientCoefficient, projectionGlobalSourceCoefficient,
      scalarFirstGradientCoeff, hval, hgrad, hδ, hC, h]
  · simp only [walkClippedProjectionCoefficient, projectionMixedCoefficient, hval, hgrad, hδ, h]

end WalkLocal
end CoreLean
