module

public import CoreLean.WalkDirichletProjectionBounds
public import CoreLean.WalkDirichletProjectionUniform

@[expose] public section

/-! Fine-spacing normalization for the two derivatives of the scalar projection. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFLocal
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

/-- The coefficient of the normalized forward derivative of the global
scalar Green operator. -/
noncomputable def projectionGlobalGradientCoefficient (S : SeqDom) (N : ℕ) (A C₁ : ℝ) : ℝ :=
  Real.sqrt N * (96 * scalarFirstGradientCoeff S N A (dsf0 S) C₁ *
    (S.toContSeq).c1 (7 / 16) (dsf0 S))

/-- The coefficient of the normalized source derivative of the global
scalar Green operator. -/
noncomputable def projectionGlobalSourceCoefficient (S : SeqDom) (N : ℕ) : ℝ :=
  let δ := dsf0 S
  let b := Real.sqrt N * max 0 (scalarValueCoeff S N δ)
  let c := (S.toContSeq).c1 (7 / 16) δ
  let d := Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * δ))
  b * Real.exp (4 * (7 / 8 * δ)) +
    (96 * b * c) * d * b * (S.L : ℝ) ^ 2 * Real.exp (2 * (7 / 32 * δ))

/-- If the scalar remainder ratio is at most one half, the backward
source coefficient is uniformly bounded after dividing out the square
of the fine spacing. -/
theorem scalarSourceGradientCoeff_le_uniform (S : SeqDom) (N : ℕ) {α C₁ C₂ : ℝ}
    (hsmall : 48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2) :
    scalarSourceGradientCoeff S N α C₁ C₂ ≤
      SequenceAverages.a0 S ^ 2 * projectionGlobalSourceCoefficient S N := by
  let δ := dsf0 S
  let a := SequenceAverages.a0 S
  let b := Real.sqrt N * max 0 (scalarValueCoeff S N δ)
  let c := (S.toContSeq).c1 (7 / 16) δ
  let k := Cw S N δ α C₁ C₂ / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let d := Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * δ))
  let E := Real.exp (-(7 / 32 * δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2)))
  have ha : 0 < a := SequenceAverages.a0_pos S
  have hδ : 0 < δ := dsf0_pos S
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hr : r ≤ 1 / 2 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hp : 0 < 1 - r := by linarith only [hr]
  have hmain : 48 * b * c / (1 - r) ≤ 96 * b * c := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hb hc)]
  have hE : E ≤ Real.exp (2 * (7 / 32 * δ)) := by
    apply Real.exp_le_exp.mpr
    have h : 0 ≤ (7 / 32 * δ) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) := by positivity
    linarith only [h]
  calc
    scalarSourceGradientCoeff S N α C₁ C₂ =
        a ^ 2 * (b * Real.exp (4 * (7 / 8 * δ)) +
          (48 * b * c / (1 - r)) * d * b * (S.L : ℝ) ^ 2 * E) := by
      unfold scalarSourceGradientCoeff
      dsimp only [a, b, c, r, k, d, E, δ]
      have ha' := ha.ne'
      dsimp only [a] at ha'
      field_simp
    _ ≤ _ := by
      change _ ≤ a ^ 2 * (b * Real.exp (4 * (7 / 8 * δ)) +
        (96 * b * c) * d * b * (S.L : ℝ) ^ 2 * Real.exp (2 * (7 / 32 * δ)))
      have hleft : 0 ≤ 48 * b * c / (1 - r) := by positivity
      gcongr

/-- The forward global coefficient is bounded at the upper field strength
using the same scalar remainder threshold. -/
theorem projectionGlobalGradientCoeff_le_uniform (S : SeqDom) (N : ℕ) {α A C₁ C₂ : ℝ}
    (hα : α ≤ A)
    (hsmall : 48 * (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2) :
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM) * c
    (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
        (48 * scalarFirstGradientCoeff S N α (dsf0 S) C₁ * c / (1 - r)) ≤
      SequenceAverages.a0 S ^ 2 * projectionGlobalGradientCoefficient S N A C₁ := by
  dsimp only
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C₁ C₂ / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hr : r ≤ 1 / 2 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hp : 0 < 1 - r := by linarith only [hr]
  have hδ := dsf0_pos S
  have hc' : 0 ≤ S.toContSeq.c1 (1 / 2) (dsf0 S) := by
    unfold Summation.ContSeq.c1
    positivity
  have h₂ : 0 ≤ SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold SFBounds.C2 SFLocal.Ksf CTh CF Csc
    positivity
  have hgrad : scalarGradientCoeff S N α (dsf0 S) ≤ scalarGradientCoeff S N A (dsf0 S) := by
    unfold scalarGradientCoeff Cg
    gcongr <;> first | exact h₂ | unfold Csc; positivity
  have h₁ : scalarFirstGradientCoeff S N α (dsf0 S) C₁ ≤
      scalarFirstGradientCoeff S N A (dsf0 S) C₁ := by
    unfold scalarFirstGradientCoeff
    exact add_le_add (max_le_max le_rfl hgrad) le_rfl
  have hnon := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C₁
  have hmain : 48 * scalarFirstGradientCoeff S N α (dsf0 S) C₁ * c / (1 - r) ≤
      96 * scalarFirstGradientCoeff S N A (dsf0 S) C₁ * c := by
    apply (div_le_iff₀ hp).mpr
    have hh := mul_le_mul_of_nonneg_left hr (mul_nonneg hnon hc)
    have hB : 0 ≤ 96 * c * (1 - r) := by positivity
    nlinarith only [hh, mul_le_mul_of_nonneg_left h₁ hB]
  have h := mul_le_mul_of_nonneg_left hmain
    (by positivity : 0 ≤ SequenceAverages.a0 S ^ 2 * Real.sqrt N)
  unfold projectionGlobalGradientCoefficient
  convert h using 1
  ring

end WalkLocal
end CoreLean
