module

public import CoreLean.WalkClippedVectorSignedSecondL2
public import CoreLean.WalkVectorDirichletSignedMixedL2

@[expose] public section

/-! Unit-stencil gradient rows used by the signed cutoff estimates. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks VecUnits
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

theorem vectorSignedDiff_scale (b : Bool) (a : ℂ) (U : Config N (SequenceAverages.N0 S))
    (ν : Fin 4) (v : Forms) : vectorSignedDiff b a U ν v = a⁻¹ • D1L b U ν v := by
  funext i x
  cases b <;> simp only [vectorSignedDiff_apply, signedDiff, D1L_apply, Dd_true, Dd_false,
    Bool.false_eq_true, ite_true, ite_false, Dfw_scale a, Dbw_scale a, Pi.smul_apply]

/-- The gradient bound at unit stencil spacing, with the normalization of
the undifferentiated local Green operator kept in the coefficient. -/
def ClippedVectorGradientL2Kernel (T : SeqDom) (U : Config N (SequenceAverages.N0 T))
    (P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))) (b : Bool) (ρ C : ℝ) : Prop :=
  ∀ (y p : Bp T) (ν : Fin 4) (J : Form1 N (SequenceAverages.N0 T)),
    SuppIn (↑(Blk T.toDomSeq (T.toDomSeq.sc p.1) p.1) : Set (Site (SequenceAverages.N0 T))) J →
    n2 (restr (↑(Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) : Set (Site (SequenceAverages.N0 T)))
      (D1L b U ν (P J))) ≤ C * Real.exp (-(ρ * T.dF y.1 p.1)) * aB T p * n2 J

/-- Extract the forward unit-stencil row from the local vector estimate. -/
theorem clipped_vector_forward_gradient_row (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ C : ℝ} (hP : ClippedVectorL2Kernel S U P ρ C) :
    ClippedVectorGradientL2Kernel S U P true ρ
      (SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * (3 * S.L)) := by
  classical
  intro y p ν J hJ
  let Y := block(y.1)
  let g (x : Fine) : ℝ := if x ∈ Y then 1 else 0
  have hWt : IsWt (↑Y : Set Fine) g 1 := by
    constructor
    · intro x hx
      change x ∉ Y at hx
      simp [g, hx]
    · intro x
      dsimp only [g]
      split_ifs <;> norm_num
  have hRestr (f : Forms) : HL g f = restr (↑Y : Set Fine) f := by
    funext i x
    by_cases hx : x ∈ Y <;> simp [g, HL_apply, hmul, restr, hx]
  have h0 : SuppIn (↑(block(p.1)) : Set Fine) (0 : Forms) := fun _ _ _ => rfl
  have hD := (hP.single U P y.2 p.2 ν 0 J 0 hJ h0 g (by norm_num) hWt).2
  simp only [map_zero, add_zero, n2_zero, mul_one, hRestr] at hD
  exact hD.trans_eq (by dsimp only [aB]; ring)

/-- A backward local gradient row follows from the forward row by translating
the output block and applying the inverse-link Hilbert–Schmidt bound. -/
theorem clipped_vector_backward_gradient_row (U : Config N (SequenceAverages.N0 S)) (P : Op)
    {ρ C c : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(ρ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (hP : ClippedVectorGradientL2Kernel S U P true ρ C) :
    ClippedVectorGradientL2Kernel S U P false ρ (2 * Real.exp (2 * ρ * (S.L + 4)) * c * C) := by
  intro y p ν J hJ
  have hUnit (b : Bool) (v : Forms) : D1L b U ν v = vectorSignedDiff b 1 U ν v := by
    rw [vectorSignedDiff_scale]
    simp only [inv_one, one_smul]
  have hF (z : Bp S) : n2 (restr (↑(block(z.1)) : Set Fine) (vectorDfw 1 U ν (P J))) ≤
      (C * aB S p * n2 J) * Real.exp (-(ρ * S.dF z.1 p.1)) := by
    have h := hP z p ν J hJ
    rw [hUnit true] at h
    exact h.trans_eq (by ring)
  have h := vector_operator_backward_output_l2 U 1 ν hRM
    (show 0 ≤ C * aB S p * n2 J by have := aB_pos S p; have := n2_nonneg J; positivity)
    hρ hsum (hAd ν) y p (P J) hF
  rw [hUnit false]
  exact h.trans_eq (by ring)


/-- A common coefficient for the two unit-stencil gradient rows, obtained
from the forward Green estimate and the backward transport bound. -/
theorem clipped_vector_signed_gradient_row (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (b : Bool) {ρ C c γ : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hγ₀ : 1 ≤ γ) (hγ₁ : 2 * Real.exp (2 * ρ * (S.L + 4)) * c ≤ γ)
    (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (hsum : ∀ y : Bp S, ∑ p : Bp S, Real.exp (-(ρ * S.dF y.1 p.1)) ≤ c)
    (hAd : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (hP : ClippedVectorL2Kernel S U P ρ C) :
    ClippedVectorGradientL2Kernel S U P b ρ
      (SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * (3 * S.L * γ)) := by
  let B := SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * (3 * S.L)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hF := clipped_vector_forward_gradient_row U P hP
  have hMono {b : Bool} {A : ℝ} (hA : A ≤ B * γ) (hRow : ClippedVectorGradientL2Kernel S U P b ρ A) :
      ClippedVectorGradientL2Kernel S U P b ρ (B * γ) := by
    intro y p ν J hJ
    have hN := n2_nonneg J
    have hp := (aB_pos S p).le
    exact (hRow y p ν J hJ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _)) hp) hN)
  have key : ClippedVectorGradientL2Kernel S U P b ρ (B * γ) := by
    cases b
    · apply hMono (A := 2 * Real.exp (2 * ρ * (S.L + 4)) * c * B)
        ((mul_le_mul_of_nonneg_right hγ₁ hB).trans_eq (by ring))
      exact clipped_vector_backward_gradient_row U P hρ hB hRM hsum hAd hF
    · exact hMono ((le_of_eq (one_mul B).symm).trans
        ((mul_le_mul_of_nonneg_right hγ₀ hB).trans_eq (by ring))) hF
  have he : B * γ = SequenceAverages.a0 S ^ 2 * C * Real.exp (4 * ρ) * (3 * S.L * γ) := by
    dsimp only [B]
    ring
  rwa [he] at key

end WalkLocal
end CoreLean

