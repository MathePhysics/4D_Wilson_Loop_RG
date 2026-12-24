module

public import CoreLean.RetainedDivergenceFixedReconstruction
public import CoreLean.RetainedDivergenceFixedAnalytic

@[expose] public section

/-! Fixed points from the order-star and Hölder response estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete SmallFieldBlocks SFBounds Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The physical fixed point obeys both the order-star and the Hölder
bound once the body of its Green response is of quadratic order. -/
theorem retainedDivergence_bounded_fixed_response (hG : G.LieInput) (V : Cfg)
    (f : Lie[hG] → Lie[hG]) (F B : Lie[hG]) {β γ a C C_F : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 < a) (hC : 0 ≤ C) (hCF : 0 ≤ C_F)
    (hCap : 16 * C * a ≤ 1)
    (hA : AnalyticOnNhd ℂ f {A | landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a})
    (hQuad : ∀ A : Lie[hG], landauFieldNorm V (fun _ => 1) A.val ≤ 4 * a →
      retainedDivergenceFixedResponse V β (f A).val ≤ C * landauFieldNorm V (fun _ => 1) A.val^2)
    (hF : retainedDivergenceFixedResponse V β F.val ≤ C_F * γ) (hSmall : C_F * γ ≤ a / 4)
    (hB : landauFieldNorm V (fun _ => 1) B.val ≤ a) :
    ∃ W : Lie[hG],
      RetainedDivergenceFixedOnBall hG V a (fun A => (F - f (A + B)).val) W.val ∧
      retainedDivergenceFixedResponse V β W.val ≤
        (C_F + 2 * C * (2 * a * (C_F + C) + 1)) * (γ + landauFieldNorm V (fun _ => 1) B.val^2) := by
  let n := landauFieldNorm V (fun _ => 1)
  let nr := retainedDivergenceFixedResponse V β
  have hFn : n F.val ≤ C_F * γ := (retainedDivergenceFixedResponse_field_le V β F.val).trans hF
  have hf (A : Lie[hG]) (hA' : n A.val ≤ 4 * a) : n (f A).val ≤ C * n A.val^2 :=
    (retainedDivergenceFixedResponse_field_le V β (f A).val).trans (hQuad A hA')
  obtain ⟨W,hW,hWbound⟩ := retainedDivergence_fixed_on_field_ball hG V f F B ha hC hCap hA hf
    (hFn.trans hSmall) hB
  refine ⟨W,hW,?_⟩
  have hWn : n W.val ≤ a := hW.2.2.2.1
  have hFix : (F - f (W + B)).val = W.val := by
    have h := hW.2.2.2.2.2
    rwa [retainedLieProjection_self hG W] at h
  have hn (X : Lie[hG]) : 0 ≤ n X.val := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) X.val
  have hNB : n ((W + B).val) ≤ n W.val + n B.val :=
    landauFieldNorm_add_le V _ (fun _ => zero_le_one) W.val B.val
  have hSize : n ((W + B).val) ≤ 4 * a := hNB.trans (by linarith only [hWn,hB,ha])
  have hW₀ : n W.val ≤ 2 * (C_F + C) * (γ + n B.val^2) := by
    refine hWbound.trans ((mul_le_mul_of_nonneg_left
      (add_le_add hFn (le_refl (C * n B.val^2))) (by norm_num)).trans ?_)
    nlinarith only [mul_nonneg hCF (sq_nonneg (n B.val)),mul_nonneg hC hγ]
  have hQ : n ((W + B).val)^2 ≤ 2 * (a * n W.val + n B.val^2) := by
    have hs := pow_le_pow_left₀ (hn (W + B)) hNB 2
    have hw : n W.val^2 ≤ a * n W.val := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hWn (hn W)
    exact hs.trans (by nlinarith only [hw,sq_nonneg (n W.val - n B.val)])
  have hG : nr ((F - f (W + B)).val) ≤ nr F.val + nr (f (W + B)).val :=
    retained_divergence_response_norm_sub_le V _ (fun _ => zero_lt_one) β _ _
  have h₁ : nr W.val ≤ C_F * γ + C * n ((W + B).val)^2 := by
    rw [← hFix]
    exact hG.trans (add_le_add hF (hQuad (W + B) hSize))
  have h₂ : nr W.val ≤ C_F * γ + 2 * C * (a * n W.val + n B.val^2) := by
    have h := h₁.trans (add_le_add (le_refl (C_F * γ)) (mul_le_mul_of_nonneg_left hQ hC))
    exact h.trans_eq (by ring)
  have hBW : a * n W.val ≤ a * (2 * (C_F + C) * (γ + n B.val^2)) :=
    mul_le_mul_of_nonneg_left hW₀ ha.le
  have hFinal := h₂.trans (add_le_add (le_refl (C_F * γ))
    (mul_le_mul_of_nonneg_left (add_le_add hBW (le_refl _)) (by positivity : 0 ≤ 2 * C)))
  refine hFinal.trans ?_
  calc
    _ ≤ C_F * (γ + n B.val^2) +
        2 * C * (a * (2 * (C_F + C) * (γ + n B.val^2)) + (γ + n B.val^2)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hCF)
        (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (le_add_of_nonneg_left hγ)) (by positivity))
    _ = _ := by ring

end

end CoreLean.WalkLocal
