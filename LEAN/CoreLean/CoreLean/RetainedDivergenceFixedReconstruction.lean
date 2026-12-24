module

public import CoreLean.RetainedDivergenceFixedGreen
public import CoreLean.RetainedDivergenceFixedContraction

@[expose] public section

/-! Recover the two physical nonlinear fields from the bounded fixed points. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet SFBounds SmallFieldBlocks
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

theorem retainedDivergenceFixedResponse_field_le (V : Cfg) (β : ℝ) (A : Forms) :
    landauFieldNorm V (fun _ => 1) A ≤ retainedDivergenceFixedResponse V β A := by
  apply le_add_of_nonneg_right
  let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  exact solution_holder_local_norm_nonneg V (fun _ => 1) (fun _ => zero_lt_one) β (-2) _ y

/-- Reversing the sign preserves the physical response norm. -/
theorem retainedDivergenceFixedResponse_neg (V : Cfg) (β : ℝ) (A : Forms) :
    retainedDivergenceFixedResponse V β (-A) = retainedDivergenceFixedResponse V β A := by
  have hD (i : Fin 4 × Fin 4) (x : Fine) :
      Dfw (aC S) V i.1 ((-A) i.2) x = -(Dfw (aC S) V i.1 (A i.2) x) :=
    congrFun (congrFun ((D0L (aC S) V).map_neg (A i.2)) i.1) x
  have h (X Y : Mat) : ‖-X - -Y‖ = ‖X - Y‖ := by
    rw [show -X - -Y = -(X - Y) by abel,norm_neg]
  simp only [retainedDivergenceFixedResponse,retainedDivergenceOperatorGradientNorm,
    landauFieldNorm_neg,landauLocalHolderNorm,hD,norm_neg,Ad_neg,h]

private theorem retainedDivergenceFixedResponse_add_le (V : Cfg) (β : ℝ) (A B : Forms) :
    retainedDivergenceFixedResponse V β (A + B) ≤
      retainedDivergenceFixedResponse V β A + retainedDivergenceFixedResponse V β B := by
  have h : retainedDivergenceFixedResponse V β (A - -B) ≤
      retainedDivergenceFixedResponse V β A + retainedDivergenceFixedResponse V β (-B) :=
    retained_divergence_response_norm_sub_le V (fun _ => 1) (fun _ => zero_lt_one) β A (-B)
  rw [sub_neg_eq_add,retainedDivergenceFixedResponse_neg V β B] at h
  exact h

/-- The order-star and Hölder bounds for reconstruction from either of
the two bounded fixed points. -/
theorem retainedDivergence_reconstruction_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (D : Forms → Rows[ΩD]) (A B : Forms) {β γ a κ BH C m : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hBH : 0 ≤ BH) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (hA : landauFieldNorm V (fun _ => 1) A ≤ a) (hB : landauFieldNorm V (fun _ => 1) B ≤ a)
    (hFixed : retainedDivergenceFixedResponse V β A ≤ C * (γ + landauFieldNorm V (fun _ => 1) B^2))
    (hLift : retainedDivergenceFixedResponse V β B ≤ BH * m)
    (hD : retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (A + B)) ≤ 2 * κ * V[A + B]^2)
    (hH : ∀ ν, retainedDivergenceFixedResponse V β (retainedLinearisingHpi hG ΩD V J ν) ≤
      BH * retainedLinearisingLayerNorm ΩD (fun _ => 1) ν) :
    retainedDivergenceFixedResponse V β (A + B - retainedLinearisingHpi hG ΩD V J (D (A + B))) ≤
      (1 + 4 * κ * BH * a) * (C + (C * a + 1) * BH) * (γ + m) := by
  let n := landauFieldNorm V (fun _ => 1)
  let nr := retainedDivergenceFixedResponse V β
  let H := retainedLinearisingHpi hG ΩD V J
  have hSum : n (A + B) ≤ n A + n B := landauFieldNorm_add_le V _ (fun _ => zero_le_one) A B
  have hA₀ : n A ≤ nr A := retainedDivergenceFixedResponse_field_le V β A
  have hB₀ : n B ≤ nr B := retainedDivergenceFixedResponse_field_le V β B
  have hZ : V[A + B] ≤ n (A + B) := le_max_left _ _
  have hZ₀ := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) (A + B)
  have hZsize : V[A + B] ≤ 2 * a := (hZ.trans hSum).trans (by linarith only [hA,hB])
  have hZn : V[A + B]^2 ≤ 2 * a * (nr A + nr B) := by
    rw [pow_two]
    exact mul_le_mul hZsize ((hZ.trans hSum).trans (add_le_add hA₀ hB₀)) hZ₀ (by positivity)
  have hV : nr (H (D (A + B))) ≤ 4 * κ * BH * a * (nr A + nr B) := by
    calc
      _ ≤ BH * retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (A + B)) := hH _
      _ ≤ BH * (2 * κ * V[A + B]^2) := mul_le_mul_of_nonneg_left hD hBH
      _ ≤ BH * (2 * κ * (2 * a * (nr A + nr B))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZn (by positivity)) hBH
      _ = _ := by ring
  have hBsq : n B^2 ≤ a * (BH * m) := by
    rw [pow_two]
    exact mul_le_mul hB (hB₀.trans hLift) (landauFieldNorm_nonneg V _ (fun _ => zero_le_one) B) ha
  have hBase : nr A + nr B ≤ C * γ + (C * a + 1) * BH * m := by
    calc
      _ ≤ C * (γ + n B^2) + BH * m := add_le_add hFixed hLift
      _ ≤ C * (γ + a * (BH * m)) + BH * m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl γ) hBsq) hC) (le_refl _)
      _ = _ := by ring
  have hBoth : nr (A + B - H (D (A + B))) ≤ (1 + 4 * κ * BH * a) * (nr A + nr B) := by
    have h : nr (A + B - H (D (A + B))) ≤ nr (A + B) + nr (H (D (A + B))) :=
      retained_divergence_response_norm_sub_le V _ (fun _ => zero_lt_one) β _ _
    exact (h.trans (add_le_add (retainedDivergenceFixedResponse_add_le V β A B) hV)).trans_eq (by ring)
  have hC' : 0 ≤ (C * a + 1) * BH := by positivity
  have hEnd : nr A + nr B ≤ (C + (C * a + 1) * BH) * (γ + m) := hBase.trans (by
    nlinarith only [mul_nonneg hC hm,mul_nonneg hC' hγ])
  have hcoef : 0 ≤ 1 + 4 * κ * BH * a := by positivity
  exact (hBoth.trans (mul_le_mul_of_nonneg_left hEnd hcoef)).trans_eq (by ring)

/-- The first reconstructed solution has the prescribed nonlinear
constraint when its fixed point has zero retained average. -/
theorem retainedDivergence_reconstruction_constraint (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (D : Forms → Rows[ΩD]) (A B : Forms) (ν : Rows[ΩD])
    (hA : retainedLinearisingAverage ΩD V A = 0) (hB : retainedLinearisingAverage ΩD V B = ν)
    (hT : retainedLinearisingConstraint ΩD V (A + B - retainedLinearisingHpi hG ΩD V J (D (A + B))) =
      retainedLinearisingAverage ΩD V (A + B)) :
    retainedLinearisingConstraint ΩD V (A + B - retainedLinearisingHpi hG ΩD V J (D (A + B))) = ν := by
  rw [hT,map_add,hA,hB,zero_add]

end

end CoreLean.WalkLocal
