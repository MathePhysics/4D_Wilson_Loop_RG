module

public import CoreLean.RetainedDivergenceFixedAdjointHessian
public import CoreLean.RetainedDivergenceFixedAdjointCorrection
public import CoreLean.RetainedDivergenceFixedInputBounds

@[expose] public section

/-! The two Hessian inputs of the transposed linearising derivative. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet RetainedVariational
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

private theorem retainedFixed_layer_add_sub_le (ΩD : Set Torus) (u v w : Rows[ΩD]) :
    retainedLayerOrderThreeNorm ΩD (u + v - w) ≤
      retainedLayerOrderThreeNorm ΩD u + retainedLayerOrderThreeNorm ΩD v + retainedLayerOrderThreeNorm ΩD w := by
  let n := retainedLayerOrderThreeNorm (N := N) ΩD
  have hM : 0 ≤ n u + n v + n w := by
    have := retainedLayerOrderThreeNorm_nonneg ΩD u
    have := retainedLayerOrderThreeNorm_nonneg ΩD v
    have := retainedLayerOrderThreeNorm_nonneg ΩD w
    positivity
  apply (retainedLayerOrderThreeNorm_le ΩD _ hM).2
  intro c
  let a := c.val.ac ^ (-(-3 : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg c.val.ac_pos.le _
  have hU : 1 * a * ‖u c‖ ≤ n u :=
    (retainedLayerOrderThreeNorm_le ΩD u (norm_nonneg _)).1 le_rfl c
  have hV : 1 * a * ‖v c‖ ≤ n v :=
    (retainedLayerOrderThreeNorm_le ΩD v (norm_nonneg _)).1 le_rfl c
  have hW : 1 * a * ‖w c‖ ≤ n w :=
    (retainedLayerOrderThreeNorm_le ΩD w (norm_nonneg _)).1 le_rfl c
  change 1 * a * ‖u c + v c - w c‖ ≤ _
  have h : ‖u c + v c - w c‖ ≤ ‖u c‖ + ‖v c‖ + ‖w c‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_one ha)).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add hU hV) hW

private theorem retainedFixed_layer_norm_zero (ΩD : Set Torus) :
    retainedLayerOrderThreeNorm (N := N) ΩD 0 = 0 := by
  apply le_antisymm _ (retainedLayerOrderThreeNorm_nonneg ΩD _)
  apply (retainedLayerOrderThreeNorm_le ΩD _ le_rfl).2
  intro c
  change 1 * c.val.ac ^ (-(-3 : ℝ)) * ‖(0 : Mat)‖ ≤ 0
  simp

/-- Both adjoint Hessian inputs are linear in the order-star norm on
the small physical ball. The first Landau correction is counted once. -/
theorem retainedDivergence_Hpi_transpose_potential_inputs (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J : Forms) (T : lieForms (n := SequenceAverages.N0 S) hG)
    {a C₀ BT CΔ Cπ : ℝ} (hC₀ : 0 ≤ C₀) (hBT : 0 ≤ BT) (hCπ : 0 ≤ Cπ)
    (ha : landauFieldNorm V (fun _ => 1) T.val ≤ a) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let Ht := retainedLinearisingHpiTranspose hG ΩD V J
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let C := dirichletDeltaPi S hG (retainedFunctionalData ΩD V J)
    let Y := N0 (aC S) hG V T.val
    let n := landauFieldNorm V (fun _ => 1) T.val
    landauValueNorm (fun _ => 1) (-3) (P Y) ≤ C₀ * n^2 →
    (∀ W, retainedLayerOrderThreeNorm ΩD (Ht W) ≤ BT * landauValueNorm (fun _ => 1) (-3) W) →
    retainedLayerOrderThreeNorm ΩD (Ht (Δ T.val)) ≤ CΔ * n →
    retainedLayerOrderThreeNorm ΩD (Ht (C T.val)) ≤ Cπ * n →
    retainedLayerOrderThreeNorm ΩD (Ht (Y + Δ T.val)) ≤ (BT * C₀ * a + CΔ + Cπ) * n ∧
    retainedLayerOrderThreeNorm ΩD (Ht (Y + (Δ - C) T.val)) ≤ (BT * C₀ * a + CΔ + Cπ) * n := by
  intro P Ht Δ C Y n hY hHt hΔ hC
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) T.val
  have hY' : retainedLayerOrderThreeNorm ΩD (Ht Y) ≤ BT * C₀ * a * n := by
    have hP : Ht (P Y) = Ht Y := retainedDivergence_Hpi_transpose_support hG ΩD V J Y
    rw [← hP]
    calc
      _ ≤ BT * landauValueNorm (fun _ => 1) (-3) (P Y) := hHt _
      _ ≤ BT * (C₀ * n^2) := mul_le_mul_of_nonneg_left hY hBT
      _ ≤ BT * (C₀ * (a * n)) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha hn) hC₀) hBT
      _ = _ := by ring
  have hSum := add_le_add (add_le_add hY' hΔ) hC
  refine ⟨?_,?_⟩
  · rw [map_add,show Ht Y + Ht (Δ T.val) = Ht Y + Ht (Δ T.val) - 0 from (sub_zero _).symm]
    refine (retainedFixed_layer_add_sub_le _ _ _ _).trans ?_
    rw [retainedFixed_layer_norm_zero,add_zero]
    exact ((add_le_add hY' hΔ).trans (le_add_of_nonneg_right (mul_nonneg hCπ hn))).trans_eq (by ring)
  · change retainedLayerOrderThreeNorm ΩD (Ht (Y + (Δ T.val - C T.val))) ≤ _
    rw [map_add,map_sub,← add_sub_assoc]
    exact ((retainedFixed_layer_add_sub_le _ _ _ _).trans hSum).trans_eq (by ring)

end

end CoreLean.WalkLocal
