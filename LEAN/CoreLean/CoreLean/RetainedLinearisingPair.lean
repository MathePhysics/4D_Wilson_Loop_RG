import CoreLean.RetainedLinearisingPairDerivatives
import CoreLean.RetainedConstraintRemainder

/-! The physical linearising transformation from the weighted bound of H. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

private theorem retainedLinearising_local_of_weighted (ΩD : Set Torus) (θ : ℝ) (y : Bp S)
    (ν : Rows[ΩD]) {M : ℝ} (hM : 0 ≤ M)
    (h : retainedLinearisingLayerNorm ΩD (fun z => Real.exp (θ * dB S z y)) ν ≤ M)
    (c : Layer[ΩD]) : c.val.ac * ‖ν c‖ ≤ M * Real.exp (-(θ * dB S (layerInitialCenter c.val) y)) := by
  have hRow := (retainedLinearisingLayerNorm_le ΩD _ _ hM).1 h c
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, mul_assoc] at hRow
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact hRow

private theorem retainedLinearising_constant_bounds {B κ κ' q : ℝ}
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hq : 0 ≤ q) :
    let C := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 36 * q)
    (2 * κ * B ≤ C) ∧ (6 * κ' ≤ C) ∧
      κ' * (2 * κ * B + 18 * κ' * B + 36 * q) ≤ C := by
  intro C
  have h₁ : 2 * κ * B ≤ (1 + B) * (2 * κ) := by
    calc
      _ = B * (2 * κ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₂ : 18 * κ' * B ≤ (1 + B) * (18 * κ') := by
    calc
      _ = B * (18 * κ') := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₃ : 36 * q ≤ (1 + B) * (36 * q) := le_mul_of_one_le_left (by positivity) (by linarith)
  have h₄ : 1 ≤ (1 + κ') * (1 + B) := one_le_mul₀ (by linarith) (by linarith)
  have h₅ : (1 + B) * (2 * κ) ≤ C := by
    dsimp only [C]
    calc
      _ ≤ (1 + B) * (2 * κ + 18 * κ' + 36 * q) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨h₁.trans h₅, ?_, ?_⟩
  · exact (show 6 * κ' ≤ 2 * κ + 18 * κ' + 36 * q by linarith).trans
      (le_mul_of_one_le_left (by positivity) h₄)
  · have h := add_le_add (add_le_add h₁ h₂) h₃
    simp only [← mul_add] at h
    calc
      _ ≤ κ' * ((1 + B) * (2 * κ + 18 * κ' + 36 * q)) := mul_le_mul_of_nonneg_left h hκ'
      _ ≤ _ := by dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem retainedLinearisingPairAt_of_remainder (ΩD : Set Torus) {U : Cfg} (H : Rows[ΩD] →ₗ[ℂ] Forms)
    {B θ δ c₄ c₄''' C₂ C₃ C_Q C_K : ℝ} (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8)
    (hc₄ : 0 < c₄) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hH : RetainedLinearisingHBound ΩD U H B θ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ c₄''' C₂ C₃ C_Q C_K) :
    ∃ D, RetainedLinearisingPairAt ΩD U H B θ c₄ ((C₂ + 1) * (S.L : ℝ)^2)
      ((C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ) D := by
  let P := retainedLinearisingData ΩD H (zero_le_one.trans hB) hθ.le hθδ hc₄ hC₂ hC₃ hH hR
  let X := retainedLinearisingFineScale (N := N) S
  let Y := retainedLinearisingLayerScale (N := N) ΩD
  let D := retainedLinearisingFixedPoint ΩD P
  let q : ℝ := 2 * (S.L : ℝ) / c₄
  let C := (1 + P.κ') * (1 + P.B) * (2 * P.κ + 18 * P.κ' + 36 * q)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  obtain ⟨hC₁, hC₂', hC₃'⟩ := retainedLinearising_constant_bounds P.B_nonneg P.κ_nonneg P.κ'_nonneg hq
  have hCform : C = (1 + P.κ') * (1 + B) * (2 * P.κ + 18 * P.κ' + 72 * S.L / c₄) := by
    change _ = (1 + P.κ') * (1 + P.B) * (2 * P.κ + 18 * P.κ' + 72 * S.L / c₄)
    dsimp only [C, q]
    ring
  have hSpec (A : Forms) (hA : V[A] ≤ P.a₃) := retainedLinearisingFixedPoint_spec ΩD H hB hθ.le hθδ hc₄ hC₂ hC₃ hH hR A hA
  have hT (A : Forms) (hA : V[A] ≤ P.a₃) : X (A - H (D A)) = P.T (X A) := by
    have hA' : ‖X A‖ ≤ P.a₃ := by rw [retainedLinearisingFineScale_norm]; exact hA
    change X (A - H (Y.symm (P.extendedFix (X A)))) = X A - X (H (Y.symm (P.fix (X A))))
    rw [P.extendedFix_eq hA', map_sub]
  have hstar (ν : Rows[ΩD]) : landauFieldNorm U (fun _ => 1) (X.symm (P.H ν)) ≤ B * ‖ν‖ := by
    change landauFieldNorm U (fun _ => 1) (X.symm (X (H (Y.symm ν)))) ≤ _
    rw [X.symm_apply_apply, ← show ‖Y (Y.symm ν)‖ = ‖ν‖ by rw [Y.apply_symm_apply],
      retainedLinearisingLayerScale_norm]
    exact hH _ (retainedLinearisingWeight_one θ hθ.le) _
  have hdir (A : Forms) (hA : V[A] ≤ P.a₃) (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (Z : Forms) :=
    retainedLinearisingFixedPoint_direction_bounds ΩD H hB hθ.le hθδ hc₄ hC₂ hC₃ hH hR A hA w hw Z
  refine ⟨D, ⟨fun A hA => (hSpec A hA).1,
    fun A hA => ⟨(hSpec A hA).2.1.1, (hSpec A hA).2.1.2.1⟩, fun A hA => (hSpec A hA).2.2.1, ?_,
    fun A hA => (hSpec A hA).2.1.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro A hA c hc
    rw [(hSpec A hA).2.1.2.1, hR.zero_layer c _ hc]
  · intro hQH A hA
    rw [retainedLinearisingConstraint, ← (hSpec A hA).2.1.2.1, map_sub, hQH, sub_add_cancel]
  · intro A hA
    have ha : ‖X A‖ ≤ P.a₃ := by rw [retainedLinearisingFineScale_norm]; exact hA
    change landauFieldNorm U (fun _ => 1) ((A - H (D A)) - A) ≤ _ ∧ V[A - H (D A)] ≤ _
    have h₁ : ((A - H (D A)) - A) = -H (D A) := by abel
    rw [h₁, landauFieldNorm_neg, ← hCform, ← retainedLinearisingFineScale_norm (A - H (D A)), hT A hA]
    refine ⟨?_, ?_⟩
    · have h := (hH _ (retainedLinearisingWeight_one θ hθ.le) _).trans
        (mul_le_mul_of_nonneg_left ((hSpec A hA).2.1.2.2) P.B_nonneg)
      refine h.trans ?_
      calc
        _ = (2 * P.κ * P.B) * V[A]^2 := by change B * (2 * P.κ * V[A]^2) = _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _)
    · simpa only [retainedLinearisingFineScale_norm] using (P.norm_T_le ha).2
  · intro A hA A' hA' hEq
    have hd : D A = D A' := by rw [(hSpec A hA).2.1.2.1, (hSpec A' hA').2.1.2.1, hEq]
    rw [hd] at hEq
    exact sub_right_cancel hEq
  · intro A hA
    let star := fun Z : Forms => landauFieldNorm U (fun _ => 1) (X.symm Z)
    have hs₀ (Z : Forms) : ‖Z‖ ≤ star Z := by
      dsimp only [star]; rw [← X.apply_symm_apply Z, retainedLinearisingFineScale_norm]
      exact le_max_left _ _
    have hs₁ (Z W : Forms) : star (Z + W) ≤ star Z + star W := by
      dsimp only [star]; rw [map_add]; exact landauFieldNorm_add_le U _ (fun _ => zero_le_one) _ _
    have ha : ‖X A‖ ≤ P.a₃ / 4 := by rw [retainedLinearisingFineScale_norm]; exact hA
    obtain ⟨Z, hz, htz, hVz, hSz⟩ := P.linearising_surjective star hstar hs₁ hs₀ ha
    let A' := X.symm Z
    have hXZ : X A' = Z := X.apply_symm_apply Z
    rw [← hXZ, retainedLinearisingFineScale_norm] at hz
    refine ⟨A', hz, X.injective ?_, ?_, ?_⟩
    · rw [hT A' hz, hXZ]; exact htz
    · simpa only [← hXZ, retainedLinearisingFineScale_norm] using hVz
    · simpa only [star, X.symm_apply_apply] using hSz
  · intro A hA w hw Z
    exact ⟨(hdir A hA w hw Z).1, (hdir A hA w hw Z).2.1⟩
  · intro A hA y Z hy c
    let w (z : Bp S) := Real.exp (θ * dB S z y)
    have hw : landauWeightOfRate θ w := retainedLinearisingLocalWeight θ hθ.le y
    have hin := retainedLinearisingLocalWeight_input θ y Z hy
    have hV := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
    have hD := hdir A hA w hw Z
    have hp : 0 ≤ vectorBlockSpacing S y.val * ‖Z‖ := mul_nonneg (vectorBlockSpacing_pos S y.val).le (norm_nonneg _)
    have hD₁ := hD.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC₂' hV) hin
      (retainedLinearisingValue_nonneg w (fun _ => (hw.1 _).le) Z) (by dsimp only [C]; positivity [P.κ_nonneg, P.κ'_nonneg, P.B_nonneg]))
    have hD₃ := hD.2.2.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC₃' (sq_nonneg _)) hin
      (retainedLinearisingValue_nonneg w (fun _ => (hw.1 _).le) Z) (by dsimp only [C]; positivity [P.κ_nonneg, P.κ'_nonneg, P.B_nonneg]))
    have hC₀ : 0 ≤ C := by dsimp only [C]; positivity [P.κ_nonneg, P.κ'_nonneg, P.B_nonneg]
    refine ⟨(retainedLinearising_local_of_weighted ΩD θ y _ (mul_nonneg (mul_nonneg hC₀ hV) hp) hD₁ c).trans_eq ?_,
      (retainedLinearising_local_of_weighted ΩD θ y _ (mul_nonneg (mul_nonneg hC₀ (sq_nonneg _)) hp) hD₃ c).trans_eq ?_⟩ <;>
      rw [← hCform] <;> ring

/-- The linearising transformation on the physical regular-pair chart. -/
theorem retained_linearising_pair (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    RetainedLinearisingPairTheorem G L := by
  obtain ⟨a, c₄, c₄''', C₂, C₃, C_Q, C_K, ha, hc₄, hc₄''', hηε, hC₂, hC₃, hC_Q, hC_K, hR⟩ :=
    retained_constraint_remainder G hGc hconn L hL
  refine ⟨a, c₄, C₂ + 1, C₃ + 1, ha, hc₄, by positivity, by positivity, ?_⟩
  intro S hSL hm hRdom hRM ΩD hWide U α₀ εp hα₀ hεp hU hReg hPlaq X α₁ δ hα₁ hδ hXc hX hSmall hεp' hα₁'
    B θ hB hθ hθδ V H hH
  have hRem := hR S hSL hm hRdom hRM ΩD hWide U α₀ εp hα₀ hεp hU hReg hPlaq X α₁ δ hα₁ hδ hXc hX hSmall hεp' hα₁'
  exact retainedLinearisingPairAt_of_remainder ΩD H hB hθ hθδ hc₄ hC₂ hC₃ hH hRem

end

end CoreLean.WalkLocal
