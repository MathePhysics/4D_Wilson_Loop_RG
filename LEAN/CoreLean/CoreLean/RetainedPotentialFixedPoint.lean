module

public import CoreLean.RetainedPotentialCubic

@[expose] public section

/-! The Taylor orders transported through the physical linearising equation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete BlockFormDirichlet PotentialOrders
open Metric Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

private theorem retainedPotential_small_lie_ball (hG : G.LieInput) {a₃ : ℝ} (ha₃ : 0 < a₃) :
    ∃ r : ℝ, 0 < r ∧ ∀ A : Lie[hG], ‖A‖ < r → V[A.val] < a₃ := by
  let L := (retainedLinearisingFineScale (N := N) S).toContinuousLinearMap
  refine ⟨a₃ / (‖L‖ + 1),div_pos ha₃ (by positivity),?_⟩
  intro A hA
  have h := (lt_div_iff₀ (show 0 < ‖L‖ + 1 by positivity)).1 hA
  have hv := retainedPotential_fine_norm_le A.val
  change V[A.val] ≤ ‖L‖ * ‖A‖ at hv
  exact hv.trans_lt (by nlinarith only [h,norm_nonneg A])

theorem retainedPotential_id_order (hG : G.LieInput) :
    Order (fun A : Lie[hG] => A.val) 1 :=
  ⟨1,1,zero_le_one,one_pos,fun A _ => by simp⟩

theorem retainedPotential_D_order (hG : G.LieInput) (ΩD : Set Torus) (D : Forms → Rows[ΩD])
    {C₅ a₃ : ℝ} (hC₅ : 0 ≤ C₅) (ha₃ : 0 < a₃)
    (hD : ∀ A : Lie[hG], V[A.val] < a₃ →
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤ C₅ * V[A.val]^2) :
    Order (fun A : Lie[hG] => D A.val) 2 := by
  let X := (retainedLinearisingFineScale (N := N) S).toContinuousLinearMap
  let Y := (retainedLinearisingLayerScale (N := N) ΩD).symm.toContinuousLinearMap
  obtain ⟨r,hr,hSmall⟩ := retainedPotential_small_lie_ball hG ha₃
  refine ⟨‖Y‖ * C₅ * ‖X‖^2,r,by positivity,hr,?_⟩
  intro A hA
  have hD' := hD A (hSmall A hA)
  have hF := retainedPotential_fine_norm_le A.val
  have hV := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A.val
  calc
    ‖D A.val‖ ≤ ‖Y‖ * retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) :=
      retainedPotential_layer_norm_le ΩD (D A.val)
    _ ≤ ‖Y‖ * (C₅ * V[A.val]^2) := mul_le_mul_of_nonneg_left hD' (norm_nonneg Y)
    _ ≤ ‖Y‖ * (C₅ * (‖X‖ * ‖A‖)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV hF 2) hC₅) (norm_nonneg Y)
    _ = (‖Y‖ * C₅ * ‖X‖^2) * ‖A‖^2 := by ring

theorem retainedPotential_T_orders (hG : G.LieInput) {ΩD : Set Torus}
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD])
    (hD : Order (fun A : Lie[hG] => D A.val) 2) :
    let T := fun A : Lie[hG] => A.val - H (D A.val)
    Order T 1 ∧ Order (fun A => T A - A.val) 2 ∧ Order (fun A => T A + A.val) 1 := by
  intro T
  let L := H.toContinuousLinearMap
  have hHD := hD.clm L (norm_nonneg L) L.le_opNorm
  have hId := retainedPotential_id_order (S := S) hG
  have hNeg : Order (fun A : Lie[hG] => -H (D A.val)) 2 := hHD.neg
  have hT : Order T 1 := by simpa only [T,sub_eq_add_neg] using hId.add hNeg.of_succ
  have hM : Order (fun A => T A - A.val) 2 := by
    have hEq : (fun A => T A - A.val) = fun A : Lie[hG] => -H (D A.val) := by
      funext A
      dsimp only [T]
      abel
    rw [hEq]
    exact hNeg
  exact ⟨hT,hM,hT.add hId⟩

/-- The physical cubic part of the fixed point has the third order. -/
theorem retainedPotential_D3_order (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) {a₃ : ℝ} (ha₃ : 0 < a₃)
    (hD : Order (fun A : Lie[hG] => D A.val) 2)
    (hEq : ∀ A : Lie[hG], V[A.val] < a₃ → D A.val = retainedConstraintRemainder ΩD U (A.val - H (D A.val)))
    (hC : Order (retainedConstraintCubic ΩD U) 3)
    (hQ : ∀ A B : Forms, retainedConstraintQuadratic ΩD U A B = retainedConstraintQuadratic ΩD U B A) :
    Order (fun A : Lie[hG] => D A.val - retainedConstraintQuadratic ΩD U A.val A.val) 3 := by
  let T (A : Lie[hG]) := A.val - H (D A.val)
  let B₂ := retainedConstraintQuadraticL ΩD U
  let F (A : Lie[hG]) := retainedConstraintCubic ΩD U (T A) + B₂ (T A - A.val) (T A + A.val)
  obtain ⟨⟨C,r,hC₀,hr,hT⟩,hTm,hTp⟩ := retainedPotential_T_orders hG H D hD
  have hF : Order F 3 := D3_order (B2 := fun A B => B₂ A B) hC hC₀ hr
    (fun A hA => by simpa only [pow_one] using hT A hA) hTm hTp (norm_nonneg B₂) B₂.le_opNorm₂
  obtain ⟨K,ρ,hK,hρ,hBound⟩ := hF
  obtain ⟨r',hr',hSmall⟩ := retainedPotential_small_lie_ball hG ha₃
  refine ⟨K,min ρ r',hK,lt_min hρ hr',?_⟩
  intro A hA
  have h₁ : ‖A‖ < ρ := hA.trans_le (min_le_left _ _)
  have h₂ : V[A.val] < a₃ := hSmall A (hA.trans_le (min_le_right _ _))
  have hF_eq : F A = D A.val - retainedConstraintQuadratic ΩD U A.val A.val := by
    change retainedConstraintRemainder ΩD U (T A) - B₂ (T A) (T A) +
      B₂ (T A - A.val) (T A + A.val) = D A.val - B₂ A.val A.val
    have hFix : D A.val = retainedConstraintRemainder ΩD U (T A) := hEq A h₂
    have hSym : B₂ A.val (T A) = B₂ (T A) A.val := hQ A.val (T A)
    rw [hFix]
    simp only [map_sub,sub_apply,map_add,hSym]
    abel
  change ‖D A.val - retainedConstraintQuadratic ΩD U A.val A.val‖ ≤ K * ‖A‖^3
  rw [← hF_eq]
  exact hBound A h₁

end

end CoreLean.WalkLocal
