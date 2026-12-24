module

public import CoreLean.RetainedDivergenceFixedSources

@[expose] public section

/-! Assemble the physical estimates for the two actual gradient source triples. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

private theorem retainedFixed_value_sub (A B : Forms) : p[A - B] ≤ p[A] + p[B] := by
  apply landauValueNorm_le
  intro i x
  let w := vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have hw : 0 ≤ w := Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _
  have hA : 1 * w * ‖A i x‖ ≤ p[A] := landauValue_sample_le (fun _ => 1) (-3) A i x
  have hB : 1 * w * ‖B i x‖ ≤ p[B] := landauValue_sample_le (fun _ => 1) (-3) B i x
  change 1 * w * ‖A i x - B i x‖ ≤ _
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg zero_le_one hw)).trans
    (by rw [mul_add]; exact add_le_add hA hB)

private theorem retainedFixed_value_neg (A : Forms) : p[-A] = p[A] := by
  simp only [landauValueNorm,Pi.neg_apply,norm_neg]

private theorem retainedFixed_value_add (A B : Forms) : p[A + B] ≤ p[A] + p[B] := by
  simpa only [sub_neg_eq_add,retainedFixed_value_neg] using retainedFixed_value_sub A (-B)

private theorem retainedFixed_holder_neg {ι : Type*} (V : Cfg) (β : ℝ) (K : ι → Scalars) :
    landauLocalHolderNorm V (fun _ => 1) β (-2) (-K) =
      landauLocalHolderNorm V (fun _ => 1) β (-2) K := by
  have he (X Y : Mat) : ‖(-X) - (-Y)‖ = ‖X - Y‖ := by
    rw [show (-X) - (-Y) = -(X - Y) by abel,norm_neg]
  simp only [landauLocalHolderNorm,Pi.neg_apply,norm_neg,Ad_neg,he]

/-- The zero local Hölder field has zero norm, including on empty
collections of component sites or pairs. -/
theorem retainedFixed_holder_zero {ι : Type} [Finite ι] (V : Cfg) (β : ℝ) :
    landauLocalHolderNorm V (fun _ => 1) β (-2) (0 : ι → Scalars) = 0 := by
  let y : Bp S := ⟨bc S.toDomSeq 0,bc_mem_detB S 0⟩
  refine le_antisymm ?_ (solution_holder_local_norm_nonneg V (fun _ => 1) (fun _ => zero_lt_one) β (-2) _ y)
  apply retained_local_holder_norm_le V (fun _ => 1) (fun _ => zero_le_one) β (-2) (0 : ι → Scalars)
    (fun _ => 0) (fun _ => 0) 0 (fun _ => le_rfl) (fun _ => le_rfl)
  · intros; simp
  · intros; simp [Ad]
  · intros; simp

/-- Each of the physical source inequalities enters once in the
quadratic budget. The current-vertex source is read only for V. -/
theorem retainedDivergence_fixed_source_bounds (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (K : Tensors) (ψ : Scalars) (p : Forms) (D : Forms → Rows[ΩD]) (A' : Forms)
    (β M : ℝ) (hM : 0 ≤ M) :
    let J := landauDivergenceCurrent V K ψ p
    let d := retainedFunctionalData ΩD V J
    let F := dirichletGpi S hG d
    let P := piF1 hG d.ΩD
    let v := retainedLinearisingHpi hG ΩD V J (D A')
    let T := A' - v
    let μ := retainedLayerInverseL hG ΩD V F (retainedLayerExtendL ΩD (D A'))
    let Δ := hessLin (aC S) hG (aC_ne S) V
    let Δπ := Δ - dirichletDeltaPi S hG d
    let Ht := retainedLinearisingHpiTranspose hG ΩD V J
    let δt := retainedConstraintTranspose ΩD (fderiv ℂ D A').toLinearMap
    let δ₃t := retainedConstraintTranspose ΩD
      (fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A').toLinearMap
    let S₀ := retainedDivergenceFixedSourcesZero hG ΩD V J K ψ p D A'
    let S₁ := retainedDivergenceFixedSourcesOne hG ΩD V J D A'
    p[P (N0 (aC S) hG V T)] ≤ M →
    p[QseqStar S (fun _ => True) LogU V μ] ≤ M →
    p[constraintOp S (fun _ => True) LogU V 1 v] ≤ M →
    landauLocalHolderNorm V (fun _ => 1) β (-2) (fun _ : Unit => retainedFunctionalGauge hG ΩD V v) ≤ M →
    p[δt (Ht (N0 (aC S) hG V T + Δ T))] ≤ M →
    p[δt (Ht (N0 (aC S) hG V T + Δπ T))] ≤ M →
    p[δ₃t (Ht J)] ≤ M →
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β (retainedDivergenceVertexTensorL hG d K v)
      (retainedDivergenceVertexScalarL hG d K ψ p v) (retainedDivergenceVertexValueL hG d K ψ p v) ≤ M →
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₀.1 S₀.2.1 S₀.2.2 ≤ 7 * M ∧
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β S₁.1 S₁.2.1 S₁.2.2 ≤ 6 * M := by
  intro J d F P v T μ Δ Δπ Ht δt δ₃t S₀ S₁ hN hQ hQv hR hδ hδπ hδ₃ hVert
  let k := retainedDivergenceVertexTensorL hG d K v
  let s := retainedDivergenceVertexScalarL hG d K ψ p v
  let m := retainedDivergenceVertexValueL hG d K ψ p v
  let R := retainedFunctionalGauge hG ΩD V v
  let Y := N0 (aC S) hG V T
  let Q := QseqStar S (fun _ => True) LogU V μ
  let Qv := constraintOp S (fun _ => True) LogU V 1 v
  have hVal (Δs : Module.End ℂ Forms) (h : p[δt (Ht (Y + Δs T))] ≤ M) :
      p[retainedDivergenceFixedValueSource hG ΩD V J D Δs A'] ≤ 5 * M := by
    have hEq : retainedDivergenceFixedValueSource hG ΩD V J D Δs A' =
        P Y - Q + Qv - δt (Ht (Y + Δs T)) - δ₃t (Ht J) := rfl
    rw [hEq]
    have h₁ := (retainedFixed_value_sub (P Y) Q).trans (add_le_add hN hQ)
    have h₂ := (retainedFixed_value_add (P Y - Q) Qv).trans (add_le_add h₁ hQv)
    have h₃ := (retainedFixed_value_sub (P Y - Q + Qv) (δt (Ht (Y + Δs T)))).trans (add_le_add h₂ h)
    exact ((retainedFixed_value_sub (P Y - Q + Qv - δt (Ht (Y + Δs T))) (δ₃t (Ht J))).trans
      (add_le_add h₃ hδ₃)).trans_eq (by ring)
  have hV₀ := hVal Δ hδ
  have hV₁ := hVal Δπ hδπ
  have hS₀ : S₀ = (-k,R - s,retainedDivergenceFixedValueSource hG ΩD V J D Δ A' - m) := by
    unfold S₀ retainedDivergenceFixedSourcesZero k s m R d v Δ
    rfl
  have hS₁ : S₁ = (0,R,retainedDivergenceFixedValueSource hG ΩD V J D Δπ A') := rfl
  constructor
  · rw [hS₀]
    change landauLocalHolderNorm V (fun _ => 1) β (-2) (-(fun i : Fin 4 × Fin 4 => k i.1 i.2)) +
      landauLocalHolderNorm V (fun _ => 1) β (-2) ((fun _ : Unit => R) - (fun _ : Unit => s)) +
      p[retainedDivergenceFixedValueSource hG ΩD V J D Δ A' - m] ≤ _
    rw [retainedFixed_holder_neg]
    have hs := retained_divergence_local_norm_sub_le V (fun _ => 1) (fun _ => zero_lt_one) β (-2)
      (fun _ : Unit => R) (fun _ : Unit => s)
    have hm := retainedFixed_value_sub (retainedDivergenceFixedValueSource hG ΩD V J D Δ A') m
    have h := add_le_add (add_le_add_left hs (landauLocalHolderNorm V (fun _ => 1) β (-2)
      (fun i : Fin 4 × Fin 4 => k i.1 i.2))) hm
    have hv : landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => k i.1 i.2) +
        landauLocalHolderNorm V (fun _ => 1) β (-2) (fun _ : Unit => s) + p[m] ≤ M := hVert
    linarith only [h,hv,hR,hV₀]
  · rw [hS₁]
    change landauLocalHolderNorm V (fun _ => 1) β (-2) (0 : Fin 4 × Fin 4 → Scalars) +
      landauLocalHolderNorm V (fun _ => 1) β (-2) (fun _ : Unit => R) +
      p[retainedDivergenceFixedValueSource hG ΩD V J D Δπ A'] ≤ _
    rw [retainedFixed_holder_zero,zero_add]
    exact (add_le_add hR hV₁).trans_eq (by ring)

end

end CoreLean.WalkLocal
