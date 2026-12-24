module

public import CoreLean.RetainedTripleFixedDecay

@[expose] public section

/-! The size of the solved forced fixed point. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

/-- Size of a forced solution and its response to the independent forcing. -/
theorem retained_triple_fixed_sizes_for (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (g Q : Space[hG,Z] → Space[hG,Z]) (F Abar f : Space[hG,Z])
    {β a C K γ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hCap : 16*C*a ≤ 1) (hCapγ : K*γ ≤ 1/4) :
    let W := -f+Q Abar
    let n := landauFieldNorm V (fun _ => 1)
    let nr := retainedTripleResponseNorm V (fun _ => 1) β
    n F.val ≤ a → n Abar.val ≤ a → n f.val ≤ a/4 →
    W-g (F+Abar) = F →
    n F.val ≤ 2*(n W.val+C*n Abar.val^2) →
    nr (Q Abar).val ≤ K*γ*n Abar.val →
    (∀ A : Space[hG,Z], n A.val ≤ 4*a → nr (g A).val ≤ C*n A.val^2) →
    n F.val ≤ 2*n f.val+2*K*(γ*n Abar.val)+2*C*n Abar.val^2 ∧
    nr (F+f).val ≤ K*(γ*n Abar.val)+8*C*(n Abar.val^2+n f.val^2) := by
  intro W n nr hF hA hf hFix hSize hQ hg
  let X := Space[hG,Z]
  have hn (Z : X) : 0 ≤ n Z.val := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) Z.val
  have hAdd (Y Z : X) : n (Y+Z).val ≤ n Y.val + n Z.val := by
    have h := landauFieldNorm_sub_le V (fun _ => 1) (fun _ => zero_le_one) Y.val (-Z.val)
    simpa only [n,Submodule.coe_add,sub_neg_eq_add,landauFieldNorm_neg] using h
  have hQ' : n (Q Abar).val ≤ K * γ * n Abar.val :=
    (retainedTripleResponseNorm_field_le V (fun _ => 1) (fun _ => zero_lt_one) β (Q Abar).val).trans hQ
  have hW : n W.val ≤ K * γ * n Abar.val + n f.val := by
    have he : W.val = (Q Abar).val - f.val := by
      change -f.val + (Q Abar).val = (Q Abar).val - f.val
      exact neg_add_eq_sub _ _
    have hSub : n ((Q Abar).val - f.val) ≤ n (Q Abar).val + n f.val :=
      landauFieldNorm_sub_le V (fun _ => 1) (fun _ => zero_le_one) (Q Abar).val f.val
    calc
      n W.val = n ((Q Abar).val - f.val) := congrArg n he
      _ ≤ n (Q Abar).val + n f.val := hSub
      _ ≤ _ := add_le_add hQ' (le_refl (n f.val))
  have hF' : n F.val ≤ 2 * n f.val + 2*K * (γ * n Abar.val) + 2*C*n Abar.val^2 :=
    (hSize.trans (mul_le_mul_of_nonneg_left (add_le_add hW (le_refl _)) (by norm_num))).trans_eq (by ring)
  let U := F+Abar
  have hU : n U.val ≤ 4*a := by
    have ha := (hn Abar).trans hA
    exact (hAdd F Abar).trans (by linarith only [hF,hA,ha])
  have hU' : n U.val ≤ 2*n Abar.val + 2*n f.val := by
    have hQ₀ := mul_le_mul_of_nonneg_right hCapγ (hn Abar)
    have hC₀ := mul_le_mul_of_nonneg_right hCap (hn Abar)
    have hA' : n Abar.val^2 ≤ a*n Abar.val := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hA (hn Abar)
    have hC' := mul_le_mul_of_nonneg_left hA' hC
    exact (hAdd F Abar).trans (by nlinarith only [hF',hQ₀,hC₀,hC',hn Abar])
  have hU₂ : n U.val^2 ≤ 8 * (n Abar.val^2 + n f.val^2) :=
    (pow_le_pow_left₀ (hn U) hU' 2).trans
      (by nlinarith only [sq_nonneg (n Abar.val - n f.val)])
  have hEq : F+f = Q Abar - g U := by
    change -f + Q Abar - g U = F at hFix
    rw [← hFix]
    abel
  refine ⟨hF',?_⟩
  rw [hEq]
  exact ((retained_divergence_response_norm_sub_le V (fun _ => 1) (fun _ => zero_lt_one) β _ _).trans
    (add_le_add hQ ((hg U hU).trans (mul_le_mul_of_nonneg_left hU₂ hC)))).trans_eq (by ring)

/-- The fixed equation gives the response estimate for the fixed point
plus its independent forcing. -/
theorem retained_triple_fixed_sizes (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    (F Abar f : Space[hG,ΩD]) {β a C K γ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hCap : 16 * C * a ≤ 1) (hCapγ : K * γ ≤ 1/4) :
    let g := fun A => op.green (retainedTripleGradient hG ΩD V J op D A)
    let Q := fun A : Space[hG,ΩD] => op.green
      (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op A.val))
    let W := -f + Q Abar
    let n := landauFieldNorm V (fun _ => 1)
    let nr := retainedTripleResponseNorm V (fun _ => 1) β
    n F.val ≤ a → n Abar.val ≤ a → n f.val ≤ a/4 →
    retainedTripleFixedMap hG ΩD V J op D Abar f F = F →
    n F.val ≤ 2 * (n W.val + C * n Abar.val^2) →
    nr (Q Abar).val ≤ K * γ * n Abar.val →
    (∀ A : Space[hG,ΩD], n A.val ≤ 4*a → nr (g A).val ≤ C * n A.val^2) →
    n F.val ≤ 2 * n f.val + 2*K * (γ * n Abar.val) + 2*C*n Abar.val^2 ∧
    nr (F+f).val ≤ K*(γ * n Abar.val) + 8*C*(n Abar.val^2 + n f.val^2) :=
  retained_triple_fixed_sizes_for hG ΩD V (fun A => op.green (retainedTripleGradient hG ΩD V J op D A))
    (fun A => op.green (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op A.val)))
    F Abar f hC hK hγ hCap hCapγ
end

end CoreLean.WalkLocal
