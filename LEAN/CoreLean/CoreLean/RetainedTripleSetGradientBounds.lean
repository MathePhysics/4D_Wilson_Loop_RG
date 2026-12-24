module

public import CoreLean.RetainedTripleSetGradientSource

@[expose] public section

/-! The regional norm of the supported gradient sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "p[" w "," A "]" => landauValueNorm w (-3) A
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)

private theorem tripleSet_holder_neg {ι : Type} [Finite ι] (Y : Set Torus) (V : Cfg) (w : Bp S → ℝ)
    (β σ : ℝ) (f : ι → Fine → Mat) :
    retainedTripleSetHolder Y V w β σ (-f) = retainedTripleSetHolder Y V w β σ f := by
  have h (A B : Mat) : ‖(-A) - (-B)‖ = ‖A - B‖ := by rw [neg_sub_neg,norm_sub_rev]
  simp only [retainedTripleSetHolder,Pi.neg_apply,norm_neg,Ad_neg,h]

/-- The projected Hessian part retains its regional norm in the full
gradient source. The other three value inputs only use one projection each. -/
theorem retainedTripleSet_gradient_source_norm (hG : G.LieInput) (Z Y : Set Torus) (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β : ℝ) (s : Source) (n d e : Forms)
    (hVal : piF1 hG (S.ef ⁻¹' Z) s.2.2 = s.2.2) :
    retainedTripleSetSourceNorm Y V w β
      (-s.1,-s.2.1,piF1 hG (S.ef ⁻¹' Z) (n-s.2.2-d-e)) ≤
      retainedTripleSetSourceNorm Y V w β s +
        p[w,piF1 hG (S.ef ⁻¹' Z) n] + Real.sqrt N*(p[w,d]+p[w,e]) := by
  let P := piF1 hG (S.ef ⁻¹' Z)
  let K (ij : Fin 4 × Fin 4) := s.1 ij.1 ij.2
  let ψ (_ : Unit) := s.2.1
  let pz := retainedTripleSetValue Y w (-3) s.2.2
  let ps := p[w,P n] + pz + Real.sqrt N*p[w,d] + Real.sqrt N*p[w,e]
  have hps : 0 ≤ ps := by
    have hp (A : Forms) := solution_holder_norm_nonneg w (fun y => (hw y).le) (-3) A
    have h := Real.sSup_nonneg (s := {t | ∃ (i : Fin 4) (x : Fine), S.ef x ∈ Y ∧
      t = landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖s.2.2 i x‖})
      (by rintro _ ⟨i,x,hx,rfl⟩
          exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
            (norm_nonneg _))
    change 0 ≤ pz at h
    exact add_nonneg (add_nonneg (add_nonneg (hp _) h) (mul_nonneg (Real.sqrt_nonneg _) (hp _)))
      (mul_nonneg (Real.sqrt_nonneg _) (hp _))
  have hB : retainedTripleSetValue Y w (-3) (P n-s.2.2-P d-P e) ≤ ps := by
    apply Real.sSup_le _ hps
    rintro _ ⟨i,x,hx,rfl⟩
    let a := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
    have ha : 0 ≤ a := mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
    have h₁ : a*‖P n i x‖ ≤ p[w,P n] := landauValue_sample_le w (-3) (P n) i x
    have h₂ : a*‖s.2.2 i x‖ ≤ pz := retainedTripleSet_value_site Y w (-3) s.2.2 i x hx
    have h₃ : a*‖P d i x‖ ≤ Real.sqrt N*p[w,d] :=
      (landauValue_sample_le w (-3) (P d) i x).trans
        (retainedTripleCompression_value_bound hG (S.ef ⁻¹' Z) w (fun y => (hw y).le) (-3) d)
    have h₄ : a*‖P e i x‖ ≤ Real.sqrt N*p[w,e] :=
      (landauValue_sample_le w (-3) (P e) i x).trans
        (retainedTripleCompression_value_bound hG (S.ef ⁻¹' Z) w (fun y => (hw y).le) (-3) e)
    have ht : ‖P n i x - s.2.2 i x - P d i x - P e i x‖ ≤
        ‖P n i x‖ + ‖s.2.2 i x‖ + ‖P d i x‖ + ‖P e i x‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    change a*‖P n i x - s.2.2 i x - P d i x - P e i x‖ ≤ ps
    refine (mul_le_mul_of_nonneg_left ht ha).trans ?_
    rw [mul_add,mul_add,mul_add]
    exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
  change retainedTripleSetHolder Y V w β (-2) (-K) + retainedTripleSetHolder Y V w β (-2) (-ψ) +
      retainedTripleSetValue Y w (-3) (P (n-s.2.2-d-e)) ≤
    retainedTripleSetHolder Y V w β (-2) K + retainedTripleSetHolder Y V w β (-2) ψ + pz +
      p[w,P n] + Real.sqrt N*(p[w,d]+p[w,e])
  change P s.2.2 = s.2.2 at hVal
  rw [tripleSet_holder_neg,tripleSet_holder_neg,map_sub,map_sub,map_sub,hVal]
  refine (add_le_add (le_refl (retainedTripleSetHolder Y V w β (-2) K +
    retainedTripleSetHolder Y V w β (-2) ψ)) hB).trans_eq ?_
  dsimp only [ps]
  ring

/-- A supported fine value is an admissible source for (T3) on the
enlargement, with the stated Lie projection factor. -/
theorem retainedTripleSetGreen_value_bound (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) {β B θ : ℝ} (hB : 0 ≤ B)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (F : Forms) :
    retainedTripleResponseNorm V w β (op.green (retainedTripleCompress hG Z F)).val ≤
      (B*Real.sqrt N)*p[w,F] := by
  let E := retainedTripleSetEnlargement Z
  let K : Form2 N (SequenceAverages.N0 S) := 0
  let ψ : Form0 N (SequenceAverages.N0 S) := 0
  let P := retainedTripleCompress hG Z
  let p := (P F).val
  have hLie : RetainedTripleSetLieSource (G := G) E (K,ψ,p) := by
    refine ⟨⟨fun _ _ _ => (G.lieCSubmodule hG).zero_mem,fun i j x => ?_,
      fun _ => (G.lieCSubmodule hG).zero_mem,retainedTripleFineSpace_mem_lie hG Z (P F)⟩,?_⟩
    · change (0 : Mat) = -0
      rw [neg_zero]
    · intro x hx
      refine ⟨fun _ _ => rfl,rfl,fun i => retainedTripleSet_supported_zero hG Z (P F) i x ?_⟩
      intro h
      exact hx (retainedTripleSet_mem_enlargement h (by rw [dist_self]; exact (a0_pos S).le))
  have hSource : retainedTripleSource V (K,ψ,p) = p := by
    funext i x
    simp [retainedTripleSource,landauDivergenceCurrent,K,ψ,Ds2,D0,Dbw,Dfw,Ad]
  have hNorm₀ {ι : Type} [Finite ι] :
      retainedTripleSetHolder E V w β (-2) (0 : ι → Fine → Mat) ≤ 0 :=
    (retainedTripleSet_holder_le E V w hw.1 β (-2) _).trans_eq
      (retained_divergence_local_norm_zero V w hw.1 β (-2))
  have hp : retainedTripleSetSourceNorm E V w β (K,ψ,p) ≤ Real.sqrt N*p[w,F] := by
    have hv := (retainedTripleSet_value_le E w hw.1 (-3) p).trans
      (retainedTripleCompression_value_bound hG (S.ef ⁻¹' Z) w (fun y => (hw.1 y).le) (-3) F)
    change retainedTripleSetHolder E V w β (-2) (0 : (Fin 4 × Fin 4) → Fine → Mat) +
      retainedTripleSetHolder E V w β (-2) (0 : Unit → Fine → Mat) + retainedTripleSetValue E w (-3) p ≤ _
    exact (add_le_add (add_le_add hNorm₀ hNorm₀) hv).trans_eq (by rw [zero_add,zero_add])
  have he := hOp.response w hw (K,ψ,p) hLie
  have hP : P p = P F := Subtype.ext (piF1_idem hG (S.ef ⁻¹' Z) F)
  rw [hSource] at he
  change retainedTripleResponseNorm V w β (op.green (P p)).val ≤ _ at he
  rw [hP] at he
  exact (he.trans (mul_le_mul_of_nonneg_left hp hB)).trans_eq (by rw [mul_assoc])

/-- The response to the actual quadratic term uses the current moment
and the mixed weighted derivative on the selected rows. -/
theorem retainedTripleSet_quadratic_response_bound (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators hG Z) {β B θ δ ε C₂ C₃ C_Q C_K : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hCQ : 0 ≤ C_Q) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K)
    {M : ℝ} (hM : 0 ≤ M) (hμ : retainedTripleSetLayerOrderThreeNorm Z (fun _ => 1)
      (retainedTripleSetLiftTranspose hG Z op J) ≤ M)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (hwδ : RetainedAverageWeight S δ w) (A : Forms) :
    retainedTripleResponseNorm V w β
      (op.green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V J op A))).val ≤
      (B*Real.sqrt N)*(16*(N : ℝ)*
        (2*C_Q*(retainedAverageWeightLoss S δ)^2*landauValueNorm w (-1) A)*M) := by
  let μ := retainedTripleSetLiftTranspose hG Z op J
  have hμ' := (retainedTripleSetLayerOrderThreeNorm_le Z (fun _ => 1) μ hM).1 hμ
  have hQ : p[w,retainedTripleSetConstraintTranspose Z (retainedTripleSetQuadraticDerivative Z V A).toLinearMap μ] ≤
      16*(N : ℝ)*(2*C_Q*(retainedAverageWeightLoss S δ)^2*landauValueNorm w (-1) A)*M :=
    retainedTripleSet_quadratic_transpose_on_form Z hδ hCQ hRM hChart w hwδ A μ hM hμ'
  rw [← retainedTripleSetQuadraticOperator_apply hG Z V J op (retainedTripleSetQuadratic_symm Z V hChart) A] at hQ
  exact (retainedTripleSetGreen_value_bound hG Z V op hB hOp w hw _).trans
    (mul_le_mul_of_nonneg_left hQ (mul_nonneg hB (Real.sqrt_nonneg _)))

end

end CoreLean.WalkLocal

