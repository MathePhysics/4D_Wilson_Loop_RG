module

public import CoreLean.RetainedTripleSetCurvature

@[expose] public section

/-! The weighted regional operator estimate (T2). -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete BlockFormDirichlet
  Transports SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- Restricting both Hölder endpoints can only decrease the norm. -/
theorem retainedTripleSet_holder_le {ι : Type} [Finite ι] (Y : Set Torus) (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ) (f : ι → Fine → Mat) :
    retainedTripleSetHolder Y V w β σ f ≤ landauLocalHolderNorm V w β σ f := by
  letI : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
  unfold retainedTripleSetHolder
  apply ciSup_le
  intro y
  obtain ⟨A,H,hA,hH,hTotal,hVal,hDiff⟩ := local_box_envelopes V w hw β σ f y
  let a := a0 S * aB S y
  have ha := mul_pos (a0_pos S) (aB_pos S y)
  have he : w y * a^(-σ) * (A+H) ≤ landauLocalHolderNorm V w β σ f := by
    calc
      _ = a^(-σ) * (w y * (A+H)) := by ring
      _ ≤ a^(-σ) * (a^σ * landauLocalHolderNorm V w β σ f) :=
        mul_le_mul_of_nonneg_left hTotal (Real.rpow_nonneg ha.le _)
      _ = _ := by rw [← mul_assoc,← Real.rpow_add ha,neg_add_cancel,Real.rpow_zero,one_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
    (mul_nonneg (hw y).le (Real.rpow_nonneg ha.le _))).trans he
  · apply Real.sSup_le _ hA
    rintro _ ⟨i,x,hx,rfl⟩
    exact hVal i x (by simpa only [Blocks.dinf_comm] using hx.2)
  · apply Real.sSup_le _ hH
    rintro _ ⟨i,x,x',γ,hx,hx',hne,hlen,hp,rfl⟩
    exact (term_le_iff hne S.Lpos _ _).2
      (hDiff i x x' γ (by simpa only [Blocks.dinf_comm] using hx.2)
        (by simpa only [Blocks.dinf_comm] using hx'.2) hne hlen hp)

/-- The regional value norm is bounded by the ambient norm. -/
theorem retainedTripleSet_value_le {ι : Type} [Finite ι] (Y : Set Torus)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (σ : ℝ) (f : ι → Fine → Mat) :
    retainedTripleSetValue Y w σ f ≤ landauValueNorm w σ f := by
  apply Real.sSup_le
  · rintro _ ⟨i,x,_,rfl⟩
    exact landauValue_sample_le w σ f i x
  · apply Real.sSup_nonneg
    rintro _ ⟨i,x,rfl⟩
    exact mul_nonneg (mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
      (norm_nonneg _)

private theorem retainedTripleSet_holder_zero (Y : Set Torus) (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ) :
    retainedTripleSetHolder Y V w β σ (0 : Unit → Fine → Mat) ≤ 0 :=
  (retainedTripleSet_holder_le Y V w hw β σ _).trans_eq
    (retained_divergence_local_norm_zero V w hw β σ)

/-- (T2) follows from (T1), using the exact manuscript constant
and Hessian sources supported in the scale-dependent enlargement. -/
theorem retainedTripleSet_hessian_sources_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {εp α₁ c₆ β B θ δ₀ : ℝ} {trivial : Prop}
    (hRM : 1 ≤ S.R * S.L^S.mM) (hε : 0 ≤ εp) (hα : 0 ≤ α₁)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ 1/512)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hθ : 0 ≤ θ) (hθδ : θ ≤ δ₀/8)
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ) :
    ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : retainedTripleSetRows Z → Mat,
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β
        (retainedTripleHessianSources hG Z V (op.H ν).val) ≤
        (retainedTripleSetConstant (N := N) (S := S) δ₀ c₆ B) * retainedTripleSetLayerNorm Z w ν := by
  intro w hw ν hν
  let A := (op.H ν).val
  let e := retainedTripleSetEnlargement Z
  let n := landauFieldNorm V w A
  let d := retainedDivergenceOperatorGradientNorm V w β A
  let K := 252 * (N : ℝ) * Real.sqrt N * S.L * c₆ * retainedAverageWeightLoss S δ₀
  let C := 4 * Real.exp δ₀ + K
  have hn : 0 ≤ n := landauFieldNorm_nonneg V w (fun y => (hw.1 y).le) A
  have hd : 0 ≤ d :=
    solution_holder_local_norm_nonneg V w hw.1 β (-2) _ ⟨bc S.toDomSeq 0,bc_mem_detB S 0⟩
  have hK : 0 ≤ K := by dsimp only [K,retainedAverageWeightLoss]; positivity
  have hδ₀ : 0 ≤ δ₀ := by linarith
  have hExp := Real.exp_le_exp.2 hδ₀
  rw [Real.exp_zero] at hExp
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hK
  have hCurl := (retainedTripleSet_holder_le e V w hw.1 β (-2)
    (fun i : Fin 4 × Fin 4 => D1 (aC S) V A i.1 i.2)).trans
    (retainedTripleHessianSources_curl_bound V w hw.1 β A)
  have hPsi := retainedTripleSet_holder_zero e V w hw.1 β (-2)
  have hp := (retainedTripleSet_value_le e w hw.1 (-3)
    (piF1 hG (S.ef ⁻¹' Z) (hessOp' (aC S) hG V A))).trans
    (retainedTripleSet_curvature_value hG Z V A hRM hε hα hc₆ hc₆s hSmall hθ hθδ hV w hw)
  have hLift : n+d ≤ B * retainedTripleSetLayerNorm Z w ν := (hOp.lift w hw ν hν).1
  have hBound : 2*d + 0 + K*n ≤ C*(n+d) := by
    dsimp only [C]
    have hE : 2 ≤ 4*Real.exp δ₀ := by linarith only [hExp]
    nlinarith only [mul_nonneg hK hd,mul_le_mul_of_nonneg_right hE hd,
      mul_nonneg (Real.exp_pos δ₀).le hn]
  change retainedTripleSetHolder e V w β (-2) (fun i : Fin 4 × Fin 4 => D1 (aC S) V A i.1 i.2) +
    retainedTripleSetHolder e V w β (-2) (0 : Unit → Fine → Mat) +
    retainedTripleSetValue e w (-3) (piF1 hG (S.ef ⁻¹' Z) (hessOp' (aC S) hG V A)) ≤ _
  exact (add_le_add (add_le_add hCurl hPsi) hp).trans
    (hBound.trans ((mul_le_mul_of_nonneg_left hLift hC).trans_eq (by
      change C * (B * _) = (C*B) * _
      rw [mul_assoc])))

/-- The actual Hessian sources satisfy (T2) on the supported fine space. -/
theorem retainedTripleSet_hessian_bound (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z)
    {εp α₁ c₆ β B θ δ₀ : ℝ} {trivial : Prop}
    (hRM : 1 ≤ S.R * S.L^S.mM) (hε : 0 ≤ εp) (hα : 0 ≤ α₁)
    (hc₆ : 0 ≤ c₆) (hc₆s : c₆ ≤ 1/512)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hθ : 0 ≤ θ) (hθδ : θ ≤ δ₀/8)
    (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ) :
    RetainedTripleSetHessian hG Z V op β (retainedTripleSetConstant (N := N) (S := S) δ₀ c₆ B) θ := by
  let F := (retainedTripleHessianSources hG Z V).comp ((retainedTripleFineSpace hG Z).subtype.comp op.H)
  refine ⟨F,fun ν _ => ?_,retainedTripleSet_hessian_sources_bound hG hCarrier Z V op
    hRM hε hα hc₆ hc₆s hSmall hθ hθδ hV hOp⟩
  obtain ⟨hLie,hEq⟩ := retainedTripleSet_hessian_sources_spec hG hCarrier Z V hV (op.H ν)
  exact ⟨hLie,hEq.symm⟩
end

end CoreLean.WalkLocal
