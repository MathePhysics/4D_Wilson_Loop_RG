module

public import CoreLean.RetainedTripleSourceEstimates
public import CoreLean.RetainedTripleFixedConsequences
public import CoreLean.RetainedTripleSolutionConsequences
public import CoreLean.RetainedTripleUniformBudget

@[expose] public section

/-! The complete physical conclusion of point 25 on its regional chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet LayerBump Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The physical pointwise proposition, with the explicit numerical
choices collected in hypotheses for the uniform theorem. -/
theorem retained_triple_fixed_points_at_of_budget (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X : E → Forms) (s : E → Source) (op : E → RetainedTripleOperators hG ΩD)
    (q₀ : E) (hParam : RetainedTripleParametersAnalytic hG ΩD q₀ X s op)
    {β B θ δ ε r η C₂ C₃ C_Q C_K e Csum γ c₄ k k' a Cq Cl K C C₇ : ℝ}
    (hB : 1 ≤ B) (hθ : 0 < θ) (hδ : 0 < δ) (hθδ : θ ≤ δ/8)
    (hr : 0 < r) (hη : 0 < η) (hηε : η ≤ ε)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (he : 0 ≤ e) (heh : e ≤ 1/2) (ha : 0 < a) (hγ : 0 ≤ γ) (hCsum : 0 ≤ Csum)
    (hCq : 0 ≤ Cq) (hCl : 0 ≤ Cl) (hK : 0 ≤ K) (hC : 0 ≤ C) (hC₇ : C ≤ C₇)
    (hCap : 16*(B*Cq)*a ≤ 1) (hCapγ : K*γ ≤ 1/4) (hCapL : 4*(B*Cl)*a ≤ 1)
    (hCc₁ : 2*K ≤ C) (hCc₂ : 8*(B*Cq) ≤ C) (hCc₃ : 2*K*γ+1 ≤ C)
    (hCl₇ : Cl ≤ C₇)
    (hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇) (hC𝒻 : 2*(1+C*a/4) ≤ C₇)
    (hASmall : 4*(3*(4*a)) ≤ (48*Real.sqrt N)⁻¹/(2*S.L))
    (hRSmall : (S.L : ℝ)*(3*(4*a)) < r) (hTSmall : (S.L : ℝ)*(3*(4*a)) ≤ η/8)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum) :
    let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
    let J (q : E) := retainedTripleSource (V q) (s q)
    let κ := (C₂+1)*(S.L : ℝ)^2
    let κ' := (C₃+1)*(S.L : ℝ)*retainedAverageWeightLoss S δ
    let R := retainedLinearisingRadius S.L r κ κ' (B*Real.sqrt N)
    let R₀ := retainedLinearisingRadius S.L c₄ k k' B
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let K₁ := 16*(N : ℝ)*(retainedAverageWeightLoss S δ*(C_K*(3*S.L)))
    let Ku₁ := 16*(N : ℝ)*C_K*S.L
    let Csrc := retainedTripleSourceConstants N S.L θ δ κ κ' η C_Q C_K e Csum B (4*a) γ
    4*a ≤ R₀ → R₀ < R → 2*κ*R₀ ≤ 1 →
    κ*(B*Real.sqrt N)*(4*a) ≤ 1 → BT*(Ku₁*(3*(4*a))) ≤ 1/2 → BT*(K₁*(4*a)) ≤ 1/2 →
    Csrc.1 ≤ Cq → Csrc.2.1 ≤ Cl → Csrc.2.2 ≤ K →
    (1+B*(12*κ'*a))*((C+1)*B) ≤ C₇ → (1+B*(12*κ'*a))*2 ≤ C₇ →
    (∀ᶠ q in 𝓝 q₀, RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K e ∧
      RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ ∧
      RetainedPairDivergenceWitness G (V q) (J q) β γ (s q).1 (s q).2.1 (s q).2.2) →
    RetainedTripleFixedPointsAt hG ΩD U q₀ X s op β B θ γ c₄ k k' a C₇ := by
  intro V J κ κ' R R₀ BT K₁ Ku₁ Csrc haR hR hSmall hk hInv₀ hInv hSCq hSCl hSK hCd hCf hRegion
  let Y := Space[hG,ΩD]
  let W : Bp S → ℝ := fun _ => 1
  let n₀ := landauFieldNorm (V q₀) W
  let nr (w : Bp S → ℝ) := retainedTripleResponseNorm (V q₀) w β
  let ns (w : Bp S → ℝ) (g : Source) := retainedDivergenceOperatorSourceNorm (V q₀) w β g.1 g.2.1 g.2.2
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hκ' : 0 ≤ κ' := by dsimp only [κ',retainedAverageWeightLoss]; positivity
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hRegion' : ∀ᶠ q in 𝓝 q₀, RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K e ∧
      RetainedTripleOperatorBounds hG ΩD (V q) (op q) β B θ :=
    hRegion.mono fun _ h => ⟨h.1,h.2.1⟩
  have hGeo := hRegion.self_of_nhds
  have hOps := hGeo.2.1
  obtain ⟨D,hDa,hLinear⟩ := retainedTriple_linearising_chart hG ΩD U X op q₀ hParam.1
    (fun ν => (hParam.2.2.1 ν).1) hB hθ hθδ hr hC₂ hC₃ hRegion'
  let Dp (p : E × Y) := D (p.1,p.2.val)
  let Dext (q : E) (A : Forms) := Dp (q,retainedTripleCompress hG ΩD A)
  let g := retainedTripleSourceFamily hG ΩD V J op D
  have hR₀ : 0 ≤ R₀ := (show 0 ≤ 4*a by positivity).trans haR
  have hD := retainedTriple_linearising_supported hG ΩD V op q₀ D hR₀ hκ hSmall hR hDa hLinear
  have h₄ : 4*a < R := haR.trans_lt hR
  have hV (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀ :=
    (truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U (X q₀) i x).comp (f := X) hParam.1
  have hJ : AnalyticAt ℂ J q₀ := retainedTripleSource_analyticAt hV hParam.2.1
  have hQ (A B : Forms) : AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (V q) A B) q₀ :=
    (hGeo.1.quadraticJoint A B).comp (f := X) hParam.1
  have hSym : ∀ᶠ q in 𝓝 q₀, ∀ A B : Forms,
      retainedConstraintQuadratic ΩD (V q) A B = retainedConstraintQuadratic ΩD (V q) B A :=
    hRegion.mono fun _ h => h.1.remainder.quadratic_symmetric
  have hL := hLinear.self_of_nhds
  have hEst := retainedTriple_canonical_source_estimates hG ΩD U (X q₀) (s q₀) (op q₀) (fun A => D (q₀,A))
    hB₀ hθ.le hδ (by linarith only [hθ,hθδ]) hη hηε hCQ hCK hκ hκ' he heh
    (by positivity : 0 ≤ 4*a) hγ hCsum hGeo.1 hASmall hRSmall hTSmall hSum hGeo.2.2 hOps
    hL.1 h₄ hk hInv₀ hInv
  have hSrc (A : Y) (hA : n₀ A.val ≤ 4*a) :
      AnalyticAt ℂ g (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), retainedTripleCompress hG ΩD (retainedTripleSource (V z.1) (g z)) =
        retainedTripleGradient hG ΩD (V z.1) (J z.1) (op z.1) (Dext z.1) z.2) ∧
      (∀ᶠ z in 𝓝 (q₀,A), RetainedTripleLieSource G (g z)) ∧ ns W (g (q₀,A)) ≤ Cq*n₀ A.val^2 ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ Z : Y,
        ns w (fderiv ℂ (fun A' : Y => g (q₀,A')) A Z) ≤ Cl*n₀ A.val*landauFieldNorm (V q₀) w Z.val := by
    have hA' : u[A.val] < R := ((le_max_left _ _).trans hA).trans_lt h₄
    obtain ⟨hG₀,hG₁,hG₂⟩ := retainedTriple_canonical_gradient_family hG ΩD U X s op D q₀ A hParam
      (hRegion.mono fun _ h => h.1) hLinear hA' (hDa A.val hA'.le)
    obtain ⟨hGrad,hGrad'⟩ := hEst.1 A hA (hL.2 A.val (retainedTripleFineSpace_mem_lie hG ΩD A) hA'.le)
    exact ⟨hG₀,hG₁,hG₂,hGrad.trans (mul_le_mul_of_nonneg_right hSCq (sq_nonneg _)),
      fun w hw Z => (hGrad' w hw Z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSCl
          (landauFieldNorm_nonneg (V q₀) W (fun _ => zero_le_one) A.val))
          (landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) Z.val))⟩
  have hForce (w : Bp S → ℝ) (hw : landauWeightOfRate (θ/2) w) (A : Y) :
      nr w ((op q₀).green (retainedTripleCompress hG ΩD
        (retainedTripleQuadraticOperator hG ΩD (V q₀) (J q₀) (op q₀) A.val))).val ≤
        K*γ*landauFieldNorm (V q₀) w A.val :=
    (hEst.2 w hw A).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSK hγ)
      (landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) A.val))
  let F := retainedTripleSelectedFixed hG ΩD (V q₀) V J op Dext a
  have hFixed := retainedTriple_fixed_consequences hG ΩD V J op Dext g q₀ ha hB₀ hθ.le hCq hCl hK hγ
    hCap hCapγ hCapL hCc₁ hCc₂ hCc₃ hV hJ (fun ν => (hParam.2.2.1 ν).1) hQ hSym hParam.2.2.2 hOps hSrc hForce
  have hHw : 4*κ*B*a ≤ 1 := by
    have hN : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      exact_mod_cast (show 1 ≤ N from NeZero.pos N)
    have hK : κ*B ≤ κ*(B*Real.sqrt N) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hB₀ hN) hκ
    exact ((show 4*κ*B*a = (κ*B)*(4*a) by ring).trans_le
      (mul_le_mul_of_nonneg_right hK (by positivity))).trans hk
  have hRec := retainedTriple_solution_consequences hG ΩD (V q₀) op D F q₀ hθ.le hB₀ hκ hκ' hC hγ ha hHw
    ((show 2*a ≤ 4*a by linarith only [ha]).trans_lt h₄) hOps hDa hL.1
    hL.2 (fun ν => (hParam.2.2.1 ν).1) (fun ν => (hParam.2.2.1 ν).2)
    hCᵥ hC𝒻 hCd hCf
    (fun Abar f hA hf => by
      obtain ⟨_,_,hF,_,_,hAn,_,_,hSize,hDecay⟩ := hFixed Abar f hA hf
      exact ⟨hAn,hF,hSize,hDecay⟩)
  refine ⟨Dp,hD,g,?_,F,?_,?_,?_⟩
  · intro A hA
    obtain ⟨hAn,he,hLie,hCq',hCl'⟩ := hSrc A hA
    have hCq₇ : Cq ≤ C₇ := by
      have hCq' := le_mul_of_one_le_left hCq (show 1 ≤ 8*B by linarith only [hB])
      exact (hCq'.trans_eq (by ring : (8*B)*Cq = 8*(B*Cq))).trans (hCc₂.trans hC₇)
    exact ⟨hAn,he,hLie,hCq'.trans (mul_le_mul_of_nonneg_right hCq₇ (sq_nonneg _)),
      fun w hw Z => (hCl' w hw Z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCl₇ (landauFieldNorm_nonneg (V q₀) W (fun _ => zero_le_one) A.val))
        (landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) Z.val))⟩
  · intro Abar f hA hf
    obtain ⟨hMap,hLip,hF,hFix,hUni,hAn,hNear,hSize,hResp,hDecay⟩ := hFixed Abar f hA hf
    have hn (A : Y) : 0 ≤ n₀ A.val := landauFieldNorm_nonneg (V q₀) W (fun _ => zero_le_one) A.val
    exact ⟨hMap,hLip,hF,hFix,hUni,hAn,hNear,
      hSize.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hC₇
        (add_nonneg (mul_nonneg hγ (hn Abar)) (sq_nonneg _)))),
      hResp.trans (mul_le_mul_of_nonneg_right hC₇
        (add_nonneg (add_nonneg (mul_nonneg hγ (hn Abar)) (sq_nonneg _)) (sq_nonneg _))),
      fun w hw δA δf => (hDecay w hw δA δf).trans (add_le_add (mul_le_mul_of_nonneg_right hC₇
        (landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) δA.val)) (le_refl _))⟩
  · let T := retainedTripleFieldEquiv hG ΩD (V q₀)
    have h0 : n₀ (0 : Y).val = 0 := by
      simpa only [map_zero,norm_zero] using
        (retainedTripleFieldEquiv_norm hG ΩD (V q₀) (0 : Y)).symm
    have h0a : n₀ (0 : Y).val ≤ a := h0.trans_le ha.le
    have h0f : n₀ (0 : Y).val ≤ a/4 := h0.trans_le (by positivity)
    obtain ⟨_,_,_,_,_,_,_,hZ,_,_⟩ := hFixed 0 0 h0a h0f
    have hZ' : n₀ (F (q₀,0,0)).val ≤ 0 := by
      change n₀ (F (q₀,0,0)).val ≤ 2*n₀ (0 : Y).val + C*(γ*n₀ (0 : Y).val + n₀ (0 : Y).val^2) at hZ
      simpa only [h0,mul_zero,zero_pow (by norm_num : 2 ≠ 0),add_zero] using hZ
    have hF₀ : F (q₀,0,0) = 0 := by
      apply T.injective
      rw [map_zero]
      exact norm_le_zero_iff.mp ((retainedTripleFieldEquiv_norm hG ΩD (V q₀) _).trans_le hZ')
    have hu₀ : u[(0 : Y).val] = 0 :=
      le_antisymm ((le_max_left _ _).trans h0.le) (retainedLinearisingValue_nonneg W (fun _ => zero_le_one) (0 : Y).val)
    have hD₀ : D (q₀,0) = 0 := by
      let P := retainedLinearisingLayerScale (N := N) ΩD
      apply P.injective
      rw [map_zero]
      have h := hL.1.value_bound (0 : Y).val (hu₀.trans_le (hR₀.trans hR.le))
      change retainedLinearisingLayerNorm ΩD (fun _ => 1) (D (q₀,0)) ≤ 2*κ*u[(0 : Y).val]^2 at h
      exact norm_le_zero_iff.mp ((retainedLinearisingLayerScale_norm ΩD _).trans_le
        (by simpa only [hu₀,zero_pow (by norm_num : 2 ≠ 0),mul_zero] using h))
    simp only [retainedTripleSolution,map_zero,hF₀,add_zero,Dp,Submodule.coe_zero,hD₀,sub_self]
  · exact hRec

end

end CoreLean.WalkLocal
