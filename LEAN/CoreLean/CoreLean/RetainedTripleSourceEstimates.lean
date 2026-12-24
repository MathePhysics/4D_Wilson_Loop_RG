module

public import CoreLean.RetainedTripleSourceFamily

@[expose] public section

/-! Quantitative bounds for the canonical sources on the physical chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- The canonical source, its weighted derivative and the quadratic
forcing use one set of scalar constants on the regional chart. -/
theorem retainedTriple_canonical_source_estimates (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (s : Source) (op : RetainedTripleOperators hG ΩD) (D : Forms → Rows[ΩD])
    {β B θ δ ε r η C₂ C₃ C_Q C_K e κ κ' a Csum γ : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hδ : 0 < δ) (hθδ : θ/2 ≤ δ/8)
    (hη : 0 < η) (hηε : η ≤ ε) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K)
    (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (he : 0 ≤ e) (heh : e ≤ 1/2) (ha : 0 ≤ a)
    (hγ : 0 ≤ γ) (hCsum : 0 ≤ Csum)
    (hChart : RetainedTripleRegionalChart hG ΩD U X δ ε r η C₂ C₃ C_Q C_K e)
    (hASmall : 4*(3*a) ≤ (48 * Real.sqrt N)⁻¹ / (2 * S.L))
    (hRSmall : (S.L : ℝ)*(3*a) < r) (hTsmall : (S.L : ℝ)*(3*a) ≤ η/8)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum) :
    let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
    let J := retainedTripleSource V s
    let H := retainedTripleLift hG ΩD op
    let Ht := retainedDivergenceLiftTranspose ΩD H
    let F := retainedTripleHessianSources hG ΩD V ∘ₗ H
    let g (A : Space[hG,ΩD]) := retainedTripleGradientSource hG ΩD V J op D F A.val
    let n₀ := landauFieldNorm V (fun _ => 1)
    let ns (w : Bp S → ℝ) (p : Source) := retainedDivergenceOperatorSourceNorm V w β p.1 p.2.1 p.2.2
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let E := retainedAverageWeightLoss S δ
    let EL := Real.exp ((θ/2)*(4+3*(S.L : ℝ)))
    let EG := Real.exp (θ*(4+3*(S.L : ℝ)))
    let D₀ := 252*(N : ℝ)*Real.sqrt N*Real.sqrt N*(S.L : ℝ)^3*e
    let CΔ (f : ℝ) := (N : ℝ)*(B*Real.sqrt N)*Csum*(64+4*(D₀*f))
    let CF₀ := (2+D₀*EG)*(B*Real.sqrt N)
    let CJ₀ := (N : ℝ)*(B*Real.sqrt N)*Csum*(36+8*(S.L : ℝ)^2*Real.exp (6*θ))
    let CJ := CJ₀*γ
    let C₀ := 4*(56*Real.sqrt N*(S.L : ℝ)^3+72*(S.L : ℝ)^3+6*(1024*N)*(S.L : ℝ)^4)
    let CN := 48*Real.sqrt N*C₀*EL
    let CM := BT*(9*C₀)*a+3*CΔ 1
    let CM' := BT*CN*a+4*CΔ EL
    let K₁ := 16*(N : ℝ)*(E*(C_K*(3*S.L)))
    let K₂ := 16*(N : ℝ)*(2*C_K*E^2*4)
    let Kq := 16*(N : ℝ)*(2*C_Q*E^2)
    let CZ := 6*κ'*(B*Real.sqrt N)
    let K₃ := 16*(N : ℝ)*((8/η)*C_K*E^2*(3*S.L)*4)+Kq*CZ
    let Ku₁ := 16*(N : ℝ)*C_K*S.L
    let Kuq := 32*(N : ℝ)*C_Q*S.L
    let Ku₃ := (2*(S.L : ℝ)/η)*Ku₁
    let Cd := 6*Ku₁
    let Cc := Kuq*(2*κ*(B*Real.sqrt N))+9*Ku₃+18*BT*Ku₁^2
    let Cq := (1+Real.sqrt N)*(2*κ*CF₀)+9*C₀+Real.sqrt N*(Cd*CM+Cc*CJ)
    let Cl := (1+Real.sqrt N)*(CF₀*(6*κ'))+CN+Real.sqrt N*
      (4*K₂*CM+2*K₁*CM'+(2*(K₃+Kq*BT*K₁+(2*K₁)*BT*K₂))*CJ)
    let CG := (B*Real.sqrt N)*Kq*CJ₀
    RetainedPairDivergenceWitness G V J β γ s.1 s.2.1 s.2.2 →
    RetainedTripleOperatorBounds hG ΩD V op β B θ →
    RetainedLinearisingPairAt ΩD V H (B*Real.sqrt N) θ r κ κ' D →
    a < retainedLinearisingRadius S.L r κ κ' (B*Real.sqrt N) →
    κ*(B*Real.sqrt N)*a ≤ 1 → BT*(Ku₁*(3*a)) ≤ 1/2 → BT*(K₁*a) ≤ 1/2 →
    (∀ A : Space[hG,ΩD], n₀ A.val ≤ a → (∀ c, D A.val c ∈ G.lieC) →
      ns (fun _ => 1) (g A) ≤ Cq*n₀ A.val^2 ∧
      ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ Z : Space[hG,ΩD],
        ns w (fderiv ℂ g A Z) ≤ Cl*n₀ A.val*landauFieldNorm V w Z.val) ∧
    ∀ w : Bp S → ℝ, landauWeightOfRate (θ/2) w → ∀ A : Space[hG,ΩD],
      retainedTripleResponseNorm V w β
        (op.green (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op A.val))).val ≤
        CG*γ*landauFieldNorm V w A.val := by
  intro V J H Ht F g n₀ ns BT E EL EG D₀ CΔ CF₀ CJ₀ CJ C₀ CN CM CM' K₁ K₂ Kq CZ K₃ Ku₁ Kuq Ku₃ Cd Cc Cq Cl CG
    hWit hOps hLinear hA₃ hSmall hInv₀ hInv
  let w₀ : Bp S → ℝ := fun _ => 1
  have h₁ : 1 ≤ S.R * S.L ^ S.mM := (Nat.succ_le_of_lt S.Lpos).trans hChart.rmL
  have hCF : 0 ≤ CF₀ := by dsimp only [CF₀,D₀,EG]; positivity
  have hCJ₀ : 0 ≤ CJ₀ := by dsimp only [CJ₀]; positivity
  have hCJ : 0 ≤ CJ := mul_nonneg hCJ₀ hγ
  have hRm : 4 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast (Nat.succ_le_of_lt S.Lpos)
    exact (show 4 * (S.L : ℝ) ≤ 8 * (S.L : ℝ)^2 by nlinarith only [hL]).trans hChart.rm
  have hSym := hChart.remainder.quadratic_symmetric
  have hSum₀ (c : Bp S) : (∑ y : Bp S, Real.exp (-(θ*dB S y c))) ≤ Csum :=
    (sum_exp_rate_le _ (fun y => dB_nonneg S y c) (by linarith only [hθ] : θ/2 ≤ θ)).trans (hSum c)
  have hJ : retainedTripleLayerOrderThreeNorm ΩD w₀ (Ht J) ≤ CJ :=
    retainedTriple_current_transpose_bound hG ΩD V op hB hθ hγ hCsum hOps hChart.complexified
      hChart.transports hChart.rm hSum₀ s.1 s.2.1 s.2.2 hWit
  have hF (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (ν : Rows[ΩD]) :
      ns w (F ν) ≤ CF₀ * retainedLinearisingLayerNorm ΩD w ν := by
    have h := retainedTripleHessianSources_bound hG ΩD V h₁ (β := β) he heh hθ
      (fun i x Z => (hChart.bond i x Z).1) hChart.curvature w hw (H ν)
    have hCoeff : 0 ≤ 2 + D₀*EG := by dsimp only [D₀,EG]; positivity
    exact (h.trans (mul_le_mul_of_nonneg_left (retainedTripleLift_response_bound hG ΩD V op hB hOps w hw ν)
      hCoeff)).trans_eq (by dsimp only [CF₀]; ring)
  have hθ' : 0 ≤ θ/2 := by positivity
  have hWeight (w : Bp S → ℝ) (hw : landauWeightOfRate (θ/2) w) : landauWeightOfRate θ w :=
    ⟨hw.1,fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hθ] : θ/2 ≤ θ) (dB_nonneg S y z)))
        (hw.1 z).le)⟩
  refine ⟨?_,?_⟩
  · intro A hA hν
    have h := retained_triple_gradient_quadratic hG ΩD V J op D F A hB hθ hκ hγ he heh hη hCQ hCK
      ha hCsum hCF hChart.rm hChart.rmL hChart.complexified hChart.transports hChart.bond hChart.curvature
      hSum₀ hChart.localSmall (by linarith only [hASmall,ha]) hRSmall (hTsmall.trans (by linarith only [hη]))
      hOps hChart.remainder hLinear hA₃ hSmall hν
      (fun ν _ => hF w₀ (retainedLinearisingWeight_one θ hθ) ν)
      s.1 s.2.1 s.2.2 rfl hWit hInv₀ hA
    constructor
    · change _ ≤ _ at h
      refine h.trans_eq ?_
      dsimp only [Cq,CM,C₀,Cd,Cc,Ku₁,Kuq,Ku₃,CF₀,CΔ,D₀,CJ,CJ₀,BT]
      ring
    · intro w hw Z
      let ν := fderiv ℂ D A.val Z.val
      have h := retained_triple_gradient_weighted hG ΩD V J op D F A Z hB hθ hδ.le hθδ hη hηε hCQ hCK
        hκ hκ' he heh hCsum hChart.rm hChart.rmL hChart.complexified hChart.transports hChart.bond hChart.curvature
        hChart.localSmall hASmall hTsmall hSum hOps hChart.row hSym hLinear hA₃ hSmall hCF hCJ
        w hw hA hInv (hF w (hWeight w hw) ν) hJ
      exact h.trans_eq (by dsimp only [Cl,CF₀,CN]; ring)
  · intro w hw A
    have hwδ : RetainedAverageWeight S δ w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hθδ (dB_nonneg S y z)))
        (hw.1 z).le)⟩
    have hν := (retainedTripleLayerOrderThreeNorm_le ΩD w₀ (fun _ => zero_le_one) (Ht J) hCJ).1 hJ
    have h := retainedTriple_quadratic_response_bound hG ΩD V J op hB hδ.le hCQ hRm hOps hChart.row
      hSym hCJ hν w (hWeight w hw) hwδ A.val
    have hv : landauValueNorm w (-1) A.val ≤ landauFieldNorm V w A.val := le_max_left _ _
    have hk : ∀ a b : ℝ, a ≤ b → (B*Real.sqrt N)*(16*(N : ℝ)*(2*C_Q*E^2*a)*CJ) ≤
        (B*Real.sqrt N)*(16*(N : ℝ)*(2*C_Q*E^2*b)*CJ) := by
      intro a b hab
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (by positivity)) (by positivity)) hCJ)
        (by positivity)
    exact (h.trans (hk _ _ hv)).trans_eq (by dsimp only [CG,Kq,CJ]; ring)

end

end CoreLean.WalkLocal
