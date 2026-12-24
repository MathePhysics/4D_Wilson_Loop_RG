module

public import CoreLean.RetainedTripleSetChart
public import CoreLean.RetainedTripleSetUniformBudget
public import CoreLean.RetainedTripleRegionalChart

@[expose] public section

/-! The chart budgets supplied by the actual regional cubic and curvature estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds BlockFormDirichlet MultiscaleAverages Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "RN" => S.R*S.L^S.mM
local notation "RM" => ((RN : ℕ) : ℝ)

/-- Conditions (S1) imply the fine scale and size used by the row
and transport estimates, in both propagator cases. -/
theorem retainedTripleSet_geometry_size (ΩD : Set Torus) (P : RetainedPropagatorCorollaryParameters S.L)
    {θb ϱ θ : ℝ} (h : RetainedTripleSetGeometry ΩD P θb ϱ θ) :
    2 ≤ S.mM ∧ 8*S.L^2 ≤ RN := by
  obtain ⟨_,hR,_,_,_,hCases⟩ := h
  have hR' := P.size.R_sf_ge.trans hR
  have hL₃ := S.three_le_L
  have hL : 1 < (S.L : ℝ) := by exact_mod_cast (show 1 < S.L from by omega)
  have hm (m m' : ℕ) (hpow : (S.L : ℝ)^m ≤ (S.L : ℝ)^m') : m ≤ m' :=
    (pow_le_pow_iff_right₀ hL).mp hpow
  have h₀ : P.size.m_sf ≤ P.size.m₀ := hm _ _ (P.size.M₀star_ge.trans P.size.m₀_least.1)
  have hLr : 1 ≤ (S.L : ℝ)*(S.L : ℝ)^P.size.r₀ :=
    one_le_mul_of_one_le_of_one_le hL.le (one_le_pow₀ hL.le)
  have h₁ : P.size.m₀ ≤ P.size.m₁ := hm _ _
    ((le_mul_of_one_le_left (by positivity) hLr).trans ((le_max_right _ _).trans P.size.m₁_least.1))
  have hM : 2 ≤ S.mM := P.size.m_sf_two.trans (hCases.elim (fun H => h₀.trans (h₁.trans H)) id)
  exact ⟨hM,Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.Lpos hM)⟩

/-- The two exact source budgets and the exact quadratic force budget
on the same local physical chart. -/
theorem retainedTripleSet_canonical_estimates (hG : G.LieInput) (hCarrier : G.carrier ≤ G.complexified)
    (Z : Set Torus) (V : Cfg) (s : Source) (op : RetainedTripleSetOperators hG Z)
    (hnn : ∀ l, 4*hS S+4 ≤ nn (hS S) S.mT S.k l)
    {β B θ δ ε η C₂ C₃ C_Q C_K κ εp α₁ c₆ γ Csum a : ℝ} {trivial : Prop}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hθδ : θ ≤ δ/8) (ha : 0 ≤ a)
    (hη : 0 < η) (hηε : η ≤ ε) (hC₃ : 0 ≤ C₃) (hCQ : 0 ≤ C_Q) (hCK : 0 ≤ C_K) (hκ : 0 ≤ κ)
    (hεp : 0 ≤ εp) (hα₀ : 0 ≤ α₁) (hα : α₁ ≤ 1/32) (hc₆ : 0 ≤ c₆)
    (hc₆s : c₆ ≤ min (1/512) (48*Real.sqrt N)⁻¹)
    (hSmall : Real.sqrt N*εp + 10*(S.L : ℝ)^2*α₁ ≤ c₆/(S.L : ℝ)^2)
    (hRM : 8*(S.L : ℝ)^2 ≤ RM) (hRM' : S.L ≤ RN) (hRM₂ : 2*S.L ≤ RN)
    (hCsum : 0 ≤ Csum) (hγ : 0 ≤ γ)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ/2)*dB S y c))) ≤ Csum)
    (hBg : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial)
    (hData : RetainedTripleSetData (G := G) (retainedTripleSetEnlargement Z) V s β γ)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds V b.val ε C₂ C₃ C_Q C_K) :
    let J := retainedTripleSource V s
    let E := retainedAverageWeightLoss S δ
    let BT := 4*(N : ℝ)*B*Real.sqrt N*Csum
    let K₁ := 16*(N : ℝ)*(E*(C_K*(3*S.L)))
    let Coeff := retainedTripleSetSourceConstants N S.L θ δ κ η C₃ C_Q C_K c₆ Csum B a γ
    let n (w : Bp S → ℝ) := landauFieldNorm V w
    let ns (w : Bp S → ℝ) := retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) V w β
    let nr (w : Bp S → ℝ) := retainedTripleResponseNorm V w β
    (B*Real.sqrt N)*κ*a ≤ 1 → 4*(3*a) ≤ 1/(48*Real.sqrt N)/(2*S.L) →
    (S.L : ℝ)*(3*a) ≤ η/8 → (B*Real.sqrt N)*((C₃*E*(3*S.L))*a) ≤ 1/2 → BT*(K₁*a) ≤ 1/2 →
    (∀ D : Forms → Rows[Z], ∀ A : Space[hG,Z], n (fun _ => 1) A.val ≤ a →
      AnalyticAt ℂ D A.val →
      (D =ᶠ[𝓝 A.val] fun W => retainedTripleSetRemainder Z V (W-retainedTripleSetLift hG Z op (D W))) →
      (∀ c, D A.val c ∈ G.lieC) →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D A.val) ≤ 2*κ*u[A.val]^2 →
      let g (U : Space[hG,Z]) := retainedTripleSetGradientSource hG Z V J op D U.val
      ns (fun _ => 1) (g A) ≤ Coeff.1*(n (fun _ => 1) A.val)^2 ∧
      ∀ w, landauWeightOfRate (θ/2) w → ∀ X : Space[hG,Z],
        ns w (fderiv ℂ g A X) ≤ Coeff.2.1*n (fun _ => 1) A.val*n w X.val) ∧
    (∀ w, landauWeightOfRate (θ/2) w → ∀ A : Space[hG,Z], nr w (op.green (retainedTripleCompress hG Z
      (retainedTripleSetQuadraticOperator hG Z V J op A.val))).val ≤ Coeff.2.2*γ*n w A.val) := by
  intro J E BT K₁ Coeff n ns nr hSmallB hASmall hTSmall hDInv hTInv
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM₄ : 4*(S.L : ℝ) ≤ RM := (show 4*(S.L : ℝ) ≤ 8*(S.L : ℝ)^2 by nlinarith only [hL]).trans hRM
  have hA' : 3*a ≤ (48*Real.sqrt N)⁻¹/(2*S.L) := by
    rw [one_div] at hASmall
    linarith only [hASmall,ha]
  have hθ' : θ/2 ≤ θ := by linarith only [hθ]
  have hSum₀ c : (∑ y : Bp S, Real.exp (-(θ*dB S y c))) ≤ Csum :=
    (sum_exp_rate_le _ (fun y => dB_nonneg S y c) hθ').trans (hSum c)
  refine ⟨?_,?_⟩
  · intro D A hA hD hEq hLie hQuad g
    have hVal := retainedTripleSet_gradient_quadratic hG hCarrier Z V op s D A hD hEq
      hB hθ hδ hθδ ha hη hηε hCQ hCK hκ hεp hα₀ hα hc₆ hc₆s hSmall hRM hRM' hCsum hγ hSum₀
      hBg hData hOp hChart hLie hQuad hA hSmallB hA' hTSmall hTInv
    refine ⟨hVal,?_⟩
    intro w hw X
    have hDer := retainedTripleSet_gradient_weighted hG hCarrier Z V hnn hRM₂ op s D A X hD hEq
      hB hθ hδ hθδ ha hη hηε hC₃ hCQ hCK hκ hεp hα₀ hα hc₆ hc₆s hSmall hRM hRM' hCsum hγ hSum
      hBg hData hOp hChart hQuad w hw hA hSmallB hASmall hTSmall hDInv hTInv
    exact hDer.trans_eq (by
      dsimp only [Coeff,retainedTripleSetSourceConstants,retainedTripleSetConstant,retainedAverageWeightLoss]
      ring)
  · intro w hw A
    have hwθ : landauWeightOfRate θ w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hθ' (dB_nonneg S y z)))
        (hw.1 z).le)⟩
    have hwδ : RetainedAverageWeight S δ w := ⟨hw.1,fun y z => (hw.2 y z).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (hθ'.trans hθδ) (dB_nonneg S y z))) (hw.1 z).le)⟩
    have hJ := retainedTripleSet_current_transpose_bound hG hCarrier Z V op hBg hα hRM hB hθ hCsum hγ
      hOp hSum₀ s.1 s.2.1 s.2.2 hData
    have hBound := retainedTripleSet_quadratic_response_bound hG Z V J op hB hδ hCQ hRM₄ hOp hChart
      (by positivity) hJ w hwθ hwδ A.val
    have hu : landauValueNorm w (-1) A.val ≤ n w A.val := le_max_left _ _
    obtain ⟨_,_,hForce⟩ := retainedTripleSet_source_constants_nonneg N S.L (θ := θ) (δ := δ)
      hκ hη hC₃ hCQ hCK hc₆ hCsum hB ha hγ
    have he : (Coeff.2.2*γ)*landauValueNorm w (-1) A.val ≤ (Coeff.2.2*γ)*n w A.val :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg hForce hγ)
    refine hBound.trans ?_
    convert he using 1
    dsimp only [Coeff,retainedTripleSetSourceConstants,retainedAverageWeightLoss,E]
    ring

end

end CoreLean.WalkLocal

