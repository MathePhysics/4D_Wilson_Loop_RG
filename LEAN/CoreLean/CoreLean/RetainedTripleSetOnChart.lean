module

public import CoreLean.RetainedTripleSetGradientJoint
public import CoreLean.RetainedTripleSetLinearisingJoint
public import CoreLean.RetainedTripleSetGradientExtension
public import CoreLean.RetainedTripleSetSolutionConsequences

@[expose] public section

/-! Assemble the four physical conclusions from the selected chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SFBounds BlockFormDirichlet Filter Topology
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The entire forced fixed map varies analytically, including its
two independent inputs and the background parameters. -/
theorem retainedTripleSet_fixed_map_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (Z : Set Torus) (Y : Set Torus) (V : E → Cfg) (s : E → Source)
    {op : E → RetainedTripleSetOperators hG Z} {D : E → Forms → Rows[Z]}
    (q₀ : E) (Abar f A : Space[hG,Z])
    (hY : ∀ y ∈ retainedTripleSetEnlargement Z, retainedTripleSetCube y ⊆ Y)
    (hV : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Y) i → AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hs : AnalyticAt ℂ s q₀)
    (hH : ∀ ν : Rows[Z], AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hQ : ∀ X Y : Forms, AnalyticAt ℂ (fun q => retainedTripleSetQuadratic Z (V q) X Y) q₀)
    (hSym : ∀ᶠ q in 𝓝 q₀, ∀ X Y : Forms,
      retainedTripleSetQuadratic Z (V q) X Y = retainedTripleSetQuadratic Z (V q) Y X)
    (hGreen : ∀ X : Space[hG,Z], AnalyticAt ℂ (fun q => (op q).green X) q₀)
    (hGrad : AnalyticAt ℂ (fun z : E × Space[hG,Z] =>
      retainedTripleSetGradient hG Z (V z.1) (retainedTripleSource (V z.1) (s z.1)) (op z.1) (D z.1) z.2) (q₀,A + Abar)) :
    AnalyticAt ℂ (fun p : (E × Space[hG,Z] × Space[hG,Z]) × Space[hG,Z] =>
      retainedTripleSetFixedMap hG Z (V p.1.1) (retainedTripleSource (V p.1.1) (s p.1.1)) (op p.1.1) (D p.1.1) p.1.2.1 p.1.2.2 p.2)
      ((q₀,Abar,f),A) := by
  let X := Space[hG,Z]
  let E' := (E × X × X) × X
  let p : E' := ((q₀,Abar,f),A)
  let U (z : E') := z.2 + z.1.2.1
  let P := (retainedTripleCompress hG Z).toContinuousLinearMap
  have h₁ : AnalyticAt ℂ (fun z : E' => z.1) p := analyticAt_fst
  have h₁₁ : AnalyticAt ℂ (fun z : E' => z.1.1) p :=
    analyticAt_fst.comp (f := fun z : E' => z.1) h₁
  have h₁₂ : AnalyticAt ℂ (fun z : E' => z.1.2) p :=
    analyticAt_snd.comp (f := fun z : E' => z.1) h₁
  have hB : AnalyticAt ℂ (fun z : E' => z.1.2.1) p :=
    analyticAt_fst.comp (f := fun z : E' => z.1.2) h₁₂
  have hf : AnalyticAt ℂ (fun z : E' => z.1.2.2) p :=
    analyticAt_snd.comp (f := fun z : E' => z.1.2) h₁₂
  have hU : AnalyticAt ℂ U p := analyticAt_snd.add hB
  have hN := hGrad.comp (f := fun z : E' => (z.1.1,U z)) (h₁₁.prod hU)
  have hG' (Z : X) : AnalyticAt ℂ (fun z : E' => (op z.1.1).green Z) p :=
    (hGreen Z).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl
  have hNg := analyticAt_linearMap_apply hG' hN
  have hDv := retainedTripleSet_quadratic_operator_analyticAt hG Z Y
    (fun z : E' => V z.1.1) (fun z => s z.1.1) (fun z => op z.1.1) p (fun z => z.1.2.1.val) hY
    (fun i x hx => (hV i x hx).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl)
    (hs.comp (f := fun z : E' => z.1.1) h₁₁)
    ((X.subtypeL.analyticAt Abar).comp (f := fun z : E' => z.1.2.1) hB)
    (fun ν => (hH ν).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl)
    (fun B C => (hQ B C).comp_of_eq (f := fun z : E' => z.1.1) h₁₁ rfl)
    (h₁₁.continuousAt.tendsto.eventually hSym)
  have hDv' := (P.analyticAt _).comp hDv
  have hQD := analyticAt_linearMap_apply hG' hDv'
  exact (hf.neg.add hQD).sub hNg

/-- The four conclusions on the actual selected chart, with explicit
requirements on the scalar budgets of the gradient and the force. -/
theorem retainedTripleSet_fixed_points_at_assembly (hG : G.LieInput) (Z : Set Torus)
    (q₀ : E) (V : E → Cfg) (s : E → Source) (op : E → RetainedTripleSetOperators hG Z)
    (D : E × Space[hG,Z] → Rows[Z]) (g : E × Space[hG,Z] → Source)
    {β B θ γ c₄ κ κ' κA a CQ CL K KD C C₇ : ℝ}
    (ha : 0 < a) (hB : 1 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hCQ : 0 ≤ CQ) (hCL : 0 ≤ CL)
    (hK : 0 ≤ K) (hKD : 0 ≤ KD) (hC : 0 ≤ C) (hκ : 0 ≤ κA)
    (hCap : 16*(B*CQ)*a ≤ 1) (hCapγ : K*γ ≤ 1/4) (hCapL : 4*(B*CL)*a ≤ 1)
    (hC₁ : 2*K ≤ C) (hC₂ : 8*(B*CQ) ≤ C) (hC₃ : 2*K*γ+1 ≤ C)
    (hCL₇ : CL ≤ C₇) (hC₇ : C ≤ C₇) (hDsmall : 4*κA*B*a ≤ 1)
    (hCᵥ : 2*B*(1+C*γ+C*a) ≤ C₇) (hC𝒻 : 2*(1+C*a/4) ≤ C₇)
    (hCd : (1+B*KD)*((C+1)*B) ≤ C₇) (hCf : (1+B*KD)*2 ≤ C₇)
    (hOps : RetainedTripleSetOperatorBounds hG Z (V q₀) (op q₀) β B θ)
    (hH : ∀ ν, AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hH₀ : ∀ ν, AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀) :
    let X := Space[hG,Z]
    let W : Bp S → ℝ := fun _ => 1
    let nᵥ (w : Bp S → ℝ) := landauFieldNorm (V q₀) w
    let n₀ := nᵥ W
    let nr (w : Bp S → ℝ) := retainedTripleResponseNorm (V q₀) w β
    let ns (w : Bp S → ℝ) := retainedTripleSetSourceNorm (retainedTripleSetEnlargement Z) (V q₀) w β
    let J (q : E) := retainedTripleSource (V q) (s q)
    let Dext (q : E) (A : Forms) := D (q,retainedTripleCompress hG Z A)
    let a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    (∀ A : X, landauValueNorm W (-1) A.val ≤ a₃ →
      AnalyticAt ℂ D (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), D z = retainedTripleSetRemainder Z (V z.1) (z.2-(op z.1).H (D z)).val) ∧
      (∀ c, D (q₀,A) c ∈ G.lieC) ∧ retainedTripleSetLayerNorm Z W (D (q₀,A)) ≤ a₃ ∧
      ∀ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) → retainedTripleSetLayerNorm Z W ν ≤ a₃ →
        ν = retainedTripleSetRemainder Z (V q₀) (A-(op q₀).H ν).val → ν = D (q₀,A)) →
    (∀ A : X, n₀ A.val ≤ 2*a →
      AnalyticAt ℂ (fun q : E × Forms => Dext q.1 q.2) (q₀,A.val) ∧ (∀ c, Dext q₀ A.val c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm Z W (Dext q₀ A.val) ≤ 2*κA*(n₀ A.val)^2 ∧
      ∀ w, landauWeightOfRate (θ/2) w → ∀ B' : X,
        let d := fderiv ℂ (Dext q₀) A.val B'.val
        retainedTripleSetLayerNorm Z w d ≤ KD*nᵥ w B'.val ∧ ∀ c, d c ∈ G.lieC) →
    (∀ Abar f A : X, n₀ (A+Abar).val ≤ 4*a →
      AnalyticAt ℂ (fun p : (E × X × X) × X => retainedTripleSetFixedMap hG Z
        (V p.1.1) (J p.1.1) (op p.1.1) (Dext p.1.1) p.1.2.1 p.1.2.2 p.2) ((q₀,Abar,f),A)) →
    (∀ A : X, n₀ A.val ≤ 4*a →
      AnalyticAt ℂ g (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), retainedTripleCompress hG Z (retainedTripleSource (V z.1) (g z)) =
        retainedTripleSetGradient hG Z (V z.1) (J z.1) (op z.1) (Dext z.1) z.2) ∧
      (∀ᶠ z in 𝓝 (q₀,A), RetainedTripleSetLieSource (G := G) (retainedTripleSetEnlargement Z) (g z)) ∧
      ns W (g (q₀,A)) ≤ CQ*(n₀ A.val)^2 ∧
      ∀ w, landauWeightOfRate (θ/2) w → ∀ B' : X,
        ns w (fderiv ℂ (fun A' : X => g (q₀,A')) A B') ≤ CL*n₀ A.val*nᵥ w B'.val) →
    (∀ w, landauWeightOfRate (θ/2) w → ∀ A : X, nr w ((op q₀).green (retainedTripleCompress hG Z
      (retainedTripleSetQuadraticOperator hG Z (V q₀) (J q₀) (op q₀) A.val))).val ≤ K*γ*nᵥ w A.val) →
    RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a C₇ D := by
  intro X W nᵥ n₀ nr ns J Dext a₃ hD hDext hΦ hSrc hForce
  let F := retainedTripleSetSelectedFixed hG Z q₀ V J op Dext a
  have hB₀ := zero_le_one.trans hB
  have hn (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) (A : X) : 0 ≤ nᵥ w A.val :=
    landauFieldNorm_nonneg (V q₀) w hw A.val
  have hFix := retainedTripleSet_fixed_consequences hG Z V J op Dext g q₀ ha hB₀ hθ hCQ hCL hK hγ
    hCap hCapγ hCapL hC₁ hC₂ hC₃ hΦ hOps hSrc hForce
  have hSol := retainedTripleSet_solution_consequences hG Z (V q₀) op q₀
    (fun z : E × Forms => Dext z.1 z.2) F hθ hB₀ hκ hKD hC hγ ha hDsmall hOps hH hH₀ hCᵥ hC𝒻 hCd hCf
    hDext (fun Abar f hA hf => by
      obtain ⟨_,_,hF,_,_,hAn,_,_,hSize,hDecay⟩ := hFix Abar f hA hf
      exact ⟨hAn,hF,hSize,hDecay⟩)
  refine ⟨hD,g,?_,F,?_,hSol⟩
  · intro A hA
    obtain ⟨hAn,hEq,hLie,hq,hd⟩ := hSrc A hA
    have hCQ₇ : CQ ≤ C₇ :=
      ((le_mul_of_one_le_left hCQ (show 1 ≤ 8*B by linarith only [hB])).trans_eq
        (by ring : (8*B)*CQ = 8*(B*CQ))).trans (hC₂.trans hC₇)
    exact ⟨hAn,hEq,hLie,hq.trans (mul_le_mul_of_nonneg_right hCQ₇ (sq_nonneg _)),
      fun w hw B' => (hd w hw B').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL₇ (hn W (fun _ => zero_le_one) A))
          (hn w (fun y => (hw.1 y).le) B'))⟩
  · intro Abar f hA hf
    obtain ⟨hMap,hLip,hF,hEq,hUni,hAn,hNear,hSize,hResponse,hDecay⟩ := hFix Abar f hA hf
    have hn₀ := hn W (fun _ => zero_le_one)
    exact ⟨hMap,hLip,hF,hEq,hUni,hAn,hNear,
      hSize.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hC₇
        (add_nonneg (mul_nonneg hγ (hn₀ Abar)) (sq_nonneg _)))),
      hResponse.trans (mul_le_mul_of_nonneg_right hC₇
        (add_nonneg (add_nonneg (mul_nonneg hγ (hn₀ Abar)) (sq_nonneg _)) (sq_nonneg _))),
      fun w hw δA δf => (hDecay w hw δA δf).trans (add_le_add
        (mul_le_mul_of_nonneg_right hC₇ (hn w (fun y => (hw.1 y).le) δA)) le_rfl)⟩

end

end CoreLean.WalkLocal

